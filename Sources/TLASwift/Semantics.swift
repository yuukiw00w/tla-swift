/// A single execution path through an action: guard conditions that must
/// hold for the action to be enabled, and the resulting assignments.
/// Assignment right-hand sides refer to the pre-state (sequential Swift
/// semantics are compiled away by substitution).
struct ActionPath: Equatable, Sendable {
    var guards: [Expr] = []
    var assignments: [(name: String, value: Expr)] = []
    /// `if let` / `guard let` bindings: name -> unwrapped pre-state
    /// expression, substituted wherever the name is read.
    var bindings: [(name: String, value: Expr)] = []
    var localTypes: [String: ValueType] = [:]
    /// The path hit a bare `return`: later statements do not run on it.
    var terminated = false

    static func == (lhs: ActionPath, rhs: ActionPath) -> Bool {
        lhs.guards == rhs.guards
            && lhs.terminated == rhs.terminated
            && lhs.localTypes == rhs.localTypes
            && lhs.assignments.count == rhs.assignments.count
            && zip(lhs.assignments, rhs.assignments).allSatisfy { $0.name == $1.name && $0.value == $1.value }
            && lhs.bindings.count == rhs.bindings.count
            && zip(lhs.bindings, rhs.bindings).allSatisfy { $0.name == $1.name && $0.value == $1.value }
    }

    /// Everything substituted into a read on this path: bindings and
    /// already-assigned state variables, both referring to the pre-state.
    var substitutions: [(name: String, value: Expr)] {
        bindings + assignments
    }
}

/// An action parameter with its type resolved (an enum parameter's domain
/// is the enum's cases).
struct AnalyzedParameter: Equatable, Sendable {
    let label: String?
    let name: String
    let type: ValueType
    let line: Int
}

struct AnalyzedAction: Equatable, Sendable {
    let name: String
    let parameters: [AnalyzedParameter]
    let paths: [ActionPath]
    let line: Int

    /// The call as it appears in a counterexample trace, with Swift argument
    /// labels: `deposit(amount: -3)`, `deposit(-3)`, `deposit(by: -3)`.
    func callDescription(arguments: [Value]) -> String {
        guard !parameters.isEmpty else { return name }
        let parts = zip(parameters, arguments).map { parameter, value in
            parameter.label.map { "\($0): \(value)" } ?? "\(value)"
        }
        return "\(name)(\(parts.joined(separator: ", ")))"
    }
}

struct AnalyzedInvariant: Equatable, Sendable {
    let name: String
    let expression: Expr
    let line: Int
}

/// A validated model, ready for code generation and checking.
struct AnalyzedModel: Sendable {
    let enums: [EnumDecl]
    let variables: [VariableDecl]
    let variableTypes: [String: ValueType]
    let initialValues: [Value]
    let constants: [ConstantDecl]
    let constantValues: [String: Value]
    let constantTypes: [String: ValueType]
    let actions: [AnalyzedAction]
    let invariants: [AnalyzedInvariant]

    var types: [String: ValueType] {
        variableTypes.merging(constantTypes) { _, constant in constant }
    }
}

private let reservedNames: Set<String> = [
    "Init", "Next", "Spec", "vars", "TRUE", "FALSE",
    "MODULE", "EXTENDS", "VARIABLES", "CONSTANTS", "UNCHANGED",
    "IF", "THEN", "ELSE", "LET", "IN", "CASE", "OTHER", "Null",
]

func analyze(_ model: Model) throws(TLAError) -> AnalyzedModel {
    var declared: [String: Int] = [:]
    func declare(name: String, line: Int) throws(TLAError) {
        if reservedNames.contains(name) {
            throw TLAError.semantic(line: line, message: "'\(name)' is reserved in the generated TLA+ module")
        }
        if let firstLine = declared[name] {
            throw TLAError.semantic(
                line: line,
                message: "'\(name)' is already declared on line \(firstLine)"
            )
        }
        declared[name] = line
    }
    for enumDecl in model.enums { try declare(name: enumDecl.name, line: enumDecl.line) }
    for variable in model.variables { try declare(name: variable.name, line: variable.line) }
    for constant in model.constants { try declare(name: constant.name, line: constant.line) }
    for function in model.functions { try declare(name: function.name, line: function.line) }

    var enums: [String: EnumDecl] = [:]
    for enumDecl in model.enums {
        if ["Int", "Bool", "String"].contains(enumDecl.name) {
            throw TLAError.semantic(
                line: enumDecl.line,
                message: "enum '\(enumDecl.name)' shadows the built-in type of the same name"
            )
        }
        if let unsupported = enumDecl.unsupported {
            throw TLAError.semantic(line: enumDecl.line, message: unsupported)
        }
        if enumDecl.cases.isEmpty {
            throw TLAError.semantic(
                line: enumDecl.line,
                message: "enum '\(enumDecl.name)' has no cases; its domain would be empty"
            )
        }
        var seenCases: Set<String> = []
        for caseName in enumDecl.cases where !seenCases.insert(caseName).inserted {
            throw TLAError.semantic(
                line: enumDecl.line,
                message: "enum '\(enumDecl.name)' declares case '\(caseName)' twice"
            )
        }
        enums[enumDecl.name] = enumDecl
    }

    // Constants may refer to earlier constants only.
    var constantValues: [String: Value] = [:]
    var constantTypes: [String: ValueType] = [:]
    var resolvedConstants: [ConstantDecl] = []
    for constant in model.constants {
        var annotation: ValueType?
        if let written = constant.annotation {
            annotation = try resolveAnnotation(written, line: constant.line, enums: enums)
        }
        let resolved = try resolveEnumLiterals(
            constant.value, expected: annotation, types: constantTypes, enums: enums
        )
        let inferred = try inferType(of: resolved, types: constantTypes, enums: enums)
        let value = try evaluate(resolved, environment: constantValues)
        let type = try reconciledType(
            name: constant.name, annotation: annotation, inferred: inferred,
            value: value, line: constant.line, enums: enums
        )
        constantValues[constant.name] = normalized(value, as: type)
        constantTypes[constant.name] = type
        resolvedConstants.append(ConstantDecl(
            name: constant.name, annotation: constant.annotation, value: resolved, line: constant.line
        ))
    }

    // Initial values may refer to constants, not to other variables.
    var variableTypes: [String: ValueType] = [:]
    var initialValues: [Value] = []
    var resolvedVariables: [VariableDecl] = []
    for variable in model.variables {
        var annotation: ValueType?
        if let written = variable.annotation {
            annotation = try resolveAnnotation(written, line: variable.line, enums: enums)
        }
        let resolved = try resolveEnumLiterals(
            variable.initial, expected: annotation, types: constantTypes, enums: enums
        )
        let inferred = try inferType(of: resolved, types: constantTypes, enums: enums)
        let value = try evaluate(resolved, environment: constantValues)
        let type = try reconciledType(
            name: variable.name, annotation: annotation, inferred: inferred,
            value: value, line: variable.line, enums: enums
        )
        initialValues.append(normalized(value, as: type))
        variableTypes[variable.name] = type
        resolvedVariables.append(VariableDecl(
            name: variable.name, annotation: variable.annotation, initial: resolved, line: variable.line
        ))
    }

    let allTypes = variableTypes.merging(constantTypes) { _, constant in constant }
    var actions: [AnalyzedAction] = []
    var invariants: [AnalyzedInvariant] = []
    for function in model.functions {
        if function.returnsBool {
            invariants.append(try analyzeInvariant(function, types: allTypes, enums: enums))
        } else {
            actions.append(try analyzeAction(
                function, model: model, types: allTypes, enums: enums, constantValues: constantValues
            ))
        }
    }

    return AnalyzedModel(
        enums: model.enums,
        variables: resolvedVariables,
        variableTypes: variableTypes,
        initialValues: initialValues,
        constants: resolvedConstants,
        constantValues: constantValues,
        constantTypes: constantTypes,
        actions: actions,
        invariants: invariants
    )
}

private func analyzeInvariant(
    _ function: FunctionDecl,
    types: [String: ValueType],
    enums: [String: EnumDecl]
) throws(TLAError) -> AnalyzedInvariant {
    guard function.parameters.isEmpty else {
        throw TLAError.semantic(
            line: function.line,
            message: "invariant '\(function.name)' takes no parameters"
        )
    }
    guard function.body.count == 1 else {
        throw TLAError.semantic(
            line: function.line,
            message: "invariant '\(function.name)' must be a single Bool expression"
        )
    }
    let expression: Expr
    switch function.body[0].kind {
    case .expression(let value), .returnValue(let value):
        expression = value
    case .assign, .assignIndex, .ifElse, .guardElse, .ifLet, .guardLet, .switchStmt, .returnVoid:
        throw TLAError.semantic(
            line: function.body[0].line,
            message: "invariant '\(function.name)' must be a single Bool expression, not statements"
        )
    }
    let resolved = try resolveEnumLiterals(expression, expected: .bool, types: types, enums: enums)
    let type = try inferType(of: resolved, types: types, enums: enums)
    if let type, type != .bool {
        throw TLAError.semantic(
            line: expression.line,
            message: "invariant '\(function.name)' must be Bool, found \(type.swiftName)"
        )
    }
    return AnalyzedInvariant(name: function.name, expression: resolved, line: function.line)
}

/// What statement expansion needs to know about the model. One value, so
/// new statement forms do not grow the parameter list further.
struct AnalysisContext {
    let variableNames: Set<String>
    let constantNames: Set<String>
    let parameterNames: Set<String>
    let types: [String: ValueType]
    let enums: [String: EnumDecl]
    let constantValues: [String: Value]
}

private func analyzeAction(
    _ function: FunctionDecl,
    model: Model,
    types: [String: ValueType],
    enums: [String: EnumDecl],
    constantValues: [String: Value]
) throws(TLAError) -> AnalyzedAction {
    let variableNames = Set(model.variables.map(\.name))
    let constantNames = Set(model.constants.map(\.name))
    // A parameter must not shadow a top-level name: in the generated TLA+
    // they would be the same identifier. The same parameter name in
    // different actions is fine; each definition binds its own.
    var parameterTypes: [String: ValueType] = [:]
    var analyzedParameters: [AnalyzedParameter] = []
    for parameter in function.parameters {
        if reservedNames.contains(parameter.name) {
            throw TLAError.semantic(
                line: parameter.line,
                message: "'\(parameter.name)' is reserved in the generated TLA+ module"
            )
        }
        if variableNames.contains(parameter.name) || constantNames.contains(parameter.name)
            || enums[parameter.name] != nil
            || model.functions.contains(where: { $0.name == parameter.name }) {
            throw TLAError.semantic(
                line: parameter.line,
                message: "parameter '\(parameter.name)' collides with a top-level declaration "
                    + "of the same name; rename the parameter"
            )
        }
        if parameterTypes[parameter.name] != nil {
            throw TLAError.semantic(
                line: parameter.line,
                message: "parameter '\(parameter.name)' is declared twice in '\(function.name)'"
            )
        }
        let type = try resolveAnnotation(parameter.annotation, line: parameter.line, enums: enums)
        if case .dictionary = type {
            throw TLAError.semantic(
                line: parameter.line,
                message: "dictionary parameters are not supported yet; "
                    + "the domain would be every combination of values"
            )
        }
        if case .set = type, type.domainCount > 1024 {
            throw TLAError.semantic(
                line: parameter.line,
                message: "a \(type.swiftName) parameter would range over "
                    + "\(type.domainCount) subsets; narrow the element type "
                    + "(at most 1024 subsets are enumerated)"
            )
        }
        parameterTypes[parameter.name] = type
        analyzedParameters.append(AnalyzedParameter(
            label: parameter.label, name: parameter.name, type: type, line: parameter.line
        ))
    }
    // tla-ts skips a function whose parameters make more than 1,000,000
    // argument lists and reports the skip; until that report exists,
    // refuse clearly instead of enumerating forever.
    var combinations = 1
    for parameter in analyzedParameters {
        combinations *= parameter.type.domainCount
        if combinations > 1_000_000 {
            throw TLAError.semantic(
                line: function.line,
                message: "action '\(function.name)' would be called with more than "
                    + "1,000,000 argument combinations; narrow a parameter type"
            )
        }
    }
    let context = AnalysisContext(
        variableNames: variableNames,
        constantNames: constantNames,
        parameterNames: Set(parameterTypes.keys),
        types: types.merging(parameterTypes) { _, parameter in parameter },
        enums: enums,
        constantValues: constantValues
    )
    var paths = [ActionPath()]
    for statement in function.body {
        var next: [ActionPath] = []
        for path in paths {
            next.append(contentsOf: try expand(statement, into: path, context: context))
        }
        paths = next
    }
    // A path that assigns nothing is a guard that did not fire: the action
    // is disabled there, not a stuttering step. Only if every path assigns
    // nothing is the action a genuine no-op (UNCHANGED).
    if paths.contains(where: { !$0.assignments.isEmpty }) {
        paths.removeAll { $0.assignments.isEmpty }
    }
    return AnalyzedAction(
        name: function.name,
        parameters: analyzedParameters,
        paths: paths,
        line: function.line
    )
}

private func expand(
    _ statement: Stmt,
    into path: ActionPath,
    context: AnalysisContext
) throws(TLAError) -> [ActionPath] {
    let types = context.types.merging(path.localTypes) { _, local in local }
    let enums = context.enums
    switch statement.kind {
    case .assign(let name, let value):
        if context.constantNames.contains(name) {
            throw TLAError.semantic(line: statement.line, message: "cannot assign to constant '\(name)'")
        }
        if context.parameterNames.contains(name) {
            throw TLAError.semantic(line: statement.line, message: "cannot assign to parameter '\(name)'")
        }
        guard context.variableNames.contains(name) else {
            throw TLAError.semantic(
                line: statement.line,
                message: "cannot assign to undeclared name '\(name)'; declare it with 'var' at top level"
            )
        }
        let substituted = try resolveEnumLiterals(
            substituting(value, assignments: path.substitutions),
            expected: types[name], types: types, enums: enums
        )
        let type = try inferType(of: substituted, types: types, enums: enums)
        if let type, let expected = types[name], !assignmentCompatible(expected: expected, actual: type) {
            throw TLAError.semantic(
                line: statement.line,
                message: "cannot assign \(type.swiftName) to '\(name)' of type \(expected.swiftName)"
            )
        }
        if case .nilLiteral = substituted.kind, let expected = types[name],
           !isOptional(expected) {
            throw TLAError.semantic(
                line: statement.line,
                message: "cannot assign nil to '\(name)' of type \(expected.swiftName)"
            )
        }
        if path.terminated {
            return [path]
        }
        var result = path
        if let existing = result.assignments.firstIndex(where: { $0.name == name }) {
            result.assignments[existing] = (name: name, value: substituted)
        } else {
            result.assignments.append((name: name, value: substituted))
        }
        return [result]
    case .assignIndex(let name, let key, let value):
        if context.constantNames.contains(name) {
            throw TLAError.semantic(line: statement.line, message: "cannot assign to constant '\(name)'")
        }
        if context.parameterNames.contains(name) {
            throw TLAError.semantic(line: statement.line, message: "cannot assign to parameter '\(name)'")
        }
        guard context.variableNames.contains(name) else {
            throw TLAError.semantic(
                line: statement.line,
                message: "cannot assign to undeclared name '\(name)'; declare it with 'var' at top level"
            )
        }
        let keyType: ValueType
        let valueType: ValueType
        let isArray: Bool
        switch types[name] {
        case .dictionary(let dictionaryKey, let dictionaryValue, _):
            keyType = dictionaryKey
            valueType = dictionaryValue
            isArray = false
        case .array(let element):
            keyType = .int
            valueType = element
            isArray = true
        default:
            throw TLAError.semantic(
                line: statement.line,
                message: "'\(name)' is not a dictionary or array state variable; "
                    + "declare it like 'var \(name): [Account: Int] = [...]' "
                    + "or 'var \(name): [Int] = []'"
            )
        }
        let substitutedKey = try resolveEnumLiterals(
            substituting(key, assignments: path.substitutions),
            expected: keyType, types: types, enums: enums
        )
        // Validate the key against the dictionary's key domain.
        _ = try inferType(
            of: Expr(
                .index(base: Expr(.identifier(name), line: statement.line), key: substitutedKey),
                line: statement.line
            ),
            types: types, enums: enums
        )
        let substitutedValue = try resolveEnumLiterals(
            substituting(value, assignments: path.substitutions),
            expected: valueType, types: types, enums: enums
        )
        let valueInferred = try inferType(of: substitutedValue, types: types, enums: enums)
        if let valueInferred, !assignmentCompatible(expected: valueType, actual: valueInferred) {
            throw TLAError.semantic(
                line: statement.line,
                message: "cannot assign \(valueInferred.swiftName) to '\(name)[...]' "
                    + "of type \(valueType.swiftName)"
            )
        }
        if path.terminated {
            return [path]
        }
        // Sequential semantics: the base is the dictionary as already
        // updated on this path, so `balances[from] -= amount` followed by
        // `balances[to] += amount` reads the updated value when from == to.
        let base = substituting(
            Expr(.identifier(name), line: statement.line), assignments: path.substitutions
        )
        let update = isArray
            ? Expr(
                .arrayUpdate(base: base, index: substitutedKey, value: substitutedValue),
                line: statement.line
            )
            : Expr(
                .dictionaryUpdate(base: base, key: substitutedKey, value: substitutedValue),
                line: statement.line
            )
        var result = path
        if let existing = result.assignments.firstIndex(where: { $0.name == name }) {
            result.assignments[existing] = (name: name, value: update)
        } else {
            result.assignments.append((name: name, value: update))
        }
        return [result]
    case .ifElse(let condition, let thenBody, let elseBody):
        let substituted = try resolveEnumLiterals(
            substituting(condition, assignments: path.substitutions),
            expected: .bool, types: types, enums: enums
        )
        let type = try inferType(of: substituted, types: types, enums: enums)
        if let type, type != .bool {
            throw TLAError.semantic(
                line: condition.line,
                message: "'if' condition must be Bool, found \(type.swiftName)"
            )
        }
        var thenPath = path
        thenPath.guards.append(substituted)
        var elsePath = path
        elsePath.guards.append(negated(substituted))
        var results: [ActionPath] = []
        for (body, start) in [(thenBody, thenPath), (elseBody, elsePath)] {
            results.append(contentsOf: try expandBody(body, into: start, context: context))
        }
        return results
    case .ifLet(let name, let value, let thenBody, let elseBody):
        let (resolved, wrapped) = try resolveOptionalBinding(
            name: name, value: value, path: path, types: types, context: context,
            line: statement.line
        )
        var thenPath = path
        thenPath.guards.append(Expr(
            .binary(.notEqual, resolved, Expr(.nilLiteral, line: statement.line)),
            line: statement.line
        ))
        thenPath.bindings.append((name: name, value: Expr(.unwrap(resolved), line: statement.line)))
        thenPath.localTypes[name] = wrapped
        var elsePath = path
        elsePath.guards.append(Expr(
            .binary(.equal, resolved, Expr(.nilLiteral, line: statement.line)),
            line: statement.line
        ))
        var results: [ActionPath] = []
        for (body, start) in [(thenBody, thenPath), (elseBody, elsePath)] {
            results.append(contentsOf: try expandBody(body, into: start, context: context))
        }
        return results
    case .guardLet(let name, let value, let elseBody):
        guard elseBody.count == 1, case .returnVoid = elseBody[0].kind else {
            throw TLAError.semantic(
                line: statement.line,
                message: "a 'guard let' else block must be exactly 'return'"
            )
        }
        let (resolved, wrapped) = try resolveOptionalBinding(
            name: name, value: value, path: path, types: types, context: context,
            line: statement.line
        )
        var result = path
        if !path.terminated {
            result.guards.append(Expr(
                .binary(.notEqual, resolved, Expr(.nilLiteral, line: statement.line)),
                line: statement.line
            ))
            result.bindings.append(
                (name: name, value: Expr(.unwrap(resolved), line: statement.line))
            )
            result.localTypes[name] = wrapped
        }
        return [result]
    case .switchStmt(let subject, let cases):
        return try expandSwitch(
            subject: subject, cases: cases, into: path, line: statement.line, context: context
        )
    case .guardElse(let conditions, let elseBody):
        guard elseBody.count == 1, case .returnVoid = elseBody[0].kind else {
            throw TLAError.semantic(
                line: statement.line,
                message: "a 'guard' else block must be exactly 'return'; "
                    + "write the condition the other way around instead"
            )
        }
        var result = path
        for condition in conditions {
            let substituted = try resolveEnumLiterals(
                substituting(condition, assignments: path.substitutions),
                expected: .bool, types: types, enums: enums
            )
            let type = try inferType(of: substituted, types: types, enums: enums)
            if let type, type != .bool {
                throw TLAError.semantic(
                    line: condition.line,
                    message: "'guard' condition must be Bool, found \(type.swiftName)"
                )
            }
            if !path.terminated {
                result.guards.append(substituted)
            }
        }
        return [result]
    case .returnVoid:
        var result = path
        result.terminated = true
        return [result]
    case .returnValue:
        throw TLAError.semantic(
            line: statement.line,
            message: "'return' with a value in an action is not supported; "
                + "actions return nothing (invariants return their Bool expression)"
        )
    case .expression(let expression):
        return try expandMutatingCall(
            expression, into: path, line: statement.line, context: context
        )
    }
}

/// A mutating collection call as a statement: `queue.append(x)`,
/// `queue.removeFirst()`, `seen.insert(x)`, `seen.remove(x)`. Each
/// lowers to an assignment of the updated collection, referring to the
/// pre-state like every other assignment. The return values of
/// `removeFirst()` / `remove(_:)` are not supported; read
/// `queue.first` / `seen.contains(x)` first.
private func expandMutatingCall(
    _ expression: Expr,
    into path: ActionPath,
    line: Int,
    context: AnalysisContext
) throws(TLAError) -> [ActionPath] {
    let types = context.types.merging(path.localTypes) { _, local in local }
    guard case .call(let base, let method, let arguments) = expression.kind,
          ["append", "removeFirst", "insert", "remove"].contains(method) else {
        let resolved = try resolveEnumLiterals(
            expression, expected: nil, types: types, enums: context.enums
        )
        _ = try inferType(of: resolved, types: types, enums: context.enums)
        throw TLAError.semantic(
            line: line,
            message: "expression statements in actions are not supported; "
                + "assign to a state variable, or call append / removeFirst / "
                + "insert / remove on one"
        )
    }
    guard case .identifier(let name) = base.kind else {
        throw TLAError.semantic(
            line: line,
            message: "'\(method)' must be called on a state variable directly"
        )
    }
    if context.constantNames.contains(name) {
        throw TLAError.semantic(line: line, message: "cannot mutate constant '\(name)'")
    }
    if context.parameterNames.contains(name) {
        throw TLAError.semantic(line: line, message: "cannot mutate parameter '\(name)'")
    }
    guard context.variableNames.contains(name), let variableType = types[name] else {
        throw TLAError.semantic(
            line: line,
            message: "cannot mutate undeclared name '\(name)'; declare it with 'var' at top level"
        )
    }
    let elementType: ValueType
    switch (method, variableType) {
    case ("append", .array(let element)), ("removeFirst", .array(let element)),
         ("insert", .set(let element)), ("remove", .set(let element)):
        elementType = element
    case ("append", _), ("removeFirst", _):
        throw TLAError.semantic(
            line: line,
            message: "'\(method)' requires an array, but '\(name)' is \(variableType.swiftName)"
        )
    default:
        throw TLAError.semantic(
            line: line,
            message: "'\(method)' requires a set, but '\(name)' is \(variableType.swiftName)"
        )
    }
    let expectedArguments = method == "removeFirst" ? 0 : 1
    guard arguments.count == expectedArguments else {
        throw TLAError.semantic(
            line: line,
            message: "'\(method)' takes \(expectedArguments) argument(s), "
                + "found \(arguments.count)"
        )
    }
    var resolvedArgument: Expr?
    if let argument = arguments.first {
        let substituted = try resolveEnumLiterals(
            substituting(argument, assignments: path.substitutions),
            expected: elementType, types: types, enums: context.enums
        )
        let argumentType = try inferType(of: substituted, types: types, enums: context.enums)
        if let argumentType, !assignmentCompatible(expected: elementType, actual: argumentType) {
            throw TLAError.semantic(
                line: line,
                message: "'\(method)' argument is \(argumentType.swiftName) "
                    + "but '\(name)' holds \(elementType.swiftName)"
            )
        }
        resolvedArgument = substituted
    }
    if path.terminated {
        return [path]
    }
    let currentValue = substituting(
        Expr(.identifier(name), line: line), assignments: path.substitutions
    )
    let updated: Expr
    switch method {
    case "append":
        updated = Expr(.append(base: currentValue, element: resolvedArgument!), line: line)
    case "removeFirst":
        updated = Expr(.tail(base: currentValue), line: line)
    case "insert":
        updated = Expr(.setInsert(base: currentValue, element: resolvedArgument!), line: line)
    default:
        updated = Expr(.setRemove(base: currentValue, element: resolvedArgument!), line: line)
    }
    var result = path
    if let existing = result.assignments.firstIndex(where: { $0.name == name }) {
        result.assignments[existing] = (name: name, value: updated)
    } else {
        result.assignments.append((name: name, value: updated))
    }
    return [result]
}

func isOptional(_ type: ValueType) -> Bool {
    if case .optional = type { return true }
    return false
}

/// Validates an `if let` / `guard let` binding and returns the resolved
/// optional expression and its wrapped type. The binding name must not
/// shadow a top-level declaration, parameter, or earlier binding: in the
/// generated TLA+ there is no scope for it to shadow in.
private func resolveOptionalBinding(
    name: String,
    value: Expr,
    path: ActionPath,
    types: [String: ValueType],
    context: AnalysisContext,
    line: Int
) throws(TLAError) -> (resolved: Expr, wrapped: ValueType) {
    if reservedNames.contains(name) || context.variableNames.contains(name)
        || context.constantNames.contains(name) || context.parameterNames.contains(name)
        || context.enums[name] != nil || path.localTypes[name] != nil {
        throw TLAError.semantic(
            line: line,
            message: "binding '\(name)' collides with an existing name; rename the binding"
        )
    }
    let resolved = try resolveEnumLiterals(
        substituting(value, assignments: path.substitutions),
        expected: nil, types: types, enums: context.enums
    )
    let type = try inferType(of: resolved, types: types, enums: context.enums)
    guard let type, case .optional(let wrapped) = type else {
        throw TLAError.semantic(
            line: line,
            message: "'if let' / 'guard let' requires an optional value, found "
                + (type?.swiftName ?? "nil")
        )
    }
    return (resolved, wrapped)
}

private func expandBody(
    _ body: [Stmt],
    into path: ActionPath,
    context: AnalysisContext
) throws(TLAError) -> [ActionPath] {
    var paths = [path]
    for inner in body {
        var next: [ActionPath] = []
        for branchPath in paths {
            next.append(contentsOf: try expand(inner, into: branchPath, context: context))
        }
        paths = next
    }
    return paths
}

/// A switch is a choice of paths, like if/else: each case's enabling
/// condition is `subject = pattern` (several patterns disjoin), and
/// `default` is the negation of every other pattern. Exhaustiveness
/// follows the Swift compiler: enum and Bool switches must cover every
/// value or have a default; Int and String switches require a default.
private func expandSwitch(
    subject: Expr,
    cases: [SwitchCase],
    into path: ActionPath,
    line: Int,
    context: AnalysisContext
) throws(TLAError) -> [ActionPath] {
    let types = context.types.merging(path.localTypes) { _, local in local }
    let enums = context.enums
    let resolvedSubject = try resolveEnumLiterals(
        substituting(subject, assignments: path.substitutions),
        expected: nil, types: types, enums: enums
    )
    guard let subjectType = try inferType(of: resolvedSubject, types: types, enums: enums) else {
        throw TLAError.semantic(
            line: subject.line,
            message: "cannot infer the type of the switch subject"
        )
    }

    var defaultCount = 0
    var covered: [Value] = []
    var patternGuards: [Expr?] = []
    for switchCase in cases {
        guard let patterns = switchCase.patterns else {
            defaultCount += 1
            patternGuards.append(nil)
            continue
        }
        var equalities: [Expr] = []
        for pattern in patterns {
            let resolved = try resolveEnumLiterals(
                pattern, expected: subjectType, types: types, enums: enums
            )
            let patternType = try inferType(of: resolved, types: types, enums: enums)
            if let patternType, patternType != subjectType {
                throw TLAError.semantic(
                    line: pattern.line,
                    message: "switch pattern is \(patternType.swiftName) "
                        + "but the subject is \(subjectType.swiftName)"
                )
            }
            covered.append(try patternValue(resolved, context: context))
            equalities.append(Expr(
                .binary(.equal, resolvedSubject, resolved), line: pattern.line
            ))
        }
        patternGuards.append(disjunction(equalities))
    }
    guard defaultCount <= 1 else {
        throw TLAError.semantic(line: line, message: "switch has more than one 'default' case")
    }
    if defaultCount == 0 {
        switch subjectType {
        case .enumeration(_, let caseNames):
            let coveredNames = Set(covered.compactMap { value -> String? in
                if case .enumeration(_, let caseName) = value { return caseName }
                return nil
            })
            let missing = caseNames.filter { !coveredNames.contains($0) }
            if !missing.isEmpty {
                throw TLAError.semantic(
                    line: line,
                    message: "switch over \(subjectType.swiftName) is not exhaustive; "
                        + "missing \(missing.map { ".\($0)" }.joined(separator: ", ")) "
                        + "(add the cases or a 'default')"
                )
            }
        case .bool:
            if !(covered.contains(.bool(true)) && covered.contains(.bool(false))) {
                throw TLAError.semantic(
                    line: line,
                    message: "switch over Bool is not exhaustive; "
                        + "cover both true and false or add a 'default'"
                )
            }
        case .int, .string:
            throw TLAError.semantic(
                line: line,
                message: "switch over \(subjectType.swiftName) is not exhaustive; "
                    + "add a 'default' case"
            )
        case .dictionary, .optional, .array, .set:
            throw TLAError.semantic(
                line: line,
                message: "switch over \(subjectType.swiftName) is not supported yet; "
                    + "use 'if' / 'guard' conditions instead"
            )
        }
    }

    var results: [ActionPath] = []
    for (switchCase, patternGuard) in zip(cases, patternGuards) {
        var casePath = path
        if let patternGuard {
            if !path.terminated { casePath.guards.append(patternGuard) }
        } else if !covered.isEmpty {
            // default: none of the other patterns matched.
            let equalities = covered.map { value in
                Expr(.binary(.equal, resolvedSubject, Expr(.literal(value), line: line)), line: line)
            }
            if !path.terminated { casePath.guards.append(negated(disjunction(equalities))) }
        }
        results.append(contentsOf: try expandBody(switchCase.body, into: casePath, context: context))
    }
    return results
}

/// The value a switch pattern matches. Only literals, enum cases, and
/// constants may be patterns; a variable or parameter pattern would be a
/// value binding in Swift, which is not supported yet.
private func patternValue(_ pattern: Expr, context: AnalysisContext) throws(TLAError) -> Value {
    switch pattern.kind {
    case .literal, .unary(.negate, _):
        return try evaluate(pattern, environment: context.constantValues)
    case .identifier(let name):
        guard let value = context.constantValues[name] else {
            throw TLAError.semantic(
                line: pattern.line,
                message: "switch pattern '\(name)' is not a literal or constant; "
                    + "value-binding patterns are not supported yet"
            )
        }
        return value
    case .memberAccess, .unary, .binary, .dictionaryLiteral, .index,
         .dictionaryUpdate, .nilLiteral, .coalesce, .unwrap,
         .arrayLiteral, .setLiteral, .member, .call, .append, .tail,
         .arrayUpdate, .setInsert, .setRemove:
        throw TLAError.semantic(
            line: pattern.line,
            message: "switch patterns must be literals, enum cases, or constants"
        )
    }
}

private func disjunction(_ expressions: [Expr]) -> Expr {
    expressions.dropFirst().reduce(expressions[0]) { result, next in
        Expr(.binary(.or, result, next), line: next.line)
    }
}

/// Replaces identifiers in `expression` with their already-assigned
/// right-hand sides, so the result refers only to the pre-state. Inserted
/// subtrees are not re-substituted: they already refer to the pre-state.
func substituting(_ expression: Expr, assignments: [(name: String, value: Expr)]) -> Expr {
    switch expression.kind {
    case .literal, .memberAccess, .nilLiteral:
        return expression
    case .dictionaryLiteral(let entries):
        return Expr(
            .dictionaryLiteral(entries.map {
                DictionaryLiteralEntry(
                    key: substituting($0.key, assignments: assignments),
                    value: substituting($0.value, assignments: assignments)
                )
            }),
            line: expression.line
        )
    case .index(let base, let key):
        return Expr(
            .index(
                base: substituting(base, assignments: assignments),
                key: substituting(key, assignments: assignments)
            ),
            line: expression.line
        )
    case .dictionaryUpdate(let base, let key, let value):
        return Expr(
            .dictionaryUpdate(
                base: substituting(base, assignments: assignments),
                key: substituting(key, assignments: assignments),
                value: substituting(value, assignments: assignments)
            ),
            line: expression.line
        )
    case .coalesce(let left, let right):
        return Expr(
            .coalesce(
                substituting(left, assignments: assignments),
                substituting(right, assignments: assignments)
            ),
            line: expression.line
        )
    case .unwrap(let inner):
        return Expr(.unwrap(substituting(inner, assignments: assignments)), line: expression.line)
    case .arrayLiteral(let elements):
        return Expr(
            .arrayLiteral(elements.map { substituting($0, assignments: assignments) }),
            line: expression.line
        )
    case .setLiteral(let elements):
        return Expr(
            .setLiteral(elements.map { substituting($0, assignments: assignments) }),
            line: expression.line
        )
    case .member(let base, let name):
        return Expr(
            .member(base: substituting(base, assignments: assignments), name: name),
            line: expression.line
        )
    case .call(let base, let method, let arguments):
        return Expr(
            .call(
                base: substituting(base, assignments: assignments),
                method: method,
                arguments: arguments.map { substituting($0, assignments: assignments) }
            ),
            line: expression.line
        )
    case .append(let base, let element):
        return Expr(
            .append(
                base: substituting(base, assignments: assignments),
                element: substituting(element, assignments: assignments)
            ),
            line: expression.line
        )
    case .tail(let base):
        return Expr(.tail(base: substituting(base, assignments: assignments)), line: expression.line)
    case .arrayUpdate(let base, let index, let value):
        return Expr(
            .arrayUpdate(
                base: substituting(base, assignments: assignments),
                index: substituting(index, assignments: assignments),
                value: substituting(value, assignments: assignments)
            ),
            line: expression.line
        )
    case .setInsert(let base, let element):
        return Expr(
            .setInsert(
                base: substituting(base, assignments: assignments),
                element: substituting(element, assignments: assignments)
            ),
            line: expression.line
        )
    case .setRemove(let base, let element):
        return Expr(
            .setRemove(
                base: substituting(base, assignments: assignments),
                element: substituting(element, assignments: assignments)
            ),
            line: expression.line
        )
    case .identifier(let name):
        if let assignment = assignments.first(where: { $0.name == name }) {
            return assignment.value
        }
        return expression
    case .unary(let unaryOperator, let inner):
        return Expr(.unary(unaryOperator, substituting(inner, assignments: assignments)), line: expression.line)
    case .binary(let binaryOperator, let left, let right):
        return Expr(
            .binary(
                binaryOperator,
                substituting(left, assignments: assignments),
                substituting(right, assignments: assignments)
            ),
            line: expression.line
        )
    }
}

func negated(_ expression: Expr) -> Expr {
    if case .unary(.not, let inner) = expression.kind {
        return inner
    }
    if case .literal(.bool(let value)) = expression.kind {
        return Expr(.literal(.bool(!value)), line: expression.line)
    }
    return Expr(.unary(.not, expression), line: expression.line)
}

func valueType(of value: Value, enums: [String: EnumDecl] = [:]) -> ValueType {
    switch value {
    case .int: return .int
    case .bool: return .bool
    case .string: return .string
    case .enumeration(let typeName, let caseName):
        return .enumeration(name: typeName, cases: enums[typeName]?.cases ?? [caseName])
    case .dictionary(let entries):
        guard let first = entries.first else {
            return .dictionary(key: .string, value: .int, keys: [])
        }
        let keyType = valueType(of: first.key, enums: enums)
        return .dictionary(
            key: keyType,
            value: valueType(of: first.value, enums: enums),
            keys: canonicalKeys(entries.map(\.key), keyType: keyType)
        )
    case .optional(let wrapped):
        return .optional(wrapped.map { valueType(of: $0, enums: enums) } ?? .int)
    case .array(let elements):
        return .array(element: elements.first.map { valueType(of: $0, enums: enums) } ?? .int)
    case .set(let elements):
        return .set(element: elements.first.map { valueType(of: $0, enums: enums) } ?? .int)
    }
}

/// The key domain of a dictionary type in canonical order: enum cases in
/// declaration order, String keys sorted. Two dictionary types with the
/// same domain then compare equal however the literal was written.
func canonicalKeys(_ keys: [Value], keyType: ValueType) -> [Value] {
    if case .enumeration(_, let cases) = keyType {
        return keys.sorted { left, right in
            let leftIndex = cases.firstIndex(of: caseName(of: left) ?? "") ?? cases.count
            let rightIndex = cases.firstIndex(of: caseName(of: right) ?? "") ?? cases.count
            return leftIndex < rightIndex
        }
    }
    return keys.sorted { $0.description < $1.description }
}

private func caseName(of value: Value) -> String? {
    if case .enumeration(_, let caseName) = value { return caseName }
    return nil
}

/// Whether a value of `actual` type may be assigned where `expected` is
/// declared: exact match, optional promotion (`pending = 3`), and
/// dictionary key domains must match exactly.
func assignmentCompatible(expected: ValueType, actual: ValueType) -> Bool {
    if expected == actual { return true }
    if case .optional(let wrapped) = expected {
        return assignmentCompatible(expected: wrapped, actual: actual)
    }
    if case .array(let expectedElement) = expected,
       case .array(let actualElement) = actual {
        return assignmentCompatible(expected: expectedElement, actual: actualElement)
    }
    if case .set(let expectedElement) = expected,
       case .set(let actualElement) = actual {
        return assignmentCompatible(expected: expectedElement, actual: actualElement)
    }
    return false
}

/// Whether two types may be compared with `==`: assignment compatibility
/// either way, plus dictionaries with the same key/value types but
/// different key domains (comparing against a partial literal).
func equalityCompatible(_ left: ValueType, _ right: ValueType) -> Bool {
    if assignmentCompatible(expected: left, actual: right)
        || assignmentCompatible(expected: right, actual: left) {
        return true
    }
    if case .dictionary(let leftKey, let leftValue, _) = left,
       case .dictionary(let rightKey, let rightValue, _) = right {
        return leftKey == rightKey && equalityCompatible(leftValue, rightValue)
    }
    if case .array(let leftElement) = left, case .array(let rightElement) = right {
        return equalityCompatible(leftElement, rightElement)
    }
    if case .set(let leftElement) = left, case .set(let rightElement) = right {
        return equalityCompatible(leftElement, rightElement)
    }
    // An array literal compares against a set variable: Swift spells
    // set literals as array literals, so `[.a, .b] == seen` is a set
    // comparison. Analysis rewrites the literal where it can; this
    // covers the cases where the expected type was not yet known.
    if case .set(let leftElement) = left, case .array(let rightElement) = right {
        return equalityCompatible(leftElement, rightElement)
    }
    if case .array(let leftElement) = left, case .set(let rightElement) = right {
        return equalityCompatible(leftElement, rightElement)
    }
    return false
}

/// The declared type of a constant/variable: the annotation reconciled
/// with the initial value. A String-keyed dictionary's key domain comes
/// from its initial keys; an enum-keyed one must initialise every case.
func reconciledType(
    name: String,
    annotation: ValueType?,
    inferred: ValueType?,
    value: Value,
    line: Int,
    enums: [String: EnumDecl]
) throws(TLAError) -> ValueType {
    guard let annotation else {
        if let inferred { return inferred }
        throw TLAError.semantic(
            line: line,
            message: "cannot infer the type of '\(name)'; add a type annotation"
        )
    }
    if case .dictionary(let keyType, let dictValueType, let keys) = annotation {
        guard case .dictionary(let entries) = value else {
            throw TLAError.semantic(
                line: line,
                message: "'\(name)' is annotated \(annotation.swiftName) "
                    + "but its value is \(valueType(of: value, enums: enums).swiftName)"
            )
        }
        var seen: Set<Value> = []
        for entry in entries where !seen.insert(entry.key).inserted {
            throw TLAError.semantic(
                line: line,
                message: "dictionary '\(name)' has duplicate key \(entry.key)"
            )
        }
        if case .enumeration = keyType {
            let missing = keys.filter { !seen.contains($0) }
            if !missing.isEmpty {
                throw TLAError.semantic(
                    line: line,
                    message: "dictionary '\(name)' must initialise every \(keyType.swiftName) case; "
                        + "missing \(missing.map { "\($0)" }.joined(separator: ", "))"
                )
            }
            if let inferred, case .dictionary(_, let inferredValue, _) = inferred,
               !assignmentCompatible(expected: dictValueType, actual: inferredValue) {
                throw TLAError.semantic(
                    line: line,
                    message: "'\(name)' is annotated \(annotation.swiftName) "
                        + "but its values are \(inferredValue.swiftName)"
                )
            }
            let extra = entries.map(\.key).filter { !keys.contains($0) }
            if !extra.isEmpty {
                throw TLAError.semantic(
                    line: line,
                    message: "dictionary '\(name)' has keys outside \(keyType.swiftName): "
                        + extra.map { "\($0)" }.joined(separator: ", ")
                )
            }
            return annotation
        }
        // String keys: the initial keys are the domain.
        if let inferred, case .dictionary(_, let inferredValue, _) = inferred,
           !assignmentCompatible(expected: dictValueType, actual: inferredValue) {
            throw TLAError.semantic(
                line: line,
                message: "'\(name)' is annotated \(annotation.swiftName) "
                    + "but its values are \(inferredValue.swiftName)"
            )
        }
        return .dictionary(
            key: keyType, value: dictValueType,
            keys: canonicalKeys(entries.map(\.key), keyType: keyType)
        )
    }
    if case .optional(nil) = value, !isOptional(annotation) {
        throw TLAError.semantic(
            line: line,
            message: "'\(name)' is annotated \(annotation.swiftName) but its value is nil"
        )
    }
    if let inferred, !assignmentCompatible(expected: annotation, actual: inferred) {
        throw TLAError.semantic(
            line: line,
            message: "'\(name)' is annotated \(annotation.swiftName) "
                + "but its value is \(inferred.swiftName)"
        )
    }
    return annotation
}

/// Resolves a written type annotation. A String-keyed dictionary's key
/// domain is filled in from its initial value (see `reconciledType`).
func resolveAnnotation(
    _ annotation: TypeAnnotation,
    line: Int,
    enums: [String: EnumDecl]
) throws(TLAError) -> ValueType {
    switch annotation {
    case .named(let name):
        return try resolveType(named: name, line: line, enums: enums)
    case .optional(let wrapped):
        let wrappedType = try resolveAnnotation(wrapped, line: line, enums: enums)
        switch wrappedType {
        case .optional:
            throw TLAError.semantic(
                line: line, message: "nested optionals are not supported yet"
            )
        case .dictionary:
            throw TLAError.semantic(
                line: line, message: "optional dictionaries are not supported yet"
            )
        case .array, .set:
            throw TLAError.semantic(
                line: line, message: "optional collections are not supported yet"
            )
        case .int, .bool, .string, .enumeration:
            return .optional(wrappedType)
        }
    case .array(let element), .set(let element):
        let elementType = try resolveAnnotation(element, line: line, enums: enums)
        switch elementType {
        case .dictionary, .array, .set:
            throw TLAError.semantic(
                line: line,
                message: "nested collections are not supported yet; "
                    + "elements must be Int, Bool, String, an enum, or an optional of those"
            )
        case .int, .bool, .string, .enumeration, .optional:
            break
        }
        if case .array = annotation {
            return .array(element: elementType)
        }
        return .set(element: elementType)
    case .dictionary(let key, let value):
        let keyType = try resolveAnnotation(key, line: line, enums: enums)
        let valueType = try resolveAnnotation(value, line: line, enums: enums)
        switch valueType {
        case .dictionary, .array, .set:
            throw TLAError.semantic(
                line: line, message: "nested collections are not supported yet"
            )
        case .int, .bool, .string, .enumeration, .optional:
            break
        }
        switch keyType {
        case .enumeration(let name, let cases):
            return .dictionary(
                key: keyType, value: valueType,
                keys: cases.map { .enumeration(typeName: name, caseName: $0) }
            )
        case .string:
            return .dictionary(key: keyType, value: valueType, keys: [])
        default:
            throw TLAError.semantic(
                line: line,
                message: "dictionary keys must be an enum or String, found \(keyType.swiftName)"
            )
        }
    }
}

/// Resolves a type annotation as written: a built-in, or a model enum.
func resolveType(
    named name: String,
    line: Int,
    enums: [String: EnumDecl]
) throws(TLAError) -> ValueType {
    if let builtIn = ValueType(swiftName: name) { return builtIn }
    if let enumDecl = enums[name] {
        return .enumeration(name: enumDecl.name, cases: enumDecl.cases)
    }
    throw TLAError.semantic(
        line: line,
        message: "unsupported type '\(name)'; only Int, Bool, String, "
            + "enums declared in the model, and collections of those are supported yet"
    )
}

/// Rewrites `.alice` / `Account.alice` to enum literals. An unqualified
/// case needs an expected type (assignment target, annotation, the other
/// side of an equality, a switch subject); without one it is a semantic
/// error rather than a guess, as in Swift.
func resolveEnumLiterals(
    _ expression: Expr,
    expected: ValueType?,
    types: [String: ValueType],
    enums: [String: EnumDecl]
) throws(TLAError) -> Expr {
    func resolve(_ inner: Expr, _ expected: ValueType?) throws(TLAError) -> Expr {
        try resolveEnumLiterals(inner, expected: expected, types: types, enums: enums)
    }
    switch expression.kind {
    case .literal, .identifier, .nilLiteral:
        return expression
    case .dictionaryLiteral(let entries):
        var keyExpected: ValueType?
        var valueExpected: ValueType?
        if case .dictionary(let key, let value, _) = expected {
            keyExpected = key
            valueExpected = value
        }
        var resolvedEntries: [DictionaryLiteralEntry] = []
        for entry in entries {
            resolvedEntries.append(DictionaryLiteralEntry(
                key: try resolve(entry.key, keyExpected),
                value: try resolve(entry.value, valueExpected)
            ))
        }
        return Expr(.dictionaryLiteral(resolvedEntries), line: expression.line)
    case .index(let base, let key):
        let resolvedBase = try resolve(base, nil)
        var keyExpected: ValueType?
        if let baseType = try? inferType(of: resolvedBase, types: types, enums: enums) {
            switch baseType {
            case .dictionary(let keyType, _, _):
                keyExpected = keyType
            case .array:
                keyExpected = .int
            default:
                break
            }
        }
        return Expr(
            .index(base: resolvedBase, key: try resolve(key, keyExpected)),
            line: expression.line
        )
    case .dictionaryUpdate(let base, let key, let value):
        let resolvedBase = try resolve(base, expected)
        var keyExpected: ValueType?
        var valueExpected: ValueType?
        if case .dictionary(let keyType, let valueType, _) = expected {
            keyExpected = keyType
            valueExpected = valueType
        }
        return Expr(
            .dictionaryUpdate(
                base: resolvedBase,
                key: try resolve(key, keyExpected),
                value: try resolve(value, valueExpected)
            ),
            line: expression.line
        )
    case .arrayLiteral(let elements), .setLiteral(let elements):
        // A set literal is written as an array literal; the expected
        // type decides which one this is.
        var elementExpected: ValueType?
        var isSet = false
        if case .setLiteral = expression.kind { isSet = true }
        switch expected {
        case .array(let element):
            elementExpected = element
        case .set(let element):
            elementExpected = element
            isSet = true
        default:
            break
        }
        var resolved: [Expr] = []
        for element in elements {
            resolved.append(try resolve(element, elementExpected))
        }
        return Expr(
            isSet ? .setLiteral(resolved) : .arrayLiteral(resolved),
            line: expression.line
        )
    case .member(let base, let name):
        return Expr(
            .member(base: try resolve(base, nil), name: name),
            line: expression.line
        )
    case .call(let base, let method, let arguments):
        let resolvedBase = try resolve(base, nil)
        var argumentExpected: ValueType?
        if let baseType = try? inferType(of: resolvedBase, types: types, enums: enums) {
            switch baseType {
            case .array(let element), .set(let element):
                argumentExpected = element
            default:
                break
            }
        }
        var resolvedArguments: [Expr] = []
        for argument in arguments {
            resolvedArguments.append(try resolve(argument, argumentExpected))
        }
        return Expr(
            .call(base: resolvedBase, method: method, arguments: resolvedArguments),
            line: expression.line
        )
    case .append(let base, let element):
        return Expr(
            .append(base: try resolve(base, expected), element: try resolve(element, nil)),
            line: expression.line
        )
    case .tail(let base):
        return Expr(.tail(base: try resolve(base, expected)), line: expression.line)
    case .arrayUpdate(let base, let index, let value):
        var valueExpected: ValueType?
        if case .array(let element) = expected {
            valueExpected = element
        }
        return Expr(
            .arrayUpdate(
                base: try resolve(base, expected),
                index: try resolve(index, .int),
                value: try resolve(value, valueExpected)
            ),
            line: expression.line
        )
    case .setInsert(let base, let element), .setRemove(let base, let element):
        var elementExpected: ValueType?
        if case .set(let setElement) = expected {
            elementExpected = setElement
        }
        let resolvedBase = try resolve(base, expected)
        let resolvedElement = try resolve(element, elementExpected)
        if case .setInsert = expression.kind {
            return Expr(
                .setInsert(base: resolvedBase, element: resolvedElement),
                line: expression.line
            )
        }
        return Expr(
            .setRemove(base: resolvedBase, element: resolvedElement),
            line: expression.line
        )
    case .coalesce(let left, let right):
        return Expr(
            .coalesce(try resolve(left, nil), try resolve(right, expected)),
            line: expression.line
        )
    case .unwrap(let inner):
        return Expr(.unwrap(try resolve(inner, nil)), line: expression.line)
    case .memberAccess(let typeName, let caseName):
        let enumDecl: EnumDecl
        if let typeName {
            guard let found = enums[typeName] else {
                throw TLAError.semantic(
                    line: expression.line,
                    message: "'\(typeName)' is not an enum declared in the model"
                )
            }
            enumDecl = found
            if let expected,
               !assignmentCompatible(
                   expected: expected,
                   actual: .enumeration(name: enumDecl.name, cases: enumDecl.cases)
               ) {
                throw TLAError.semantic(
                    line: expression.line,
                    message: "cannot use '\(typeName).\(caseName)' where "
                        + "\(expected.swiftName) is expected"
                )
            }
        } else {
            guard let expected else {
                throw TLAError.semantic(
                    line: expression.line,
                    message: "cannot infer the enum type of '.\(caseName)'; "
                        + "write the qualified case or add a type annotation"
                )
            }
            let unwrappedExpected: ValueType
            if case .optional(let wrapped) = expected {
                unwrappedExpected = wrapped
            } else {
                unwrappedExpected = expected
            }
            guard case .enumeration(let name, _) = unwrappedExpected, let found = enums[name] else {
                throw TLAError.semantic(
                    line: expression.line,
                    message: "'.\(caseName)' is not a \(expected.swiftName)"
                )
            }
            enumDecl = found
        }
        guard enumDecl.cases.contains(caseName) else {
            throw TLAError.semantic(
                line: expression.line,
                message: "enum '\(enumDecl.name)' has no case '\(caseName)' "
                    + "(cases: \(enumDecl.cases.joined(separator: ", ")))"
            )
        }
        return Expr(
            .literal(.enumeration(typeName: enumDecl.name, caseName: caseName)),
            line: expression.line
        )
    case .unary(.not, let inner):
        return Expr(.unary(.not, try resolve(inner, .bool)), line: expression.line)
    case .unary(.negate, let inner):
        return Expr(.unary(.negate, try resolve(inner, .int)), line: expression.line)
    case .binary(let binaryOperator, let left, let right):
        switch binaryOperator {
        case .and, .or:
            return Expr(
                .binary(binaryOperator, try resolve(left, .bool), try resolve(right, .bool)),
                line: expression.line
            )
        case .equal, .notEqual:
            // Each side's type is the other side's expected type, so
            // `owner == .alice` and `.alice == owner` both resolve.
            let resolvedLeft = try resolve(left, typeHint(of: right, types: types, enums: enums))
            let resolvedRight = try resolve(
                right, typeHint(of: resolvedLeft, types: types, enums: enums)
            )
            return Expr(.binary(binaryOperator, resolvedLeft, resolvedRight), line: expression.line)
        case .add:
            return Expr(
                .binary(binaryOperator, try resolve(left, expected), try resolve(right, expected)),
                line: expression.line
            )
        case .subtract, .multiply, .less, .lessOrEqual, .greater, .greaterOrEqual:
            return Expr(
                .binary(binaryOperator, try resolve(left, .int), try resolve(right, .int)),
                line: expression.line
            )
        }
    }
}

/// The type an expression is already known to have, for resolving an
/// unqualified enum case on the other side of an equality. `nil` when not
/// yet known; real errors (unknown names) are left for `inferType`.
private func typeHint(
    of expression: Expr,
    types: [String: ValueType],
    enums: [String: EnumDecl]
) -> ValueType? {
    try? inferType(of: expression, types: types, enums: enums)
}

/// Lightweight type inference over the subset. Returns `nil` only when the
/// type genuinely cannot be known yet; throws on unknown names and on
/// operand mismatches that are already decidable.
func inferType(
    of expression: Expr,
    types: [String: ValueType],
    enums: [String: EnumDecl] = [:]
) throws(TLAError) -> ValueType? {
    switch expression.kind {
    case .literal(let value):
        return valueType(of: value, enums: enums)
    case .memberAccess(let typeName, _):
        // Normally resolved to a literal before inference; a qualified
        // case still has a known type, an unqualified one does not yet.
        guard let typeName else { return nil }
        guard let enumDecl = enums[typeName] else {
            throw TLAError.semantic(
                line: expression.line,
                message: "'\(typeName)' is not an enum declared in the model"
            )
        }
        return .enumeration(name: enumDecl.name, cases: enumDecl.cases)
    case .identifier(let name):
        guard let type = types[name] else {
            throw TLAError.semantic(line: expression.line, message: "unknown name '\(name)'")
        }
        return type
    case .nilLiteral:
        return nil
    case .dictionaryLiteral(let entries):
        guard !entries.isEmpty else { return nil }
        var inferredKeyType: ValueType?
        var accumulatedValueType: ValueType?
        var keys: [Value] = []
        for entry in entries {
            let entryKeyType = try inferType(of: entry.key, types: types, enums: enums)
            let entryValueType = try inferType(of: entry.value, types: types, enums: enums)
            if let inferredKeyType, let entryKeyType, inferredKeyType != entryKeyType {
                throw TLAError.semantic(
                    line: entry.key.line,
                    message: "dictionary keys must all have the same type; "
                        + "found \(inferredKeyType.swiftName) and \(entryKeyType.swiftName)"
                )
            }
            if let accumulatedValueType, let entryValueType,
               !equalityCompatible(accumulatedValueType, entryValueType) {
                throw TLAError.semantic(
                    line: entry.value.line,
                    message: "dictionary values must all have the same type; "
                        + "found \(accumulatedValueType.swiftName) and \(entryValueType.swiftName)"
                )
            }
            inferredKeyType = inferredKeyType ?? entryKeyType
            // A nil value makes the value type optional once a wrapped
            // value is seen; all-nil needs an annotation.
            if let entryValueType {
                if let accumulatedValueType,
                   assignmentCompatible(expected: accumulatedValueType, actual: entryValueType) {
                    // keep the wider type
                } else {
                    accumulatedValueType = entryValueType
                }
            }
            switch entry.key.kind {
            case .literal(let keyValue):
                if keys.contains(keyValue) {
                    throw TLAError.semantic(
                        line: entry.key.line,
                        message: "duplicate dictionary key \(keyValue)"
                    )
                }
                keys.append(keyValue)
            default:
                throw TLAError.semantic(
                    line: entry.key.line,
                    message: "dictionary literal keys must be literals or enum cases"
                )
            }
        }
        guard let inferredKeyType else { return nil }
        switch inferredKeyType {
        case .enumeration, .string:
            break
        default:
            throw TLAError.semantic(
                line: expression.line,
                message: "dictionary keys must be an enum or String, found \(inferredKeyType.swiftName)"
            )
        }
        if let accumulatedValueType, case .dictionary = accumulatedValueType {
            throw TLAError.semantic(
                line: expression.line, message: "nested dictionaries are not supported yet"
            )
        }
        return .dictionary(
            key: inferredKeyType,
            value: accumulatedValueType ?? .optional(.int),
            keys: canonicalKeys(keys, keyType: inferredKeyType)
        )
    case .index(let base, let key):
        let baseType = try inferType(of: base, types: types, enums: enums)
        if case .array(let element) = baseType {
            let indexType = try inferType(of: key, types: types, enums: enums)
            if let indexType, indexType != .int {
                throw TLAError.semantic(
                    line: key.line,
                    message: "array index is \(indexType.swiftName), expected Int"
                )
            }
            return element
        }
        guard case .dictionary(let keyType, let valueType, let keys) = baseType else {
            throw TLAError.semantic(
                line: expression.line,
                message: "subscript requires a dictionary or array, found "
                    + (baseType?.swiftName ?? "an unknown type")
            )
        }
        let actualKeyType = try inferType(of: key, types: types, enums: enums)
        if let actualKeyType, actualKeyType != keyType {
            throw TLAError.semantic(
                line: key.line,
                message: "dictionary key is \(actualKeyType.swiftName) "
                    + "but the dictionary is keyed by \(keyType.swiftName)"
            )
        }
        if case .literal(let keyValue) = key.kind {
            if !keys.contains(keyValue) {
                throw TLAError.semantic(
                    line: key.line,
                    message: "key \(keyValue) is not in the dictionary's key domain "
                        + "(\(keys.map { "\($0)" }.joined(separator: ", ")))"
                )
            }
        } else if case .string = keyType {
            // A dynamic String key ranges over {"", "a", "b"}, which is
            // not a subset of the dictionary's keys: the read would not
            // be total. Enum keys range over exactly the domain.
            throw TLAError.semantic(
                line: key.line,
                message: "a dynamic String key is not supported; its domain is not "
                    + "a subset of the dictionary's keys. Use an enum key or a literal"
            )
        }
        return valueType
    case .dictionaryUpdate(let base, _, _):
        return try inferType(of: base, types: types, enums: enums)
    case .arrayLiteral(let elements), .setLiteral(let elements):
        guard !elements.isEmpty else { return nil }
        var accumulated: ValueType?
        for element in elements {
            let elementType = try inferType(of: element, types: types, enums: enums)
            if let accumulated, let elementType,
               !equalityCompatible(accumulated, elementType) {
                throw TLAError.semantic(
                    line: element.line,
                    message: "collection elements must all have the same type; "
                        + "found \(accumulated.swiftName) and \(elementType.swiftName)"
                )
            }
            if let elementType {
                if let accumulated,
                   assignmentCompatible(expected: accumulated, actual: elementType) {
                    // keep the wider type
                } else {
                    accumulated = elementType
                }
            }
        }
        guard let accumulated else { return nil }
        switch accumulated {
        case .dictionary, .array, .set:
            throw TLAError.semantic(
                line: expression.line, message: "nested collections are not supported yet"
            )
        case .int, .bool, .string, .enumeration, .optional:
            break
        }
        if case .setLiteral = expression.kind {
            return .set(element: accumulated)
        }
        return .array(element: accumulated)
    case .member(let base, let name):
        let baseType = try inferType(of: base, types: types, enums: enums)
        switch (name, baseType) {
        case ("count", .array), ("count", .set):
            return .int
        case ("isEmpty", .array), ("isEmpty", .set):
            return .bool
        case ("first", .array(let element)):
            return .optional(element)
        case ("count", _), ("isEmpty", _), ("first", _):
            throw TLAError.semantic(
                line: expression.line,
                message: "'.\(name)' requires \(name == "first" ? "an array" : "an array or set"), "
                    + "found \(baseType?.swiftName ?? "an unknown type")"
            )
        default:
            throw TLAError.semantic(
                line: expression.line,
                message: "member '.\(name)' is not supported; collections support "
                    + ".count, .isEmpty, and .first (arrays)"
            )
        }
    case .call(let base, let method, let arguments):
        let baseType = try inferType(of: base, types: types, enums: enums)
        switch method {
        case "contains":
            let elementType: ValueType
            switch baseType {
            case .array(let element), .set(let element):
                elementType = element
            default:
                throw TLAError.semantic(
                    line: expression.line,
                    message: "'contains' requires an array or set, "
                        + "found \(baseType?.swiftName ?? "an unknown type")"
                )
            }
            guard arguments.count == 1 else {
                throw TLAError.semantic(
                    line: expression.line,
                    message: "'contains' takes 1 argument, found \(arguments.count)"
                )
            }
            let argumentType = try inferType(of: arguments[0], types: types, enums: enums)
            if let argumentType, !equalityCompatible(elementType, argumentType) {
                throw TLAError.semantic(
                    line: arguments[0].line,
                    message: "'contains' argument is \(argumentType.swiftName) "
                        + "but the collection holds \(elementType.swiftName)"
                )
            }
            return .bool
        case "append", "removeFirst", "insert", "remove":
            throw TLAError.semantic(
                line: expression.line,
                message: "'\(method)' is only supported as a statement on a state "
                    + "variable; its return value is not supported "
                    + "(read .first / .contains first)"
            )
        default:
            throw TLAError.semantic(
                line: expression.line,
                message: "method '\(method)' is not supported; collections support "
                    + "append, removeFirst, insert, remove, and contains"
            )
        }
    case .append(let base, _), .tail(let base), .arrayUpdate(let base, _, _),
         .setInsert(let base, _), .setRemove(let base, _):
        return try inferType(of: base, types: types, enums: enums)
    case .coalesce(let left, let right):
        let leftType = try inferType(of: left, types: types, enums: enums)
        let rightType = try inferType(of: right, types: types, enums: enums)
        if let leftType {
            guard case .optional(let wrapped) = leftType else {
                throw TLAError.semantic(
                    line: expression.line,
                    message: "'??' requires an optional on the left, found \(leftType.swiftName)"
                )
            }
            if let rightType, !assignmentCompatible(expected: wrapped, actual: rightType),
               !assignmentCompatible(expected: .optional(wrapped), actual: rightType) {
                throw TLAError.semantic(
                    line: expression.line,
                    message: "'??' default is \(rightType.swiftName) "
                        + "but the optional wraps \(wrapped.swiftName)"
                )
            }
            return rightType.flatMap { assignmentCompatible(expected: .optional(wrapped), actual: $0) && $0 != wrapped ? $0 : wrapped } ?? wrapped
        }
        return rightType
    case .unwrap(let inner):
        let innerType = try inferType(of: inner, types: types, enums: enums)
        if case .optional(let wrapped) = innerType {
            return wrapped
        }
        return innerType
    case .unary(.not, let inner):
        let innerType = try inferType(of: inner, types: types, enums: enums)
        if let innerType, innerType != .bool {
            throw TLAError.semantic(
                line: expression.line,
                message: "'!' requires Bool, found \(innerType.swiftName)"
            )
        }
        return .bool
    case .unary(.negate, let inner):
        let innerType = try inferType(of: inner, types: types, enums: enums)
        if let innerType, innerType != .int {
            throw TLAError.semantic(
                line: expression.line,
                message: "unary '-' requires Int, found \(innerType.swiftName)"
            )
        }
        return .int
    case .binary(let binaryOperator, let left, let right):
        let leftType = try inferType(of: left, types: types, enums: enums)
        let rightType = try inferType(of: right, types: types, enums: enums)
        func require(_ expected: ValueType, _ symbol: String) throws(TLAError) {
            for type in [leftType, rightType] {
                if let type, type != expected {
                    throw TLAError.semantic(
                        line: expression.line,
                        message: "'\(symbol)' requires \(expected.swiftName), found \(type.swiftName)"
                    )
                }
            }
        }
        switch binaryOperator {
        case .and:
            try require(.bool, "&&")
            return .bool
        case .or:
            try require(.bool, "||")
            return .bool
        case .add:
            if leftType == .string || rightType == .string {
                try require(.string, "+")
                return .string
            }
            try require(.int, "+")
            return .int
        case .subtract:
            try require(.int, "-")
            return .int
        case .multiply:
            try require(.int, "*")
            return .int
        case .less, .lessOrEqual, .greater, .greaterOrEqual:
            try require(.int, "comparison")
            return .bool
        case .equal, .notEqual:
            if let leftType, let rightType, !equalityCompatible(leftType, rightType) {
                throw TLAError.semantic(
                    line: expression.line,
                    message: "cannot compare \(leftType.swiftName) with \(rightType.swiftName)"
                )
            }
            return .bool
        }
    }
}

func evaluate(_ expression: Expr, environment: [String: Value]) throws(TLAError) -> Value {
    switch expression.kind {
    case .literal(let value):
        return value
    case .identifier(let name):
        guard let value = environment[name] else {
            throw TLAError.evaluation(message: "unknown name '\(name)'")
        }
        return value
    case .memberAccess(_, let caseName):
        throw TLAError.evaluation(message: "unresolved enum case '.\(caseName)'")
    case .nilLiteral:
        return .optional(nil)
    case .dictionaryLiteral(let entries):
        var evaluated: [DictionaryEntry] = []
        for entry in entries {
            evaluated.append(DictionaryEntry(
                key: try evaluate(entry.key, environment: environment),
                value: try evaluate(entry.value, environment: environment)
            ))
        }
        return .dictionary(evaluated)
    case .arrayLiteral(let elements):
        var evaluated: [Value] = []
        for element in elements {
            evaluated.append(try evaluate(element, environment: environment))
        }
        return .array(evaluated)
    case .setLiteral(let elements):
        var evaluated: [Value] = []
        for element in elements {
            evaluated.append(try evaluate(element, environment: environment))
        }
        return .set(canonicalSetElements(evaluated))
    case .member(let base, let name):
        let baseValue = try evaluate(base, environment: environment)
        switch (name, baseValue) {
        case ("count", .array(let elements)), ("count", .set(let elements)):
            return .int(elements.count)
        case ("isEmpty", .array(let elements)), ("isEmpty", .set(let elements)):
            return .bool(elements.isEmpty)
        case ("first", .array(let elements)):
            return .optional(elements.first)
        default:
            throw TLAError.evaluation(message: "member '.\(name)' on \(baseValue)")
        }
    case .call(let base, let method, let arguments):
        guard method == "contains", arguments.count == 1 else {
            throw TLAError.evaluation(message: "method '\(method)' is not an expression")
        }
        let baseValue = try evaluate(base, environment: environment)
        let element = try evaluate(arguments[0], environment: environment)
        switch baseValue {
        case .array(let elements), .set(let elements):
            return .bool(elements.contains { valuesEqual($0, element) })
        default:
            throw TLAError.evaluation(message: "'contains' on \(baseValue)")
        }
    case .append(let base, let element):
        let baseValue = try evaluate(base, environment: environment)
        guard case .array(let elements) = baseValue else {
            throw TLAError.evaluation(message: "append on a non-array value")
        }
        return .array(elements + [try evaluate(element, environment: environment)])
    case .tail(let base):
        let baseValue = try evaluate(base, environment: environment)
        guard case .array(let elements) = baseValue else {
            throw TLAError.evaluation(message: "removeFirst on a non-array value")
        }
        guard !elements.isEmpty else {
            throw TLAError.evaluation(
                message: "removeFirst() on an empty array (Swift traps here)"
            )
        }
        return .array(Array(elements.dropFirst()))
    case .arrayUpdate(let base, let index, let value):
        let baseValue = try evaluate(base, environment: environment)
        let indexValue = try evaluate(index, environment: environment)
        guard case .array(var elements) = baseValue, case .int(let position) = indexValue else {
            throw TLAError.evaluation(message: "array update on a non-array value")
        }
        guard elements.indices.contains(position) else {
            throw TLAError.evaluation(
                message: "array index \(position) out of bounds (count \(elements.count))"
            )
        }
        elements[position] = try evaluate(value, environment: environment)
        return .array(elements)
    case .setInsert(let base, let element):
        let baseValue = try evaluate(base, environment: environment)
        guard case .set(let elements) = baseValue else {
            throw TLAError.evaluation(message: "insert on a non-set value")
        }
        return .set(canonicalSetElements(
            elements + [try evaluate(element, environment: environment)]
        ))
    case .setRemove(let base, let element):
        let baseValue = try evaluate(base, environment: environment)
        guard case .set(let elements) = baseValue else {
            throw TLAError.evaluation(message: "remove on a non-set value")
        }
        let removed = try evaluate(element, environment: environment)
        return .set(elements.filter { !valuesEqual($0, removed) })
    case .index(let base, let key):
        let baseValue = try evaluate(base, environment: environment)
        let keyValue = try evaluate(key, environment: environment)
        if case .array(let elements) = baseValue {
            guard case .int(let position) = keyValue else {
                throw TLAError.evaluation(message: "array index is not an Int")
            }
            guard elements.indices.contains(position) else {
                throw TLAError.evaluation(
                    message: "array index \(position) out of bounds (count \(elements.count))"
                )
            }
            return elements[position]
        }
        guard case .dictionary(let entries) = baseValue,
              let entry = entries.first(where: { $0.key == keyValue }) else {
            throw TLAError.evaluation(message: "dictionary has no value for key \(keyValue)")
        }
        return entry.value
    case .dictionaryUpdate(let base, let key, let value):
        let baseValue = try evaluate(base, environment: environment)
        let keyValue = try evaluate(key, environment: environment)
        let newValue = try evaluate(value, environment: environment)
        guard case .dictionary(var entries) = baseValue else {
            throw TLAError.evaluation(message: "dictionary update on a non-dictionary value")
        }
        if let index = entries.firstIndex(where: { $0.key == keyValue }) {
            entries[index] = DictionaryEntry(key: keyValue, value: newValue)
        } else {
            entries.append(DictionaryEntry(key: keyValue, value: newValue))
        }
        return .dictionary(entries)
    case .coalesce(let left, let right):
        let leftValue = try evaluate(left, environment: environment)
        if case .optional(let wrapped) = leftValue {
            if let wrapped { return wrapped }
            return try evaluate(right, environment: environment)
        }
        return leftValue
    case .unwrap(let inner):
        let innerValue = try evaluate(inner, environment: environment)
        if case .optional(let wrapped) = innerValue {
            guard let wrapped else {
                throw TLAError.evaluation(message: "unwrapped nil")
            }
            return wrapped
        }
        return innerValue
    case .unary(.not, let inner):
        guard case .bool(let value) = try evaluate(inner, environment: environment) else {
            throw TLAError.evaluation(message: "'!' requires Bool")
        }
        return .bool(!value)
    case .unary(.negate, let inner):
        guard case .int(let value) = try evaluate(inner, environment: environment) else {
            throw TLAError.evaluation(message: "unary '-' requires Int")
        }
        if value == Int.min {
            throw TLAError.evaluation(message: "integer overflow negating \(value)")
        }
        return .int(-value)
    case .binary(.and, let left, let right):
        guard case .bool(let leftValue) = try evaluate(left, environment: environment) else {
            throw TLAError.evaluation(message: "'&&' requires Bool")
        }
        if !leftValue { return .bool(false) }
        guard case .bool(let rightValue) = try evaluate(right, environment: environment) else {
            throw TLAError.evaluation(message: "'&&' requires Bool")
        }
        return .bool(rightValue)
    case .binary(.or, let left, let right):
        guard case .bool(let leftValue) = try evaluate(left, environment: environment) else {
            throw TLAError.evaluation(message: "'||' requires Bool")
        }
        if leftValue { return .bool(true) }
        guard case .bool(let rightValue) = try evaluate(right, environment: environment) else {
            throw TLAError.evaluation(message: "'||' requires Bool")
        }
        return .bool(rightValue)
    case .binary(let binaryOperator, let left, let right):
        let leftValue = try evaluate(left, environment: environment)
        let rightValue = try evaluate(right, environment: environment)
        switch binaryOperator {
        case .add:
            if case .string(let leftString) = leftValue, case .string(let rightString) = rightValue {
                return .string(leftString + rightString)
            }
            return .int(try intOperation(leftValue, rightValue, "+") { $0.addingReportingOverflow($1) })
        case .subtract:
            return .int(try intOperation(leftValue, rightValue, "-") { $0.subtractingReportingOverflow($1) })
        case .multiply:
            return .int(try intOperation(leftValue, rightValue, "*") { $0.multipliedReportingOverflow(by: $1) })
        case .less:
            let pair = try intPair(leftValue, rightValue, "<")
            return .bool(pair.0 < pair.1)
        case .lessOrEqual:
            let pair = try intPair(leftValue, rightValue, "<=")
            return .bool(pair.0 <= pair.1)
        case .greater:
            let pair = try intPair(leftValue, rightValue, ">")
            return .bool(pair.0 > pair.1)
        case .greaterOrEqual:
            let pair = try intPair(leftValue, rightValue, ">=")
            return .bool(pair.0 >= pair.1)
        case .equal:
            return .bool(valuesEqual(leftValue, rightValue))
        case .notEqual:
            return .bool(!valuesEqual(leftValue, rightValue))
        case .and, .or:
            throw TLAError.evaluation(message: "unreachable")
        }
    }
}

private func intPair(_ left: Value, _ right: Value, _ symbol: String) throws(TLAError) -> (Int, Int) {
    guard case .int(let leftInt) = left, case .int(let rightInt) = right else {
        throw TLAError.evaluation(message: "'\(symbol)' requires Int operands")
    }
    return (leftInt, rightInt)
}

private func intOperation(
    _ left: Value,
    _ right: Value,
    _ symbol: String,
    _ operation: (Int, Int) -> (partialValue: Int, overflow: Bool)
) throws(TLAError) -> Int {
    let pair = try intPair(left, right, symbol)
    let result = operation(pair.0, pair.1)
    if result.overflow {
        throw TLAError.evaluation(message: "integer overflow computing \(pair.0) \(symbol) \(pair.1)")
    }
    return result.partialValue
}


/// Equality with optional promotion: `pending == 3` and `pending == nil`
/// compare against the wrapped value / nil. Dictionaries compare as
/// functions, independent of entry order.
func valuesEqual(_ left: Value, _ right: Value) -> Bool {
    if left == right { return true }
    if case .optional(let wrapped) = left {
        return wrapped.map { valuesEqual($0, right) } ?? false
    }
    if case .optional(let wrapped) = right {
        return wrapped.map { valuesEqual(left, $0) } ?? false
    }
    if case .dictionary(let leftEntries) = left,
       case .dictionary(let rightEntries) = right {
        guard leftEntries.count == rightEntries.count else { return false }
        return leftEntries.allSatisfy { entry in
            rightEntries.first(where: { $0.key == entry.key })
                .map { valuesEqual(entry.value, $0.value) } ?? false
        }
    }
    if case .array(let leftElements) = left, case .array(let rightElements) = right {
        guard leftElements.count == rightElements.count else { return false }
        return zip(leftElements, rightElements).allSatisfy { valuesEqual($0, $1) }
    }
    // A set literal may reach comparison as an array literal.
    let leftSet: [Value]?
    let rightSet: [Value]?
    switch (left, right) {
    case (.set(let elements), .set(let other)), (.set(let elements), .array(let other)),
         (.array(let elements), .set(let other)):
        leftSet = elements
        rightSet = other
    default:
        leftSet = nil
        rightSet = nil
    }
    if let leftSet, let rightSet {
        let canonicalLeft = canonicalSetElements(leftSet)
        let canonicalRight = canonicalSetElements(rightSet)
        guard canonicalLeft.count == canonicalRight.count else { return false }
        return zip(canonicalLeft, canonicalRight).allSatisfy { valuesEqual($0, $1) }
    }
    return false
}


/// Wraps a value to its declared type: `pending = 3` stores
/// `.optional(.int(3))`, and dictionary entries wrap to the value type,
/// so state equality and traces do not depend on how a value was written.
func normalized(_ value: Value, as type: ValueType) -> Value {
    switch type {
    case .optional(let wrapped):
        if case .optional(let inner) = value {
            return .optional(inner.map { normalized($0, as: wrapped) })
        }
        return .optional(normalized(value, as: wrapped))
    case .dictionary(_, let valueType, _):
        if case .dictionary(let entries) = value {
            return .dictionary(entries.map {
                DictionaryEntry(key: $0.key, value: normalized($0.value, as: valueType))
            })
        }
        return value
    case .array(let element):
        if case .array(let elements) = value {
            return .array(elements.map { normalized($0, as: element) })
        }
        return value
    case .set(let element):
        switch value {
        case .set(let elements), .array(let elements):
            return .set(canonicalSetElements(elements.map { normalized($0, as: element) }))
        default:
            return value
        }
    case .int, .bool, .string, .enumeration:
        return value
    }
}
