/// A single execution path through an action: guard conditions that must
/// hold for the action to be enabled, and the resulting assignments.
/// Assignment right-hand sides refer to the pre-state (sequential Swift
/// semantics are compiled away by substitution).
struct ActionPath: Equatable, Sendable {
    var guards: [Expr] = []
    var assignments: [(name: String, value: Expr)] = []
    /// The path hit a bare `return`: later statements do not run on it.
    var terminated = false

    static func == (lhs: ActionPath, rhs: ActionPath) -> Bool {
        lhs.guards == rhs.guards
            && lhs.terminated == rhs.terminated
            && lhs.assignments.count == rhs.assignments.count
            && zip(lhs.assignments, rhs.assignments).allSatisfy { $0.name == $1.name && $0.value == $1.value }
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
    "IF", "THEN", "ELSE", "LET", "IN", "CASE", "OTHER",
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
        if let annotationName = constant.annotation {
            annotation = try resolveType(named: annotationName, line: constant.line, enums: enums)
        }
        let resolved = try resolveEnumLiterals(
            constant.value, expected: annotation, types: constantTypes, enums: enums
        )
        let type = try inferType(of: resolved, types: constantTypes, enums: enums)
        if let annotation, let type, annotation != type {
            throw TLAError.semantic(
                line: constant.line,
                message: "'\(constant.name)' is annotated \(annotation.swiftName) "
                    + "but its value is \(type.swiftName)"
            )
        }
        let value = try evaluate(resolved, environment: constantValues)
        constantValues[constant.name] = value
        constantTypes[constant.name] = annotation ?? type ?? valueType(of: value, enums: enums)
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
        if let annotationName = variable.annotation {
            annotation = try resolveType(named: annotationName, line: variable.line, enums: enums)
        }
        let resolved = try resolveEnumLiterals(
            variable.initial, expected: annotation, types: constantTypes, enums: enums
        )
        let type = try inferType(of: resolved, types: constantTypes, enums: enums)
        if let annotation, let type, annotation != type {
            throw TLAError.semantic(
                line: variable.line,
                message: "'\(variable.name)' is annotated \(annotation.swiftName) "
                    + "but its initial value is \(type.swiftName)"
            )
        }
        let value = try evaluate(resolved, environment: constantValues)
        initialValues.append(value)
        variableTypes[variable.name] = annotation ?? type ?? valueType(of: value, enums: enums)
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
    case .assign, .ifElse, .guardElse, .switchStmt, .returnVoid:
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
        let type = try resolveType(named: parameter.typeName, line: parameter.line, enums: enums)
        parameterTypes[parameter.name] = type
        analyzedParameters.append(AnalyzedParameter(
            label: parameter.label, name: parameter.name, type: type, line: parameter.line
        ))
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
    let types = context.types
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
            substituting(value, assignments: path.assignments),
            expected: types[name], types: types, enums: enums
        )
        let type = try inferType(of: substituted, types: types, enums: enums)
        if let type, let expected = types[name], type != expected {
            throw TLAError.semantic(
                line: statement.line,
                message: "cannot assign \(type.swiftName) to '\(name)' of type \(expected.swiftName)"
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
    case .ifElse(let condition, let thenBody, let elseBody):
        let substituted = try resolveEnumLiterals(
            substituting(condition, assignments: path.assignments),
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
                substituting(condition, assignments: path.assignments),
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
        let resolved = try resolveEnumLiterals(expression, expected: nil, types: types, enums: enums)
        _ = try inferType(of: resolved, types: types, enums: enums)
        throw TLAError.semantic(
            line: statement.line,
            message: "expression statements in actions are not supported; "
                + "assign to a state variable instead"
        )
    }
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
    let types = context.types
    let enums = context.enums
    let resolvedSubject = try resolveEnumLiterals(
        substituting(subject, assignments: path.assignments),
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
    case .memberAccess, .unary, .binary:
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
    case .literal, .memberAccess:
        return expression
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
            + "and enums declared in the model are supported yet"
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
    case .literal, .identifier:
        return expression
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
            if let expected, expected != .enumeration(name: enumDecl.name, cases: enumDecl.cases) {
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
            guard case .enumeration(let name, _) = expected, let found = enums[name] else {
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
            if let leftType, let rightType, leftType != rightType {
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
            return .bool(leftValue == rightValue)
        case .notEqual:
            return .bool(leftValue != rightValue)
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
