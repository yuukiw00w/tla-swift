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

struct AnalyzedAction: Equatable, Sendable {
    let name: String
    let parameters: [ParameterDecl]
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
    for variable in model.variables { try declare(name: variable.name, line: variable.line) }
    for constant in model.constants { try declare(name: constant.name, line: constant.line) }
    for function in model.functions { try declare(name: function.name, line: function.line) }

    // Constants may refer to earlier constants only.
    var constantValues: [String: Value] = [:]
    var constantTypes: [String: ValueType] = [:]
    for constant in model.constants {
        let type = try inferType(of: constant.value, types: constantTypes)
        if let annotation = constant.annotation, let type, annotation != type {
            throw TLAError.semantic(
                line: constant.line,
                message: "'\(constant.name)' is annotated \(annotation.swiftName) "
                    + "but its value is \(type.swiftName)"
            )
        }
        let value = try evaluate(constant.value, environment: constantValues)
        constantValues[constant.name] = value
        constantTypes[constant.name] = constant.annotation ?? type ?? valueType(of: value)
    }

    // Initial values may refer to constants, not to other variables.
    var variableTypes: [String: ValueType] = [:]
    var initialValues: [Value] = []
    for variable in model.variables {
        let type = try inferType(of: variable.initial, types: constantTypes)
        if let annotation = variable.annotation, let type, annotation != type {
            throw TLAError.semantic(
                line: variable.line,
                message: "'\(variable.name)' is annotated \(annotation.swiftName) "
                    + "but its initial value is \(type.swiftName)"
            )
        }
        let value = try evaluate(variable.initial, environment: constantValues)
        initialValues.append(value)
        variableTypes[variable.name] = variable.annotation ?? type ?? valueType(of: value)
    }

    let allTypes = variableTypes.merging(constantTypes) { _, constant in constant }
    var actions: [AnalyzedAction] = []
    var invariants: [AnalyzedInvariant] = []
    for function in model.functions {
        if function.returnsBool {
            invariants.append(try analyzeInvariant(function, types: allTypes))
        } else {
            actions.append(try analyzeAction(function, model: model, types: allTypes))
        }
    }

    return AnalyzedModel(
        variables: model.variables,
        variableTypes: variableTypes,
        initialValues: initialValues,
        constants: model.constants,
        constantValues: constantValues,
        constantTypes: constantTypes,
        actions: actions,
        invariants: invariants
    )
}

private func analyzeInvariant(
    _ function: FunctionDecl,
    types: [String: ValueType]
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
    case .assign, .ifElse, .guardElse, .returnVoid:
        throw TLAError.semantic(
            line: function.body[0].line,
            message: "invariant '\(function.name)' must be a single Bool expression, not statements"
        )
    }
    let type = try inferType(of: expression, types: types)
    if let type, type != .bool {
        throw TLAError.semantic(
            line: expression.line,
            message: "invariant '\(function.name)' must be Bool, found \(type.swiftName)"
        )
    }
    return AnalyzedInvariant(name: function.name, expression: expression, line: function.line)
}

private func analyzeAction(
    _ function: FunctionDecl,
    model: Model,
    types: [String: ValueType]
) throws(TLAError) -> AnalyzedAction {
    let variableNames = Set(model.variables.map(\.name))
    let constantNames = Set(model.constants.map(\.name))
    // A parameter must not shadow a top-level name: in the generated TLA+
    // they would be the same identifier. The same parameter name in
    // different actions is fine; each definition binds its own.
    var parameterTypes: [String: ValueType] = [:]
    for parameter in function.parameters {
        if reservedNames.contains(parameter.name) {
            throw TLAError.semantic(
                line: parameter.line,
                message: "'\(parameter.name)' is reserved in the generated TLA+ module"
            )
        }
        if variableNames.contains(parameter.name) || constantNames.contains(parameter.name)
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
        parameterTypes[parameter.name] = parameter.type
    }
    let types = types.merging(parameterTypes) { _, parameter in parameter }
    var paths = [ActionPath()]
    for statement in function.body {
        var next: [ActionPath] = []
        for path in paths {
            next.append(contentsOf: try expand(
                statement,
                into: path,
                variableNames: variableNames,
                constantNames: constantNames,
                parameterNames: Set(parameterTypes.keys),
                types: types
            ))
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
        parameters: function.parameters,
        paths: paths,
        line: function.line
    )
}

private func expand(
    _ statement: Stmt,
    into path: ActionPath,
    variableNames: Set<String>,
    constantNames: Set<String>,
    parameterNames: Set<String>,
    types: [String: ValueType]
) throws(TLAError) -> [ActionPath] {
    switch statement.kind {
    case .assign(let name, let value):
        if constantNames.contains(name) {
            throw TLAError.semantic(line: statement.line, message: "cannot assign to constant '\(name)'")
        }
        if parameterNames.contains(name) {
            throw TLAError.semantic(line: statement.line, message: "cannot assign to parameter '\(name)'")
        }
        guard variableNames.contains(name) else {
            throw TLAError.semantic(
                line: statement.line,
                message: "cannot assign to undeclared name '\(name)'; declare it with 'var' at top level"
            )
        }
        let substituted = substituting(value, assignments: path.assignments)
        let type = try inferType(of: substituted, types: types)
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
        let substituted = substituting(condition, assignments: path.assignments)
        let type = try inferType(of: substituted, types: types)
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
            var branchPaths = [start]
            for inner in body {
                var next: [ActionPath] = []
                for branchPath in branchPaths {
                    next.append(contentsOf: try expand(
                        inner,
                        into: branchPath,
                        variableNames: variableNames,
                        constantNames: constantNames,
                        parameterNames: parameterNames,
                        types: types
                    ))
                }
                branchPaths = next
            }
            results.append(contentsOf: branchPaths)
        }
        return results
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
            let substituted = substituting(condition, assignments: path.assignments)
            let type = try inferType(of: substituted, types: types)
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
        _ = try inferType(of: expression, types: types)
        throw TLAError.semantic(
            line: statement.line,
            message: "expression statements in actions are not supported; "
                + "assign to a state variable instead"
        )
    }
}

/// Replaces identifiers in `expression` with their already-assigned
/// right-hand sides, so the result refers only to the pre-state. Inserted
/// subtrees are not re-substituted: they already refer to the pre-state.
func substituting(_ expression: Expr, assignments: [(name: String, value: Expr)]) -> Expr {
    switch expression.kind {
    case .literal:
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

func valueType(of value: Value) -> ValueType {
    switch value {
    case .int: return .int
    case .bool: return .bool
    case .string: return .string
    }
}

/// Lightweight type inference over the subset. Returns `nil` only when the
/// type genuinely cannot be known yet; throws on unknown names and on
/// operand mismatches that are already decidable.
func inferType(of expression: Expr, types: [String: ValueType]) throws(TLAError) -> ValueType? {
    switch expression.kind {
    case .literal(let value):
        return valueType(of: value)
    case .identifier(let name):
        guard let type = types[name] else {
            throw TLAError.semantic(line: expression.line, message: "unknown name '\(name)'")
        }
        return type
    case .unary(.not, let inner):
        let innerType = try inferType(of: inner, types: types)
        if let innerType, innerType != .bool {
            throw TLAError.semantic(
                line: expression.line,
                message: "'!' requires Bool, found \(innerType.swiftName)"
            )
        }
        return .bool
    case .unary(.negate, let inner):
        let innerType = try inferType(of: inner, types: types)
        if let innerType, innerType != .int {
            throw TLAError.semantic(
                line: expression.line,
                message: "unary '-' requires Int, found \(innerType.swiftName)"
            )
        }
        return .int
    case .binary(let binaryOperator, let left, let right):
        let leftType = try inferType(of: left, types: types)
        let rightType = try inferType(of: right, types: types)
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
