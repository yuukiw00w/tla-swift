func generateTLA(model: AnalyzedModel, moduleName: String) -> String {
    var lines: [String] = []
    lines.append("---- MODULE \(moduleName) ----")
    lines.append("EXTENDS Integers, Sequences, FiniteSets, TLC")
    let variableNames = model.variables.map(\.name)
    if !variableNames.isEmpty {
        lines.append("VARIABLES \(variableNames.joined(separator: ", "))")
    }
    lines.append("vars == <<\(variableNames.joined(separator: ", "))>>")
    for constant in model.constants {
        lines.append("\(constant.name) == \(tlaExpression(constant.value, types: model.types))")
    }
    let initialConjuncts = zip(model.variables, model.initialValues).map { variable, _ in
        "\(variable.name) = \(tlaExpression(variable.initial, types: model.types))"
    }
    lines.append(definition(name: "Init", conjuncts: initialConjuncts, empty: "TRUE"))
    for action in model.actions {
        lines.append(actionDefinition(action, model: model))
    }
    if model.actions.isEmpty {
        lines.append("Next == FALSE")
    } else if model.actions.count == 1 {
        lines.append("Next == \(nextDisjunct(model.actions[0]))")
    } else if model.actions.allSatisfy({ $0.parameters.isEmpty }) {
        lines.append("Next == \(model.actions.map(\.name).joined(separator: " \\/ "))")
    } else {
        // A bullet list, so each \E binds only its own action call; in
        // `\E amount \in -3..3 : deposit(amount) \/ reset` the existential
        // would scope over the whole disjunction.
        let body = model.actions.map { "    \\/ \(nextDisjunct($0))" }.joined(separator: "\n")
        lines.append("Next ==\n\(body)")
    }
    lines.append("Spec == /\\ Init")
    lines.append("        /\\ [][Next]_vars")
    for invariant in model.invariants {
        lines.append("\(invariant.name) == \(tlaExpression(invariant.expression, types: model.types))")
    }
    lines.append("====")
    return lines.joined(separator: "\n") + "\n"
}

/// `name == conjunct` on one line, or a `/\` list when there are several.
private func definition(name: String, conjuncts: [String], empty: String) -> String {
    switch conjuncts.count {
    case 0:
        return "\(name) == \(empty)"
    case 1:
        return "\(name) == \(conjuncts[0])"
    default:
        let body = conjuncts.map { "    /\\ \($0)" }.joined(separator: "\n")
        return "\(name) ==\n\(body)"
    }
}

/// One disjunct of `Next`: the action name, or an existential over each
/// parameter's bounded domain, as in tla-ts's printed frame.
private func nextDisjunct(_ action: AnalyzedAction) -> String {
    guard !action.parameters.isEmpty else { return action.name }
    let binders = action.parameters
        .map { "\($0.name) \\in \($0.type.tlaDomain)" }
        .joined(separator: ", ")
    let arguments = action.parameters.map(\.name).joined(separator: ", ")
    return "\\E \(binders) : \(action.name)(\(arguments))"
}

private func actionDefinition(_ action: AnalyzedAction, model: AnalyzedModel) -> String {
    let paths = action.paths.map { pathConjuncts($0, action: action, model: model) }
    let name = action.parameters.isEmpty
        ? action.name
        : "\(action.name)(\(action.parameters.map(\.name).joined(separator: ", ")))"
    if paths.count == 1 {
        return definition(name: name, conjuncts: paths[0], empty: "UNCHANGED vars")
    }
    let body = paths.map { conjuncts -> String in
        if conjuncts.count == 1 {
            return "    \\/ \(conjuncts[0])"
        }
        let inner = conjuncts.map { "       /\\ \($0)" }.joined(separator: "\n")
        return "    \\/\n\(inner)"
    }.joined(separator: "\n")
    return "\(name) ==\n\(body)"
}

private func pathConjuncts(
    _ path: ActionPath,
    action: AnalyzedAction,
    model: AnalyzedModel
) -> [String] {
    // Parameter types join the model types so string concatenation through
    // a String parameter still prints as \o.
    let types = model.types.merging(
        Dictionary(uniqueKeysWithValues: action.parameters.map { ($0.name, $0.type) })
    ) { _, parameter in parameter }
    var conjuncts = path.guards.map { tlaExpression($0, types: types) }
    let variableOrder = Dictionary(
        uniqueKeysWithValues: model.variables.enumerated().map { ($0.element.name, $0.offset) }
    )
    let assignments = path.assignments.sorted {
        (variableOrder[$0.name] ?? 0) < (variableOrder[$1.name] ?? 0)
    }
    for assignment in assignments {
        conjuncts.append("\(assignment.name)' = \(tlaExpression(assignment.value, types: types))")
    }
    let assignedNames = Set(path.assignments.map(\.name))
    let unchanged = model.variables.map(\.name).filter { !assignedNames.contains($0) }
    if unchanged.count == 1 {
        conjuncts.append("UNCHANGED \(unchanged[0])")
    } else if unchanged.count > 1 {
        conjuncts.append("UNCHANGED <<\(unchanged.joined(separator: ", "))>>")
    }
    return conjuncts
}

func tlaExpression(_ expression: Expr, types: [String: ValueType]) -> String {
    print(expression, types: types, parentPrecedence: 0, isRightChild: false)
}

private func print(
    _ expression: Expr,
    types: [String: ValueType],
    parentPrecedence: Int,
    isRightChild: Bool
) -> String {
    switch expression.kind {
    case .literal(let value):
        switch value {
        case .int(let int): return String(int)
        case .bool(let bool): return bool ? "TRUE" : "FALSE"
        case .string(let string): return "\"\(escapeTLAString(string))\""
        case .enumeration(_, let caseName):
            // Cases are strings in TLA+, as tla-ts prints a literal union.
            return "\"\(escapeTLAString(caseName))\""
        }
    case .memberAccess(_, let caseName):
        // Resolved to a literal during analysis; this is only a fallback.
        return "\"\(escapeTLAString(caseName))\""
    case .identifier(let name):
        return name
    case .unary(.not, let inner):
        let innerText = print(inner, types: types, parentPrecedence: 7, isRightChild: true)
        return "~\(innerText)"
    case .unary(.negate, let inner):
        if case .literal(.int(let value)) = inner.kind {
            return "-\(value)"
        }
        let innerText = print(inner, types: types, parentPrecedence: 7, isRightChild: true)
        return "-\(innerText)"
    case .binary(let binaryOperator, let left, let right):
        // String concatenation is sequence concatenation in TLA+.
        let isStringConcat = binaryOperator == .add
            && (inferredType(of: left, types: types) == .string
                || inferredType(of: right, types: types) == .string)
        let symbol = isStringConcat ? "\\o" : binaryOperator.tlaSymbol
        let precedence = binaryOperator.precedence
        let leftText = print(left, types: types, parentPrecedence: precedence, isRightChild: false)
        let rightText = print(right, types: types, parentPrecedence: precedence, isRightChild: true)
        let text = "\(leftText) \(symbol) \(rightText)"
        // TLA+ does not give /\ and \/ the Swift && / || precedence split,
        // so a mixed conjunction/disjunction is always parenthesised.
        let mixedLogic = (binaryOperator == .and && parentPrecedence == BinaryOperator.or.precedence)
            || (binaryOperator == .or && parentPrecedence == BinaryOperator.and.precedence)
        let needsParentheses = mixedLogic
            || precedence < parentPrecedence
            || (isRightChild && precedence == parentPrecedence && !isAssociative(binaryOperator))
        return needsParentheses ? "(\(text))" : text
    }
}

private func isAssociative(_ binaryOperator: BinaryOperator) -> Bool {
    switch binaryOperator {
    case .add, .multiply, .and, .or: return true
    case .subtract, .less, .lessOrEqual, .greater, .greaterOrEqual, .equal, .notEqual: return false
    }
}

private func inferredType(of expression: Expr, types: [String: ValueType]) -> ValueType? {
    // Types were already validated during analysis; this only distinguishes
    // string concatenation from integer addition for printing.
    try? inferType(of: expression, types: types)
}

private func escapeTLAString(_ string: String) -> String {
    var result = ""
    for character in string {
        switch character {
        case "\\": result += "\\\\"
        case "\"": result += "\\\""
        case "\n": result += "\\n"
        case "\t": result += "\\t"
        default: result.append(character)
        }
    }
    return result
}
