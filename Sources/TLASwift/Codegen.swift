func generateTLA(model: AnalyzedModel, moduleName: String) -> String {
    var lines: [String] = []
    lines.append("---- MODULE \(moduleName) ----")
    lines.append("EXTENDS Integers, Sequences, FiniteSets, TLC")
    if modelUsesNull(model) {
        // nil is the TLC model value Null, as in tla-ts; the .cfg assigns
        // CONSTANTS Null = Null.
        lines.append("CONSTANTS Null")
    }
    let variableNames = model.variables.map(\.name)
    if !variableNames.isEmpty {
        lines.append("VARIABLES \(variableNames.joined(separator: ", "))")
    }
    lines.append("vars == <<\(variableNames.joined(separator: ", "))>>")
    for constant in model.constants {
        lines.append("\(constant.name) == \(tlaExpression(constant.value, types: model.types))")
    }
    // Helpers and computed properties are operators, defined before
    // Init in dependency order. A referenced invariant is promoted
    // here too, so every use follows its definition.
    for analyzedOperator in model.operators {
        let types = modelTypes(model).merging(
            Dictionary(uniqueKeysWithValues: analyzedOperator.parameters.map { ($0.name, $0.type) })
        ) { _, parameter in parameter }
        let name = analyzedOperator.parameters.isEmpty
            ? analyzedOperator.name
            : "\(analyzedOperator.name)(\(analyzedOperator.parameters.map(\.name).joined(separator: ", ")))"
        lines.append("\(name) == \(tlaExpression(analyzedOperator.expression, types: types))")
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
    // Fairness is per argument instance, as tla-ts prints it:
    // `\\A amount \\in -3..3 : WF_vars(deposit(amount))`.
    var specLines = ["Spec == /\\ Init", "        /\\ [][Next]_vars"]
    for action in model.actions {
        guard let fairness = action.fairness else { continue }
        let operatorName = fairness == .strong ? "SF_vars" : "WF_vars"
        if action.parameters.isEmpty {
            specLines.append("        /\\ \(operatorName)(\(action.name))")
        } else {
            let binders = action.parameters
                .map { "\($0.name) \\in \($0.type.tlaDomain(binder: $0.name))" }
                .joined(separator: ", ")
            let arguments = action.parameters.map(\.name).joined(separator: ", ")
            specLines.append(
                "        /\\ \\A \(binders) : \(operatorName)(\(action.name)(\(arguments)))"
            )
        }
    }
    lines.append(contentsOf: specLines)
    let emittedNames = Set(model.operators.map(\.name))
    // Predicate definitions first (invariants, temporal predicates,
    // constraints), then the temporal properties over them. A
    // constraint is a .cfg CONSTRAINT in TLC; .cfg support is a later
    // slice, so it is recorded as a comment naming the predicate.
    for analyzedOperator in model.allOperators
    where (analyzedOperator.kind == .invariant
        || analyzedOperator.kind == .temporal
        || analyzedOperator.kind == .constraint)
        && !emittedNames.contains(analyzedOperator.name) {
        lines.append(
            "\(analyzedOperator.name) == "
                + tlaExpression(analyzedOperator.expression, types: modelTypes(model))
        )
        if analyzedOperator.kind == .constraint {
            lines.append(
                "\\* CONSTRAINT \(analyzedOperator.name)"
                    + " (a .cfg entry, once .cfg support lands)"
            )
        }
    }
    let propertyCounts = Dictionary(
        grouping: model.temporalProperties, by: \.name
    ).mapValues(\.count)
    for property in model.temporalProperties {
        let definitionName = property.definitionName(
            siblingCount: propertyCounts[property.name] ?? 1
        )
        let body: String
        switch property.kind {
        case .eventually:
            body = "<>\(property.name)"
        case .alwaysEventually:
            body = "[]<>\(property.name)"
        case .eventuallyAlways:
            body = "<>[]\(property.name)"
        case .leadsTo:
            body = "\(property.name) ~> \(property.targetName ?? "")"
        }
        lines.append("\(definitionName) == \(body)")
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
        .map { "\($0.name) \\in \($0.type.tlaDomain(binder: $0.name))" }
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
    let types = modelTypes(model).merging(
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

/// Model types plus computed-property and invariant types, so a
/// reference to one prints with the right operators (e.g. string
/// concatenation through a computed String).
private func modelTypes(_ model: AnalyzedModel) -> [String: ValueType] {
    model.types.merging(
        Dictionary(uniqueKeysWithValues: model.allOperators
            .filter { $0.parameters.isEmpty }
            .map { ($0.name, $0.returnType) })
    ) { _, derived in derived }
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
        case .dictionary(let entries):
            return tlaDictionaryLiteral(entries.map {
                (key: $0.key, valueText: tlaLiteralValue($0.value))
            })
        case .optional(let wrapped):
            return wrapped.map(tlaLiteralValue) ?? "Null"
        case .array(let elements):
            return "<<\(elements.map(tlaLiteralValue).joined(separator: ", "))>>"
        case .set(let elements):
            return "{\(elements.map(tlaLiteralValue).joined(separator: ", "))}"
        }
    case .memberAccess(_, let caseName):
        // Resolved to a literal during analysis; this is only a fallback.
        return "\"\(escapeTLAString(caseName))\""
    case .nilLiteral:
        return "Null"
    case .dictionaryLiteral(let entries):
        return tlaDictionaryLiteral(entries.map { entry in
            (
                key: literalKeyValue(entry.key),
                valueText: print(entry.value, types: types, parentPrecedence: 0, isRightChild: false)
            )
        })
    case .arrayLiteral(let elements):
        let body = elements
            .map { print($0, types: types, parentPrecedence: 0, isRightChild: false) }
            .joined(separator: ", ")
        return "<<\(body)>>"
    case .setLiteral(let elements):
        let body = elements
            .map { print($0, types: types, parentPrecedence: 0, isRightChild: false) }
            .joined(separator: ", ")
        return "{\(body)}"
    case .member(let base, let name):
        let baseText = print(base, types: types, parentPrecedence: 8, isRightChild: false)
        let baseType = inferredType(of: base, types: types)
        switch (name, baseType) {
        case ("count", .array):
            return "Len(\(baseText))"
        case ("count", .set):
            return "Cardinality(\(baseText))"
        case ("isEmpty", .array):
            let text = "\(baseText) = <<>>"
            return parentPrecedence > BinaryOperator.equal.precedence ? "(\(text))" : text
        case ("isEmpty", .set):
            let text = "\(baseText) = {}"
            return parentPrecedence > BinaryOperator.equal.precedence ? "(\(text))" : text
        case ("first", .array):
            let text = "IF Len(\(baseText)) = 0 THEN Null ELSE Head(\(baseText))"
            return parentPrecedence > 0 ? "(\(text))" : text
        default:
            return baseText
        }
    case .call(let base, _, let arguments):
        // Only contains reaches code generation; mutating calls were
        // lowered to assignments during analysis.
        let baseText = print(base, types: types, parentPrecedence: 8, isRightChild: false)
        let argumentText = arguments.first.map {
            print($0, types: types, parentPrecedence: 0, isRightChild: false)
        } ?? ""
        if case .array = inferredType(of: base, types: types) {
            let text = "\\E index \\in DOMAIN \(baseText) : \(baseText)[index] = \(argumentText)"
            return parentPrecedence > 0 ? "(\(text))" : text
        }
        let text = "\(argumentText) \\in \(baseText)"
        return parentPrecedence > BinaryOperator.equal.precedence ? "(\(text))" : text
    case .append(let base, let element):
        let baseText = print(base, types: types, parentPrecedence: 0, isRightChild: false)
        let elementText = print(element, types: types, parentPrecedence: 0, isRightChild: false)
        return "Append(\(baseText), \(elementText))"
    case .tail(let base):
        let baseText = print(base, types: types, parentPrecedence: 0, isRightChild: false)
        return "Tail(\(baseText))"
    case .arrayUpdate(let base, let index, let value):
        let baseText = print(base, types: types, parentPrecedence: 0, isRightChild: false)
        let valueText = print(value, types: types, parentPrecedence: 0, isRightChild: false)
        return "[\(baseText) EXCEPT ![\(tlaArrayIndex(index, types: types))] = \(valueText)]"
    case .setInsert(let base, let element):
        let baseText = print(base, types: types, parentPrecedence: 5, isRightChild: false)
        let elementText = print(element, types: types, parentPrecedence: 0, isRightChild: false)
        let text = "\(baseText) \\cup {\(elementText)}"
        return parentPrecedence > 5 ? "(\(text))" : text
    case .setRemove(let base, let element):
        let baseText = print(base, types: types, parentPrecedence: 5, isRightChild: false)
        let elementText = print(element, types: types, parentPrecedence: 0, isRightChild: false)
        let text = "\(baseText) \\ {\(elementText)}"
        return parentPrecedence > 5 ? "(\(text))" : text
    case .index(let base, let key):
        let baseText = print(base, types: types, parentPrecedence: 8, isRightChild: false)
        if case .array = inferredType(of: base, types: types) {
            return "\(baseText)[\(tlaArrayIndex(key, types: types))]"
        }
        let keyText = print(key, types: types, parentPrecedence: 0, isRightChild: false)
        return "\(baseText)[\(keyText)]"
    case .dictionaryUpdate(let base, let key, let value):
        let baseText = print(base, types: types, parentPrecedence: 0, isRightChild: false)
        let keyText = print(key, types: types, parentPrecedence: 0, isRightChild: false)
        let valueText = print(value, types: types, parentPrecedence: 0, isRightChild: false)
        return "[\(baseText) EXCEPT ![\(keyText)] = \(valueText)]"
    case .coalesce(let left, let right):
        let leftText = print(left, types: types, parentPrecedence: 0, isRightChild: false)
        let rightText = print(right, types: types, parentPrecedence: 0, isRightChild: false)
        let text = "IF \(leftText) = Null THEN \(rightText) ELSE \(leftText)"
        return parentPrecedence > 0 ? "(\(text))" : text
    case .unwrap(let inner):
        // An unwrapped `queue.first` is just Head(queue): the binding
        // path already guards non-emptiness.
        if case .member(let base, "first") = inner.kind {
            let baseText = print(base, types: types, parentPrecedence: 0, isRightChild: false)
            return "Head(\(baseText))"
        }
        return print(inner, types: types, parentPrecedence: parentPrecedence, isRightChild: isRightChild)
    case .conditional(let condition, let thenExpr, let elseExpr):
        let conditionText = print(condition, types: types, parentPrecedence: 0, isRightChild: false)
        let thenText = print(thenExpr, types: types, parentPrecedence: 0, isRightChild: false)
        let elseText = print(elseExpr, types: types, parentPrecedence: 0, isRightChild: false)
        let text = "IF \(conditionText) THEN \(thenText) ELSE \(elseText)"
        return parentPrecedence > 0 ? "(\(text))" : text
    case .functionCall(let name, let arguments):
        guard !arguments.isEmpty else { return name }
        let argumentText = arguments
            .map { print($0.value, types: types, parentPrecedence: 0, isRightChild: false) }
            .joined(separator: ", ")
        return "\(name)(\(argumentText))"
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


private func tlaLiteralValue(_ value: Value) -> String {
    tlaExpression(Expr(.literal(value), line: 0), types: [:])
}

private func literalKeyValue(_ expression: Expr) -> Value? {
    if case .literal(let value) = expression.kind { return value }
    return nil
}

/// A dictionary literal as a TLA+ function. Identifier-like keys print as
/// a record, as tla-ts prints a TypeScript object
/// (`[alice |-> 2, bob |-> 2]`); other String keys use a CASE function
/// over the key set, since they cannot be record fields.
private func tlaDictionaryLiteral(_ entries: [(key: Value?, valueText: String)]) -> String {
    if entries.isEmpty {
        return "[key \\in {} |-> key]"
    }
    let fieldNames: [String?] = entries.map { entry in
        switch entry.key {
        case .enumeration(_, let caseName): return caseName
        case .string(let name) where isTLAIdentifier(name): return name
        default: return nil
        }
    }
    if fieldNames.allSatisfy({ $0 != nil }) {
        let body = zip(fieldNames, entries)
            .map { "\($0!) |-> \($1.valueText)" }
            .joined(separator: ", ")
        return "[\(body)]"
    }
    let keyTexts = entries.map { entry in
        entry.key.map(tlaLiteralValue) ?? "\"\""
    }
    let cases = zip(keyTexts, entries)
        .map { "key = \($0) -> \($1.valueText)" }
        .joined(separator: " [] ")
    return "[key \\in {\(keyTexts.joined(separator: ", "))} |-> CASE \(cases)]"
}

/// A Swift 0-based array index as a TLA+ 1-based sequence index.
private func tlaArrayIndex(_ index: Expr, types: [String: ValueType]) -> String {
    if case .literal(.int(let value)) = index.kind {
        return String(value + 1)
    }
    return "\(print(index, types: types, parentPrecedence: 5, isRightChild: false)) + 1"
}

private func isTLAIdentifier(_ name: String) -> Bool {
    guard let first = name.first, first.isLetter || first == "_" else { return false }
    return name.allSatisfy { $0.isLetter || $0.isNumber || $0 == "_" }
}

/// Whether the module mentions nil anywhere, and so must declare the
/// model value `Null`.
private func modelUsesNull(_ model: AnalyzedModel) -> Bool {
    func typeUsesNull(_ type: ValueType) -> Bool {
        switch type {
        case .optional: return true
        case .dictionary(_, let value, _): return typeUsesNull(value)
        case .array(let element), .set(let element): return typeUsesNull(element)
        case .int, .bool, .string, .enumeration: return false
        }
    }
    if model.variableTypes.values.contains(where: typeUsesNull) { return true }
    if model.constantTypes.values.contains(where: typeUsesNull) { return true }
    if model.actions.contains(where: { action in
        action.parameters.contains { typeUsesNull($0.type) }
    }) {
        return true
    }
    // `queue.first` prints Null even when no optional is declared.
    func expressionUsesNull(_ expression: Expr) -> Bool {
        switch expression.kind {
        case .nilLiteral, .member(_, "first"):
            return true
        case .literal(let value):
            if case .optional(nil) = value { return true }
            return false
        case .identifier, .memberAccess, .member:
            return false
        case .unary(_, let inner), .unwrap(let inner), .tail(let inner):
            return expressionUsesNull(inner)
        case .binary(_, let left, let right), .coalesce(let left, let right):
            return expressionUsesNull(left) || expressionUsesNull(right)
        case .dictionaryLiteral(let entries):
            return entries.contains {
                expressionUsesNull($0.key) || expressionUsesNull($0.value)
            }
        case .arrayLiteral(let elements), .setLiteral(let elements):
            return elements.contains(where: expressionUsesNull)
        case .index(let base, let key), .append(let base, let key),
             .setInsert(let base, let key), .setRemove(let base, let key):
            return expressionUsesNull(base) || expressionUsesNull(key)
        case .dictionaryUpdate(let base, let key, let value),
             .arrayUpdate(let base, let key, let value):
            return expressionUsesNull(base) || expressionUsesNull(key)
                || expressionUsesNull(value)
        case .call(let base, _, let arguments):
            return expressionUsesNull(base) || arguments.contains(where: expressionUsesNull)
        case .conditional(let condition, let thenExpr, let elseExpr):
            return expressionUsesNull(condition) || expressionUsesNull(thenExpr)
                || expressionUsesNull(elseExpr)
        case .functionCall(_, let arguments):
            return arguments.contains { expressionUsesNull($0.value) }
        }
    }
    if model.variables.contains(where: { expressionUsesNull($0.initial) }) { return true }
    if model.constants.contains(where: { expressionUsesNull($0.value) }) { return true }
    if model.invariants.contains(where: { expressionUsesNull($0.expression) }) { return true }
    if model.allOperators.contains(where: {
        typeUsesNull($0.returnType)
            || $0.parameters.contains { typeUsesNull($0.type) }
            || expressionUsesNull($0.expression)
    }) {
        return true
    }
    return model.actions.contains { action in
        action.paths.contains { path in
            path.guards.contains(where: expressionUsesNull)
                || path.assignments.contains { expressionUsesNull($0.value) }
        }
    }
}
