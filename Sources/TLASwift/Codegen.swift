/// The `@symmetric` enums: their cases print as model-value
/// constants, because a TLC SYMMETRY set must permute model values
/// ("Symmetry function must have model values as domain and
/// range" -- verified against real TLC, slice 27). Other enums
/// keep printing as strings, as tla-ts prints a literal union.
func symmetricEnumNames(_ model: AnalyzedModel) -> Set<String> {
    Set(model.enums.filter { !$0.tags.isEmpty }.map(\.name))
}

/// The enums with a payload case: every case prints as a
/// record (`[tag |-> "idle"]` for a plain case), because TLC
/// has no total test separating a plain case's string from a
/// payload case's record -- record-set membership, STRING
/// membership, and cross-shape equality are all evaluation
/// errors (verified against real TLC, slice 106). One enum,
/// one shape family.
func payloadEnumNames(_ model: AnalyzedModel) -> Set<String> {
    var names: Set<String> = []
    for enumDecl in model.enums
    where enumDecl.cases.contains(where: { !$0.payloads.isEmpty }) {
        names.insert(enumDecl.name)
        names.insert(enumDecl.qualifiedName)
    }
    return names
}

func generateTLA(model: AnalyzedModel, moduleName: String) -> String {
    let symmetric = symmetricEnumNames(model)
    let payloadEnums = payloadEnumNames(model)
    var lines: [String] = []
    lines.append("---- MODULE \(moduleName) ----")
    lines.append("EXTENDS Integers, Sequences, FiniteSets, TLC")
    // nil is the TLC model value Null, as in tla-ts; a `@symmetric`
    // enum's cases are model values too. The .cfg assigns each
    // constant to itself (CONSTANTS Null = Null, u1 = u1, ...).
    var modelValues: [String] = modelUsesNull(model) ? ["Null"] : []
    for enumDecl in model.enums where symmetric.contains(enumDecl.name) {
        modelValues += enumDecl.caseNames
    }
    if !modelValues.isEmpty {
        lines.append("CONSTANTS \(modelValues.joined(separator: ", "))")
    }
    let variableNames = model.variables.map(\.name)
    if !variableNames.isEmpty {
        lines.append("VARIABLES \(variableNames.joined(separator: ", "))")
    }
    lines.append("vars == <<\(variableNames.joined(separator: ", "))>>")
    // Element-sum helpers, emitted only for the shapes the
    // model reads (`reduce(0, +)` over a sequence, a set,
    // or a dictionary's values). The names are reserved in
    // analysis, so they cannot collide with a declaration.
    let sumShapes = elementSumShapes(model)
    if sumShapes.contains(.sequence) {
        lines.append("RECURSIVE ElementSumSeq(_)")
        lines.append(
            "ElementSumSeq(seq) == IF seq = <<>> THEN 0 "
                + "ELSE Head(seq) + ElementSumSeq(Tail(seq))")
    }
    if sumShapes.contains(.set) {
        lines.append("RECURSIVE ElementSumSet(_)")
        lines.append(
            "ElementSumSet(set) == IF set = {} THEN 0 ELSE "
                + "LET element == CHOOSE element \\in set : TRUE "
                + "IN element + ElementSumSet(set \\ {element})")
    }
    if sumShapes.contains(.values) {
        lines.append("RECURSIVE ElementSumValues(_, _)")
        lines.append(
            "ElementSumValues(fun, keys) == IF keys = {} THEN 0 "
                + "ELSE LET key == CHOOSE key \\in keys : TRUE "
                + "IN fun[key] + ElementSumValues(fun, keys \\ {key})")
    }
    // String case-conversion helpers, emitted only for
    // the directions the model reads (`uppercased()` /
    // `lowercased()`). ASCII letters only, as the checker
    // maps them; every other character passes through.
    // The names are reserved in analysis. The first
    // character and the rest are sliced with SubSeq:
    // TLC's Head/Tail reject string arguments.
    let caseShapes = stringCaseShapes(model)
    if caseShapes.contains(.upper) {
        lines.append("RECURSIVE UppercasedString(_)")
        lines.append(
            "UppercasedString(s) == IF s = \"\" THEN \"\" ELSE "
                + "(CASE "
                + (0..<26).map { offset in
                    let lower = Character(
                        Unicode.Scalar(UInt8(97 + offset)))
                    let upper = Character(
                        Unicode.Scalar(UInt8(65 + offset)))
                    return "SubSeq(s, 1, 1) = \"\(lower)\" -> \"\(upper)\""
                }.joined(separator: " [] ")
                + " [] OTHER -> SubSeq(s, 1, 1)) "
                + "\\o UppercasedString(SubSeq(s, 2, Len(s)))")
    }
    if caseShapes.contains(.lower) {
        lines.append("RECURSIVE LowercasedString(_)")
        lines.append(
            "LowercasedString(s) == IF s = \"\" THEN \"\" ELSE "
                + "(CASE "
                + (0..<26).map { offset in
                    let lower = Character(
                        Unicode.Scalar(UInt8(97 + offset)))
                    let upper = Character(
                        Unicode.Scalar(UInt8(65 + offset)))
                    return "SubSeq(s, 1, 1) = \"\(upper)\" -> \"\(lower)\""
                }.joined(separator: " [] ")
                + " [] OTHER -> SubSeq(s, 1, 1)) "
                + "\\o LowercasedString(SubSeq(s, 2, Len(s)))")
    }
    for constant in model.constants {
        lines.append("\(constant.name) == \(tlaExpression(constant.value, types: model.types, symmetric: symmetric, payloadEnums: payloadEnums))")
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
        lines.append("\(name) == \(tlaExpression(analyzedOperator.expression, types: types, symmetric: symmetric, payloadEnums: payloadEnums))")
    }
    let initialConjuncts = zip(model.variables, model.initialValues).map { variable, _ in
        "\(variable.name) = \(tlaExpression(variable.initial, types: model.types, symmetric: symmetric, payloadEnums: payloadEnums))"
    }
    lines.append(definition(name: "Init", conjuncts: initialConjuncts, empty: "TRUE"))
    for action in model.actions {
        lines.append(actionDefinition(action, model: model))
    }
    if model.actions.isEmpty {
        lines.append("Next == FALSE")
    } else if model.actions.count == 1 {
        lines.append("Next == \(nextDisjunct(model.actions[0], model: model))")
    } else if model.actions.allSatisfy({ $0.parameters.isEmpty }) {
        lines.append("Next == \(model.actions.map(\.name).joined(separator: " \\/ "))")
    } else {
        // A bullet list, so each \E binds only its own action call; in
        // `\E amount \in -3..3 : deposit(amount) \/ reset` the existential
        // would scope over the whole disjunction.
        let body = model.actions.map { "    \\/ \(nextDisjunct($0, model: model))" }.joined(separator: "\n")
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
                .map { "\($0.name) \\in \(parameterDomain($0, model: model))" }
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
        || analyzedOperator.kind == .constraint
        || analyzedOperator.kind == .view)
        && !emittedNames.contains(analyzedOperator.name) {
        lines.append(
            "\(analyzedOperator.name) == "
                + tlaExpression(analyzedOperator.expression, types: modelTypes(model), symmetric: symmetric, payloadEnums: payloadEnums)
        )
        if analyzedOperator.kind == .view {
            // A VIEW is a .cfg entry in TLC, recorded as a comment
            // the TLA+ frontend reads back (as CONSTRAINT is).
            lines.append("\\* VIEW \(analyzedOperator.name)")
        }
        if analyzedOperator.kind == .constraint {
            lines.append(
                "\\* CONSTRAINT \(analyzedOperator.name)"
                    + " (a .cfg entry, once .cfg support lands)"
            )
        }
    }
    // Step predicates: `@always` is the action property
    // `[][P]_vars` (tla-ts's frame shape), `@actionConstraint` is a
    // transition predicate. In P the after state is primed and the
    // before state is not. Both are .cfg entries in TLC (PROPERTY /
    // ACTION_CONSTRAINT), recorded as comments until .cfg support.
    for analyzedOperator in model.allOperators
    where analyzedOperator.kind == .actionProperty
        || analyzedOperator.kind == .actionConstraint {
        let body = tlaExpression(
            primed(analyzedOperator.expression, operator: analyzedOperator, model: model),
            types: primedTypes(model), symmetric: symmetric
        )
        if analyzedOperator.kind == .actionProperty {
            lines.append("\(analyzedOperator.name) == [][\(body)]_vars")
            lines.append(
                "\\* PROPERTY \(analyzedOperator.name)"
                    + " (a .cfg entry, once .cfg support lands)"
            )
        } else {
            lines.append("\(analyzedOperator.name) == \(body)")
            lines.append(
                "\\* ACTION_CONSTRAINT \(analyzedOperator.name)"
                    + " (a .cfg entry, once .cfg support lands)"
            )
        }
    }
    if let viewName = model.viewName, emittedNames.contains(viewName) {
        lines.append("\\* VIEW \(viewName)")
    }
    // `@symmetric` enums: the permutation set over the case model
    // values, named in a SYMMETRY comment the TLA+ frontend reads
    // back; for TLC it is a .cfg SYMMETRY entry.
    for enumDecl in model.enums where !enumDecl.tags.isEmpty {
        let cases = enumDecl.caseNames.joined(separator: ", ")
        lines.append(
            "\(enumDecl.name)Symmetry == Permutations({\(cases)})"
        )
        lines.append("\\* SYMMETRY \(enumDecl.name)Symmetry")
    }
    let propertyCounts = Dictionary(
        grouping: model.temporalProperties, by: \.name
    ).mapValues(\.count)
    // `@refines` mappings: the mapping record, an INSTANCE of the
    // abstract module with each abstract variable substituted by
    // the mapped field (and `.cfg` constants by their values), and
    // the refinement property over it, as tla-ts prints it. The
    // REFINES comment is read back by the TLA+ frontend, as VIEW
    // and SYMMETRY comments are, so the generated module
    // round-trips beside the abstract module. (For TLC, name the
    // property in the .cfg PROPERTIES.)
    for (index, refinement) in model.refinements.enumerated() {
        guard let abstract = refinement.abstract else { continue }
        let fields = abstract.variables.map { variable in
            let field = refinement.fields.first { $0.name == variable }
            let expression = field.map {
                tlaExpression($0.expression, types: modelTypes(model), symmetric: symmetric, payloadEnums: payloadEnums)
            } ?? "Null"
            return "\(variable) |-> \(expression)"
        }
        lines.append(
            "\(refinement.name) == [\(fields.joined(separator: ", "))]")
        let instanceName = "RefinementInstance\(index + 1)"
        let substitutions = abstract.variables.map {
            "\($0) <- \(refinement.name).\($0)"
        } + abstract.constantSubstitutions.map {
            "\($0.name) <- \(tlaExpression($0.value, types: [:], symmetric: symmetric, payloadEnums: payloadEnums))"
        }
        lines.append(
            "\(instanceName) == INSTANCE \(abstract.moduleName) "
                + "WITH \(substitutions.joined(separator: ", "))")
        let propertyBody: String
        if let specName = abstract.specName {
            propertyBody = "\(instanceName)!\(specName)"
        } else {
            let mappedVars = abstract.variables
                .map { "\(refinement.name).\($0)" }
                .joined(separator: ", ")
            propertyBody = "\(instanceName)!\(abstract.initName) "
                + "/\\ [][\(instanceName)!\(abstract.nextName)]"
                + "_<<\(mappedVars)>>"
        }
        lines.append("\(refinement.name)Property == \(propertyBody)")
        let hintSpec = abstract.specName.map { " \($0)" } ?? ""
        lines.append(
            "\\* REFINES \(refinement.name) \(refinement.target)"
                + hintSpec)
    }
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
        case .alwaysImpliesAlways:
            body = "[](\(property.name) => []\(property.targetName ?? ""))"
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
/// A parameter's domain as a TLA+ set: the type's tla-ts bound,
/// or the explicit finite domain the DSL frontend attached,
/// printed as the set it ranges over.
private func parameterDomain(
    _ parameter: AnalyzedParameter, model: AnalyzedModel
) -> String {
    guard let domain = parameter.domainOverride else {
        return parameter.type.tlaDomain(
            binder: parameter.name, symmetric: symmetricEnumNames(model))
    }
    let values = domain.map {
        tlaExpression(
            Expr(.literal($0), line: 1), types: model.types,
            symmetric: symmetricEnumNames(model),
            payloadEnums: payloadEnumNames(model))
    }
    return "{" + values.joined(separator: ", ") + "}"
}

private func nextDisjunct(_ action: AnalyzedAction, model: AnalyzedModel) -> String {
    guard !action.parameters.isEmpty else { return action.name }
    let binders = action.parameters
        .map { "\($0.name) \\in \(parameterDomain($0, model: model))" }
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
    var conjuncts = path.guards.map {
        tlaExpression(
            $0, types: types, symmetric: symmetricEnumNames(model),
            payloadEnums: payloadEnumNames(model))
    }
    let variableOrder = Dictionary(
        uniqueKeysWithValues: model.variables.enumerated().map { ($0.element.name, $0.offset) }
    )
    let assignments = path.assignments.sorted {
        (variableOrder[$0.name] ?? 0) < (variableOrder[$1.name] ?? 0)
    }
    for assignment in assignments {
        conjuncts.append(
            "\(assignment.name)' = "
                + tlaExpression(
                    assignment.value, types: types,
                    symmetric: symmetricEnumNames(model),
                    payloadEnums: payloadEnumNames(model)))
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

func tlaExpression(
    _ expression: Expr, types: [String: ValueType],
    symmetric: Set<String> = [], payloadEnums: Set<String> = []
) -> String {
    print(
        expression, types: types, parentPrecedence: 0,
        isRightChild: false, symmetric: symmetric,
        payloadEnums: payloadEnums)
}

/// A payload-case match over a printed subject: membership
/// in the case's record set. Every case of a payload enum
/// prints as a record, so a plain case is simply not a
/// member; a string here would be a TLC evaluation error,
/// not a false answer.
private func payloadCaseMatch(
    subjectText: String,
    enumCase: EnumCaseType,
    types: [String: ValueType],
    symmetric: Set<String>
) -> String {
    "\(subjectText) \\in "
        + enumCase.recordSet(
            binder: freshDomainBinder(types), symmetric: symmetric,
            full: true)
}

private func print(
    _ expression: Expr,
    types: [String: ValueType],
    parentPrecedence: Int,
    isRightChild: Bool,
    symmetric: Set<String>,
    payloadEnums: Set<String>,
    parentOperatorSymbol: String? = nil
) -> String {
    switch expression.kind {
    case .literal(let value):
        switch value {
        case .int(let int): return String(int)
        case .bool(let bool): return bool ? "TRUE" : "FALSE"
        case .string(let string): return "\"\(escapeTLAString(string))\""
        case .enumeration(let typeName, let caseName, let payloads):
            // Plain cases are strings in TLA+, as tla-ts prints
            // a literal union -- except a `@symmetric` enum's,
            // which are model values so TLC accepts the
            // SYMMETRY set over them, and a payload enum's,
            // which are records like its payload cases (see
            // payloadEnumNames). A payload case is a record
            // carrying its tag and payload fields.
            if payloads.isEmpty {
                if symmetric.contains(typeName) { return caseName }
                if payloadEnums.contains(typeName) {
                    return "[tag |-> \"\(escapeTLAString(caseName))\"]"
                }
                return "\"\(escapeTLAString(caseName))\""
            }
            var fields = ["tag |-> \"\(escapeTLAString(caseName))\""]
            for (index, payload) in payloads.enumerated() {
                let field = payload.label ?? "arg\(index + 1)"
                fields.append(
                    "\(field) |-> "
                        + tlaLiteralValue(payload.value, symmetric: symmetric, payloadEnums: payloadEnums))
            }
            return "[" + fields.joined(separator: ", ") + "]"
        case .dictionary(let entries):
            return tlaDictionaryLiteral(
                entries.map {
                    (key: $0.key,
                     valueText: tlaLiteralValue($0.value, symmetric: symmetric, payloadEnums: payloadEnums))
                },
                symmetric: symmetric, payloadEnums: payloadEnums)
        case .optional(let wrapped):
            return wrapped.map { tlaLiteralValue($0, symmetric: symmetric, payloadEnums: payloadEnums) } ?? "Null"
        case .array(let elements):
            return "<<\(elements.map { tlaLiteralValue($0, symmetric: symmetric, payloadEnums: payloadEnums) }.joined(separator: ", "))>>"
        case .set(let elements):
            return "{\(elements.map { tlaLiteralValue($0, symmetric: symmetric, payloadEnums: payloadEnums) }.joined(separator: ", "))}"
        case .modelValue(let name):
            return name
        case .infiniteSet(let set):
            return set.description
        }
    case .memberAccess(let typeName, let caseName):
        // Resolved to a literal during analysis; this is only a fallback.
        if let typeName, payloadEnums.contains(typeName) {
            return "[tag |-> \"\(escapeTLAString(caseName))\"]"
        }
        return "\"\(escapeTLAString(caseName))\""
    case .enumCase(let typeName, let caseName, let arguments):
        if arguments.isEmpty {
            if let typeName, payloadEnums.contains(typeName) {
                return "[tag |-> \"\(escapeTLAString(caseName))\"]"
            }
            return "\"\(escapeTLAString(caseName))\""
        }
        var fields = ["tag |-> \"\(escapeTLAString(caseName))\""]
        for (index, argument) in arguments.enumerated() {
            let field = argument.label ?? "arg\(index + 1)"
            fields.append(
                "\(field) |-> "
                    + print(
                        argument.value, types: types,
                        parentPrecedence: 0, isRightChild: false,
                        symmetric: symmetric, payloadEnums: payloadEnums))
        }
        return "[" + fields.joined(separator: ", ") + "]"
    case .enumCaseMatch(let subject, _, let caseName):
        // The payload-case match (see payloadCaseMatch).
        let subjectText = print(
            subject, types: types, parentPrecedence: 8,
            isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let text: String
        if let subjectType = inferredType(of: subject, types: types),
           case .enumeration(_, let cases) = subjectType,
           let enumCase = cases.first(where: { $0.name == caseName }) {
            text = payloadCaseMatch(
                subjectText: subjectText, enumCase: enumCase,
                types: types, symmetric: symmetric)
            return parentPrecedence
                > BinaryOperator.membership.precedence
                ? "(\(text))" : text
        }
        text = "\(subjectText).tag = \"\(escapeTLAString(caseName))\""
        return parentPrecedence
            > BinaryOperator.membership.precedence
            ? "(\(text))" : text
    case .enumPayload(let base, let caseName, let index):
        // Guarded by the case match so reading a payload off
        // a plain case's string (the untaken switch branch,
        // which TLC still evaluates in an IF) yields the
        // payload type's default instead of an error.
        let baseText = print(
            base, types: types, parentPrecedence: 8,
            isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        guard let baseType = inferredType(of: base, types: types),
              case .enumeration(_, let cases) = baseType,
              let enumCase = cases.first(where: { $0.name == caseName }),
              enumCase.payloads.indices.contains(index)
        else {
            return "\(baseText).arg\(index + 1)"
        }
        let payload = enumCase.payloads[index]
        let field = payload.fieldName(index: index)
        let text = "IF "
            + payloadCaseMatch(
                subjectText: baseText, enumCase: enumCase,
                types: types, symmetric: symmetric)
            + " THEN \(baseText).\(field) ELSE "
            + tlaDefaultValue(payload.type, symmetric: symmetric, payloadEnums: payloadEnums)
        return parentPrecedence > 0 ? "(\(text))" : text
    case .nilLiteral:
        return "Null"
    case .dictionaryLiteral(let entries):
        return tlaDictionaryLiteral(
            entries.map { entry in
                (
                    key: literalKeyValue(entry.key),
                    valueText: print(
                        entry.value, types: types, parentPrecedence: 0,
                        isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
                )
            },
            symmetric: symmetric, payloadEnums: payloadEnums)
    case .arrayLiteral(let elements):
        let body = elements
            .map { print($0, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums) }
            .joined(separator: ", ")
        return "<<\(body)>>"
    case .setLiteral(let elements):
        let body = elements
            .map { print($0, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums) }
            .joined(separator: ", ")
        return "{\(body)}"
    case .tupleLiteral(let elements):
        // A tuple is a record whose fields are arg1, arg2, ...;
        // labels are access spelling only and never print.
        let body = elements.enumerated().map { index, element in
            "arg\(index + 1) |-> "
                + print(element.value, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        }.joined(separator: ", ")
        return "[\(body)]"
    case .member(let base, let name):
        let baseText = print(base, types: types, parentPrecedence: 8, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        // A literal's shape decides even when its element
        // type does not infer (`allCases` resolves to an
        // array literal of enum cases).
        let literalType: ValueType?
        switch base.kind {
        case .arrayLiteral: literalType = .array(element: .int)
        case .setLiteral: literalType = .set(element: .int)
        default: literalType = nil
        }
        let baseType = inferredType(of: base, types: types)
            ?? literalType
        switch (name, baseType) {
        case ("count", .array), ("count", .string):
            return "Len(\(baseText))"
        case ("count", .set):
            return "Cardinality(\(baseText))"
        case ("isEmpty", .string):
            let text = "\(baseText) = \"\""
            return parentPrecedence > BinaryOperator.equal.precedence ? "(\(text))" : text
        case ("isEmpty", .array):
            let text = "\(baseText) = <<>>"
            return parentPrecedence > BinaryOperator.equal.precedence ? "(\(text))" : text
        case ("isEmpty", .set):
            let text = "\(baseText) = {}"
            return parentPrecedence > BinaryOperator.equal.precedence ? "(\(text))" : text
        case ("first", .array):
            let text = "IF Len(\(baseText)) = 0 THEN Null ELSE Head(\(baseText))"
            return parentPrecedence > 0 ? "(\(text))" : text
        case ("rawValue", .enumeration(let typeName, let cases)):
            // Analysis rewrites a raw read into a case
            // comparison chain; this is the fallback for a
            // term built directly (the DSL's rawValue).
            let rawCases = cases.filter { $0.rawValue != nil }
            guard !rawCases.isEmpty else { return baseText }
            var text = tlaLiteralValue(
                rawCases[rawCases.count - 1].rawValue!,
                symmetric: symmetric, payloadEnums: payloadEnums)
            for enumCase in rawCases.dropLast().reversed() {
                let caseText = symmetric.contains(typeName)
                    ? enumCase.name
                    : "\"\(escapeTLAString(enumCase.name))\""
                text = "IF \(baseText) = \(caseText) THEN "
                    + tlaLiteralValue(
                        enumCase.rawValue!, symmetric: symmetric, payloadEnums: payloadEnums)
                    + " ELSE \(text)"
            }
            return parentPrecedence > 0 ? "(\(text))" : text
        case (_, .record(let fields)):
            // A record view's field (`view.count`), or a
            // tuple element by label or position, which
            // prints under its canonical arg field.
            if let field = fields.first(where: {
                $0.name == name || $0.label == name
            }) {
                return "\(baseText).\(field.name)"
            }
            if let position = Int(name), fields.indices.contains(position) {
                return "\(baseText).\(fields[position].name)"
            }
            return "\(baseText).\(name)"
        default:
            // A canonical tuple field (`combine(...).arg1`)
            // prints even when the base's type does not
            // infer here (a helper call's result).
            if name.hasPrefix("arg"),
               Int(name.dropFirst(3)) != nil {
                return "\(baseText).\(name)"
            }
            return baseText
        }
    case .allSatisfy(let base, let predicate):
        // An all-elements bound is a bounded universal:
        // over a sequence's indices, a set's elements, or
        // a dictionary's keys through `.values`. The
        // binder is fresh against every name the base and
        // predicate read, so it cannot capture the bound
        // expression beside the element.
        let taken = freeIdentifiers(base)
            .union(freeIdentifiers(predicate))
            .union(types.keys)
        func freshBinder(_ stem: String) -> String {
            var candidate = stem
            var suffix = 1
            while taken.contains(candidate) {
                suffix += 1
                candidate = "\(stem)\(suffix)"
            }
            return candidate
        }
        let domain: String
        let element: Expr
        if case .member(let inner, "values") = base.kind {
            let binder = freshBinder("key")
            let innerText = print(
                inner, types: types, parentPrecedence: 8,
                isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            domain = "\(binder) \\in DOMAIN \(innerText)"
            element = Expr(
                .tlaIndex(
                    base: inner,
                    key: Expr(
                        .identifier(binder),
                        line: expression.line, column: expression.column)),
                line: expression.line, column: expression.column)
        } else if case .set = inferredType(
            of: base, types: types) {
            let binder = freshBinder("element")
            let baseText = print(
                base, types: types, parentPrecedence: 8,
                isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            domain = "\(binder) \\in \(baseText)"
            element = Expr(
                .identifier(binder), line: expression.line, column: expression.column)
        } else {
            let binder = freshBinder("index")
            let baseText = print(
                base, types: types, parentPrecedence: 8,
                isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            domain = "\(binder) \\in DOMAIN \(baseText)"
            element = Expr(
                .tlaIndex(
                    base: base,
                    key: Expr(
                        .identifier(binder),
                        line: expression.line, column: expression.column)),
                line: expression.line, column: expression.column)
        }
        let body = substituting(
            predicate, assignments: [("$0", element)])
        let text = "\\A \(domain) : "
            + print(
                body, types: types, parentPrecedence: 0,
                isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        return parentPrecedence > 0 ? "(\(text))" : text
    case .call(let base, let method, let arguments):
        // Only contains and reduce reach code generation;
        // mutating calls were lowered to assignments during
        // analysis.
        if method == "reduce" {
            // The element sum, through the recursive helper
            // operators `generateTLA` emits when a model
            // reads one.
            if case .member(let inner, "values") = base.kind {
                let innerText = print(
                    inner, types: types, parentPrecedence: 8,
                    isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
                return "ElementSumValues(\(innerText), "
                    + "DOMAIN \(innerText))"
            }
            let baseText = print(
                base, types: types, parentPrecedence: 8,
                isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            if case .set = inferredType(of: base, types: types) {
                return "ElementSumSet(\(baseText))"
            }
            return "ElementSumSeq(\(baseText))"
        }
        let baseText = print(base, types: types, parentPrecedence: 8, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let argumentText = arguments.first.map {
            print($0, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        } ?? ""
        if method == "stringify" {
            // Interpolation's conversion: Int through
            // TLC's ToString, Bool through Swift's
            // spelling, a string or plain enum case as
            // itself (a case already prints as its name).
            switch inferredType(of: base, types: types) {
            case .int:
                return "ToString(\(baseText))"
            case .bool:
                let text = "IF \(baseText) THEN \"true\" "
                    + "ELSE \"false\""
                return parentPrecedence > 0 ? "(\(text))" : text
            default:
                return baseText
            }
        }
        if inferredType(of: base, types: types) == .string {
            // String operations over the character
            // sequence. A negative slice length traps in
            // the checker; the SubSeq forms here clamp as
            // Swift does past the ends.
            switch method {
            case "hasPrefix":
                let text = "Len(\(argumentText)) <= Len(\(baseText)) "
                    + "/\\ SubSeq(\(baseText), 1, "
                    + "Len(\(argumentText))) = \(argumentText)"
                return parentPrecedence > 0 ? "(\(text))" : text
            case "hasSuffix":
                let text = "Len(\(argumentText)) <= Len(\(baseText)) "
                    + "/\\ SubSeq(\(baseText), "
                    + "Len(\(baseText)) - Len(\(argumentText)) + 1, "
                    + "Len(\(baseText))) = \(argumentText)"
                return parentPrecedence > 0 ? "(\(text))" : text
            case "contains":
                let taken = freeIdentifiers(base)
                    .union(freeIdentifiers(arguments[0]))
                    .union(types.keys)
                var binder = "index"
                var suffix = 1
                while taken.contains(binder) {
                    suffix += 1
                    binder = "index\(suffix)"
                }
                let text = "\\E \(binder) \\in 1..(Len(\(baseText)) "
                    + "- Len(\(argumentText)) + 1) : "
                    + "SubSeq(\(baseText), \(binder), \(binder) "
                    + "+ Len(\(argumentText)) - 1) = \(argumentText)"
                return parentPrecedence > 0 ? "(\(text))" : text
            case "prefix":
                return "SubSeq(\(baseText), 1, "
                    + "IF \(argumentText) > Len(\(baseText)) "
                    + "THEN Len(\(baseText)) ELSE \(argumentText))"
            case "suffix":
                let text = "IF \(argumentText) >= Len(\(baseText)) "
                    + "THEN \(baseText) ELSE SubSeq(\(baseText), "
                    + "Len(\(baseText)) - \(argumentText) + 1, "
                    + "Len(\(baseText)))"
                return parentPrecedence > 0 ? "(\(text))" : text
            case "dropFirst":
                let length = arguments.isEmpty
                    ? "1" : argumentText
                return "SubSeq(\(baseText), \(length) + 1, "
                    + "Len(\(baseText)))"
            case "dropLast":
                let length = arguments.isEmpty
                    ? "1" : argumentText
                return "SubSeq(\(baseText), 1, "
                    + "Len(\(baseText)) - \(length))"
            case "uppercased":
                return "UppercasedString(\(baseText))"
            case "lowercased":
                return "LowercasedString(\(baseText))"
            default:
                break
            }
        }
        if case .array = inferredType(of: base, types: types) {
            let text = "\\E index \\in DOMAIN \(baseText) : \(baseText)[index] = \(argumentText)"
            return parentPrecedence > 0 ? "(\(text))" : text
        }
        let text = "\(argumentText) \\in \(baseText)"
        return parentPrecedence > BinaryOperator.equal.precedence ? "(\(text))" : text
    case .append(let base, let element):
        let baseText = print(base, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let elementText = print(element, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        return "Append(\(baseText), \(elementText))"
    case .tail(let base):
        let baseText = print(base, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        return "Tail(\(baseText))"
    case .arrayUpdate(let base, let index, let value):
        let baseText = print(base, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let valueText = print(value, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        return "[\(baseText) EXCEPT ![\(tlaArrayIndex(index, types: types, symmetric: symmetric, payloadEnums: payloadEnums))] = \(valueText)]"
    case .setInsert(let base, let element):
        let baseText = print(base, types: types, parentPrecedence: 5, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let elementText = print(element, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let text = "\(baseText) \\cup {\(elementText)}"
        return parentPrecedence > 5 ? "(\(text))" : text
    case .setRemove(let base, let element):
        let baseText = print(base, types: types, parentPrecedence: 5, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let elementText = print(element, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let text = "\(baseText) \\ {\(elementText)}"
        return parentPrecedence > 5 ? "(\(text))" : text
    case .index(let base, let key):
        let baseText = print(base, types: types, parentPrecedence: 8, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        if case .record = inferredType(of: base, types: types),
           case .literal(.string(let field)) = key.kind {
            // `view["count"]` is the same field read as
            // `view.count`, and prints as one.
            return "\(baseText).\(field)"
        }
        if case .array = inferredType(of: base, types: types) {
            return "\(baseText)[\(tlaArrayIndex(key, types: types, symmetric: symmetric, payloadEnums: payloadEnums))]"
        }
        let keyText = print(key, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        return "\(baseText)[\(keyText)]"
    case .dictionaryUpdate(let base, let key, let value):
        let baseText = print(base, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let keyText = print(key, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let valueText = print(value, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        return "[\(baseText) EXCEPT ![\(keyText)] = \(valueText)]"
    case .coalesce(let left, let right):
        let leftText = print(left, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let rightText = print(right, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let text = "IF \(leftText) = Null THEN \(rightText) ELSE \(leftText)"
        return parentPrecedence > 0 ? "(\(text))" : text
    case .unwrap(let inner):
        // An unwrapped `queue.first` is just Head(queue): the binding
        // path already guards non-emptiness.
        if case .member(let base, "first") = inner.kind {
            let baseText = print(base, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            return "Head(\(baseText))"
        }
        return print(inner, types: types, parentPrecedence: parentPrecedence, isRightChild: isRightChild, symmetric: symmetric, payloadEnums: payloadEnums, parentOperatorSymbol: parentOperatorSymbol)
    case .conditional(let condition, let thenExpr, let elseExpr):
        let conditionText = print(condition, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let thenText = print(thenExpr, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let elseText = print(elseExpr, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        let text = "IF \(conditionText) THEN \(thenText) ELSE \(elseText)"
        return parentPrecedence > 0 ? "(\(text))" : text
    case .functionCall(let name, let arguments):
        guard !arguments.isEmpty else { return name }
        let argumentText = arguments
            .map { print($0.value, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums) }
            .joined(separator: ", ")
        return "\(name)(\(argumentText))"
    case .identifier(let name):
        return name
    case .quantified(let isUniversal, let binders, let body):
        let binderText = binders.map {
            "\($0.name) \\in \(print($0.domain, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums))"
        }.joined(separator: ", ")
        let symbol = isUniversal ? "\\A" : "\\E"
        let text = "\(symbol) \(binderText) : "
            + print(body, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        return parentPrecedence > 0 ? "(\(text))" : text
    case .setBuilder(let element, let binders, let predicate):
        let binderText = binders.map {
            "\($0.name) \\in \(print($0.domain, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums))"
        }.joined(separator: ", ")
        if let predicate {
            return "{\(binderText) : "
                + print(predicate, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums) + "}"
        }
        return "{"
            + print(element, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + " : \(binderText)}"
    case .functionConstructor(let binders, let body):
        let binderText = binders.map {
            "\($0.name) \\in \(print($0.domain, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums))"
        }.joined(separator: ", ")
        return "[\(binderText) |-> "
            + print(body, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums) + "]"
    case .functionSet(let domain, let codomain):
        return "["
            + print(domain, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + " -> "
            + print(codomain, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums) + "]"
    case .recordSet(let fields):
        let body = fields.map {
            "\($0.name) : \(print($0.domain, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums))"
        }.joined(separator: ", ")
        return "[\(body)]"
    case .except(let base, let updates):
        let updateText = updates.map { update in
            let path = update.path.map { component in
                switch component {
                case .key(let key):
                    return "![\(print(key, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums))]"
                case .field(let name):
                    return "!.\(name)"
                }
            }.joined()
            return "\(path) = "
                + print(update.value, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        }.joined(separator: ", ")
        return "["
            + print(base, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + " EXCEPT \(updateText)]"
    case .tlaIndex(let base, let key):
        return print(base, types: types, parentPrecedence: 8, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + "[\(print(key, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums))]"
    case .choose(let binder, let body):
        return "(CHOOSE \(binder.name) \\in "
            + print(binder.domain, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + " : " + print(body, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums) + ")"
    case .letIn(let bindings, let body):
        let bindingText = bindings.map { binding in
            let parameters = binding.parameters.isEmpty
                ? ""
                : "(\(binding.parameters.joined(separator: ", ")))"
            return "\(binding.name)\(parameters) == "
                + print(binding.value, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        }.joined(separator: " ")
        let text = "LET \(bindingText) IN "
            + print(body, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
        return parentPrecedence > 0 ? "(\(text))" : text
    case .prime(let inner):
        // A binary or primed operand needs parentheses:
        // `s \cup t'` primes only `t`, and `[]x'` /
        // `UNCHANGED x'` are SANY precedence conflicts.
        switch inner.kind {
        case .binary, .leadsTo:
            return "("
                + print(inner, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
                + ")'"
        default:
            return print(inner, types: types, parentPrecedence: 8, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums) + "'"
        }
    case .unchanged(let inner), .always(let inner),
         .eventually(let inner):
        // Wide prefix operators (4-15): a primed or
        // binary operand is parenthesised, since
        // `UNCHANGED x'` and `[]x = 1` are SANY
        // precedence conflicts. A nested prefix operand
        // (`[]~x`, `[]DOMAIN f`) stays bare.
        let prefix: String
        switch expression.kind {
        case .unchanged: prefix = "UNCHANGED "
        case .always: prefix = "[]"
        default: prefix = "<>"
        }
        switch inner.kind {
        case .prime, .binary, .leadsTo:
            return prefix + "("
                + print(inner, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
                + ")"
        default:
            return prefix
                + print(inner, types: types, parentPrecedence: 7, isRightChild: true, symmetric: symmetric, payloadEnums: payloadEnums)
        }
    case .leadsTo(let left, let right):
        func child(_ child: Expr, isRight: Bool) -> String {
            let text = print(child, types: types, parentPrecedence: 1, isRightChild: isRight, symmetric: symmetric, payloadEnums: payloadEnums, parentOperatorSymbol: "~>")
            // A chained `~>` is a SANY precedence conflict.
            if case .leadsTo = child.kind { return "(\(text))" }
            return text
        }
        let text = child(left, isRight: false)
            + " ~> " + child(right, isRight: true)
        return parentPrecedence > 1 ? "(\(text))" : text
    case .actionBox(let body, let subscriptExpression, let isAlways):
        let prefix = isAlways ? "[][" : "["
        return "\(prefix)"
            + print(body, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + "]_"
            + print(subscriptExpression, types: types, parentPrecedence: 8, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
    case .actionDiamond(let body, let subscriptExpression):
        return "<<"
            + print(body, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + ">>_"
            + print(subscriptExpression, types: types, parentPrecedence: 8, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
    case .fairness(let isStrong, let subscriptExpression, let action):
        let name = isStrong ? "SF" : "WF"
        return "\(name)_"
            + print(subscriptExpression, types: types, parentPrecedence: 8, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + "(" + print(action, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums) + ")"
    case .trap:
        return "FALSE"
    case .lambda(let parameters, let body):
        return "LAMBDA " + parameters.joined(separator: ", ") + " : "
            + print(body, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
    case .label(let name, let body):
        return "\(name):: "
            + print(body, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
    case .subexpression(let base, let selector):
        return print(base, types: types, parentPrecedence: 8, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + "!" + selector
    case .subexpressionApply(let base, let arguments):
        return print(base, types: types, parentPrecedence: 8, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + "!(" + arguments.map {
                print($0, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            }.joined(separator: ", ") + ")"
    case .actionCompose(let left, let right):
        return "("
            + print(left, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + " \\cdot "
            + print(right, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + ")"
    case .enabled(let inner):
        return "ENABLED ("
            + print(inner, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
            + ")" 
    case .unary(.domain, let inner), .unary(.subset, let inner),
         .unary(.unionSet, let inner):
        // DOMAIN (9-9) and SUBSET/UNION (8-8): a binary
        // operand at or below the prefix level is
        // parenthesised (`DOMAIN (s \cup t)`, since
        // `DOMAIN s \cup t` groups the DOMAIN first and
        // `SUBSET s \cup t` is a precedence conflict);
        // tighter operands group inside as SANY reads
        // them (`SUBSET 1..2`, `DOMAIN f + 1`).
        let keyword: String
        let operandFloor: Int
        switch expression.kind {
        case .unary(.domain, _):
            keyword = "DOMAIN "
            operandFloor = 11
        case .unary(.subset, _):
            keyword = "SUBSET "
            operandFloor = 9
        default:
            keyword = "UNION "
            operandFloor = 9
        }
        if case .binary(let binaryOperator, _, _) = inner.kind,
           binaryOperator.precedence < operandFloor {
            return keyword + "("
                + print(inner, types: types, parentPrecedence: 0, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)
                + ")"
        }
        return keyword
            + print(inner, types: types, parentPrecedence: 7, isRightChild: true, symmetric: symmetric, payloadEnums: payloadEnums)
    case .unary(.not, let inner):
        let innerText = print(inner, types: types, parentPrecedence: 7, isRightChild: true, symmetric: symmetric, payloadEnums: payloadEnums)
        return "~\(innerText)"
    case .unary(.negate, let inner):
        if case .literal(.int(let value)) = inner.kind {
            return "-\(value)"
        }
        let innerText = print(inner, types: types, parentPrecedence: 7, isRightChild: true, symmetric: symmetric, payloadEnums: payloadEnums)
        return "-\(innerText)"
    case .binary(let binaryOperator, let left, let right)
    where binaryOperator == .divide || binaryOperator == .remainder:
        // Swift truncates toward zero; TLA+ `\div` and `%` floor,
        // and TLC rejects a negative divisor for both (tla2tools
        // fb60cad5 / 52a6ba2d, 2026-12-27). Divide the absolute
        // values and restore the sign Swift would give: the
        // quotient takes the sign of the operands' agreement,
        // the remainder the dividend's. A zero divisor stays
        // zero, so TLC errors where Swift traps.
        func operand(_ operand: Expr) -> String {
            let text = print(
                operand, types: types,
                parentPrecedence: BinaryOperator.multiply.precedence,
                isRightChild: false, symmetric: symmetric,
                payloadEnums: payloadEnums
            )
            // A negated operand would rebind under `%` / `\div`.
            if case .unary(.negate, _) = operand.kind {
                return "(\(text))"
            }
            return text
        }
        let dividend = operand(left)
        let divisor = operand(right)
        let absDividend =
            "(IF \(dividend) >= 0 THEN \(dividend)"
            + " ELSE -(\(dividend)))"
        let absDivisor =
            "(IF \(divisor) > 0 THEN \(divisor)"
            + " ELSE -(\(divisor)))"
        let text: String
        if binaryOperator == .divide {
            text = "(IF (\(dividend) >= 0) = (\(divisor) > 0)"
                + " THEN 1 ELSE -1)"
                + " * (\(absDividend) \\div \(absDivisor))"
        } else {
            text = "(IF \(dividend) >= 0 THEN 1 ELSE -1)"
                + " * (\(absDividend) % \(absDivisor))"
        }
        return parentPrecedence > 0 ? "(\(text))" : text
    case .binary(let binaryOperator, let left, let right):
        // String concatenation is sequence concatenation in TLA+.
        let isStringConcat = binaryOperator == .add
            && (isStringExpression(left, types: types)
                || isStringExpression(right, types: types))
        let symbol = isStringConcat ? "\\o" : binaryOperator.tlaSymbol
        let precedence = binaryOperator.precedence
        let leftText = print(left, types: types, parentPrecedence: precedence, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums, parentOperatorSymbol: symbol)
        var rightText = print(right, types: types, parentPrecedence: precedence, isRightChild: true, symmetric: symmetric, payloadEnums: payloadEnums, parentOperatorSymbol: symbol)
        // A negated right operand after an operator binding
        // tighter than prefix minus is a SANY precedence
        // conflict (`count * -1`); parenthesise it.
        if case .unary(.negate, _) = right.kind,
           TLAParser.infixRange(symbol).low > 12 {
            rightText = "(\(rightText))"
        }
        let text = "\(leftText) \(symbol) \(rightText)"
        // TLA+ does not give /\ and \/ the Swift && / || precedence split,
        // so a mixed conjunction/disjunction is always parenthesised.
        let mixedLogic = (binaryOperator == .and && parentPrecedence == BinaryOperator.or.precedence)
            || (binaryOperator == .or && parentPrecedence == BinaryOperator.and.precedence)
        // Adjacent operators whose SANY precedence ranges
        // overlap conflict unless they are the same
        // associative operator (`a \cup b \cap c`,
        // `a * b \div c`, chained relations): the child
        // is parenthesised against its parent operator.
        var rangeConflict = false
        if let parentOperatorSymbol {
            let range = TLAParser.infixRange(symbol)
            let parentRange = TLAParser.infixRange(
                parentOperatorSymbol)
            rangeConflict = range.low <= parentRange.high
                && parentRange.low <= range.high
                && !(symbol == parentOperatorSymbol
                    && range.associative)
        }
        let needsParentheses = mixedLogic
            || rangeConflict
            || precedence < parentPrecedence
            || (isRightChild && precedence == parentPrecedence && !isAssociative(binaryOperator))
        return needsParentheses ? "(\(text))" : text
    }
}

private func isAssociative(_ binaryOperator: BinaryOperator) -> Bool {
    switch binaryOperator {
    case .add, .multiply, .and, .or, .union, .intersect, .concat,
        .functionMerge: return true
    case .subtract, .divide, .remainder, .less, .lessOrEqual, .greater,
        .greaterOrEqual, .equal, .notEqual, .implies, .iff, .membership,
        .notMembership, .subsetEq, .setMinus, .range, .product,
        .tlaDivide, .tlaRemainder, .singletonFunction, .power, .bagCup,
        .bagDiff, .subBag: return false
    }
}

/// Whether an operand of `+` is a string, walking only
/// the spine that can carry the type (a literal, a name,
/// a nested `+`, a conditional branch). Full inference
/// here re-walked the whole subtree at every `+`, which
/// is cubic on a `while` loop's unrolled assignment
/// expressions. Shapes off the spine fall back to full
/// inference; their bases are not unrolled trees.
private func isStringExpression(
    _ expression: Expr, types: [String: ValueType]
) -> Bool {
    switch expression.kind {
    case .literal(.string):
        return true
    case .identifier(let name):
        return types[name] == .string
    case .binary(.add, let left, let right):
        return isStringExpression(left, types: types)
            || isStringExpression(right, types: types)
    case .conditional(_, let then, let otherwise):
        return isStringExpression(then, types: types)
            || isStringExpression(otherwise, types: types)
    case .coalesce(let left, let right):
        return isStringExpression(left, types: types)
            || isStringExpression(right, types: types)
    case .unwrap(let inner):
        return isStringExpression(inner, types: types)
    case .functionCall(let name, _):
        return types[name] == .string
    default:
        return inferredType(of: expression, types: types) == .string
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


/// A binder stem for a domain's array-length variable that
/// no declared name uses, so a switch guard's record set
/// cannot capture a state variable.
private func freshDomainBinder(_ types: [String: ValueType]) -> String {
    var candidate = "payload"
    var suffix = 1
    while types["length_\(candidate)"] != nil {
        suffix += 1
        candidate = "payload\(suffix)"
    }
    return candidate
}

/// A value of the type, for the untaken branch of a payload
/// read: any value works, since the guard already decided.
private func tlaDefaultValue(
    _ type: ValueType, symmetric: Set<String>,
    payloadEnums: Set<String>
) -> String {
    switch type {
    case .int: return "0"
    case .bool: return "FALSE"
    case .string: return "\"\""
    case .enumeration(let name, let cases):
        guard let first = cases.first else { return "\"\"" }
        if first.payloads.isEmpty {
            if symmetric.contains(name) { return first.name }
            if payloadEnums.contains(name) {
                return "[tag |-> \"\(escapeTLAString(first.name))\"]"
            }
            return "\"\(escapeTLAString(first.name))\""
        }
        var fields = ["tag |-> \"\(escapeTLAString(first.name))\""]
        for (index, payload) in first.payloads.enumerated() {
            fields.append(
                "\(payload.fieldName(index: index)) |-> "
                    + tlaDefaultValue(payload.type, symmetric: symmetric, payloadEnums: payloadEnums))
        }
        return "[" + fields.joined(separator: ", ") + "]"
    case .optional: return "Null"
    case .array: return "<<>>"
    case .set: return "{}"
    case .dictionary: return "[key \\in {} |-> key]"
    case .record(let fields):
        let body = fields.map {
            "\($0.name) |-> "
                + ($0.type.map {
                    tlaDefaultValue($0, symmetric: symmetric, payloadEnums: payloadEnums)
                } ?? "0")
        }.joined(separator: ", ")
        return "[\(body)]"
    }
}

private func tlaLiteralValue(
    _ value: Value, symmetric: Set<String>,
    payloadEnums: Set<String>
) -> String {
    tlaExpression(
        Expr(.literal(value), line: 0), types: [:],
        symmetric: symmetric, payloadEnums: payloadEnums)
}

private func literalKeyValue(_ expression: Expr) -> Value? {
    if case .literal(let value) = expression.kind { return value }
    return nil
}

/// A dictionary literal as a TLA+ function. Identifier-like keys print as
/// a record, as tla-ts prints a TypeScript object
/// (`[alice |-> 2, bob |-> 2]`); other String keys use a CASE function
/// over the key set, since they cannot be record fields.
private func tlaDictionaryLiteral(
    _ entries: [(key: Value?, valueText: String)],
    symmetric: Set<String>, payloadEnums: Set<String>
) -> String {
    if entries.isEmpty {
        return "[key \\in {} |-> key]"
    }
    let fieldNames: [String?] = entries.map { entry in
        switch entry.key {
        case .enumeration(let typeName, let caseName, let payloads)
        where !symmetric.contains(typeName)
            && !payloadEnums.contains(typeName) && payloads.isEmpty:
            // A symmetric enum's cases are model values and a
            // payload enum's are records, and a record field
            // is a string, so those dictionaries take the CASE
            // function form below.
            return caseName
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
        entry.key.map { tlaLiteralValue($0, symmetric: symmetric, payloadEnums: payloadEnums) } ?? "\"\""
    }
    let cases = zip(keyTexts, entries)
        .map { "key = \($0) -> \($1.valueText)" }
        .joined(separator: " [] ")
    return "[key \\in {\(keyTexts.joined(separator: ", "))} |-> CASE \(cases)]"
}

/// A Swift 0-based array index as a TLA+ 1-based sequence index.
private func tlaArrayIndex(
    _ index: Expr, types: [String: ValueType],
    symmetric: Set<String>, payloadEnums: Set<String>
) -> String {
    if case .literal(.int(let value)) = index.kind {
        return String(value + 1)
    }
    return "\(print(index, types: types, parentPrecedence: 5, isRightChild: false, symmetric: symmetric, payloadEnums: payloadEnums)) + 1"
}

private func isTLAIdentifier(_ name: String) -> Bool {
    guard let first = name.first, first.isLetter || first == "_" else { return false }
    return name.allSatisfy { $0.isLetter || $0.isNumber || $0 == "_" }
}

/// The element-sum shapes the model reads, so `generateTLA`
/// emits exactly the recursive helpers its `reduce(0, +)`
/// calls print through.
private enum ElementSumShape: Hashable {
    case sequence, set, values
}

private func elementSumShapes(
    _ model: AnalyzedModel
) -> Set<ElementSumShape> {
    var contexts: [(Expr, [String: ValueType])] = []
    let baseTypes = modelTypes(model)
    for constant in model.constants {
        contexts.append((constant.value, baseTypes))
    }
    for variable in model.variables {
        contexts.append((variable.initial, baseTypes))
    }
    for analyzedOperator in model.allOperators {
        let types = baseTypes.merging(
            Dictionary(uniqueKeysWithValues:
                analyzedOperator.parameters.map {
                    ($0.name, $0.type)
                })
        ) { _, parameter in parameter }
        contexts.append((analyzedOperator.expression, types))
    }
    for action in model.actions {
        let types = baseTypes.merging(
            Dictionary(uniqueKeysWithValues:
                action.parameters.map { ($0.name, $0.type) })
        ) { _, parameter in parameter }
        for path in action.paths {
            for expression in path.guards + path.primeConstraints
                + path.assignments.map(\.value) {
                contexts.append((expression, types))
            }
        }
    }
    for refinement in model.refinements {
        for field in refinement.fields {
            contexts.append((field.expression, baseTypes))
        }
    }
    var shapes: Set<ElementSumShape> = []
    func scan(_ expression: Expr, _ types: [String: ValueType]) {
        if case .call(let base, "reduce", _) = expression.kind {
            if case .member(_, "values") = base.kind {
                shapes.insert(.values)
            } else if case .set = inferredType(
                of: base, types: types) {
                shapes.insert(.set)
            } else {
                shapes.insert(.sequence)
            }
        }
        for child in expressionChildren(of: expression) {
            scan(child, types)
        }
    }
    for (expression, types) in contexts {
        scan(expression, types)
    }
    return shapes
}

/// Which string case-conversion helpers the module needs:
/// `uppercased()` and `lowercased()` over a string base,
/// wherever they appear (operators, actions, refinements).
private enum StringCaseShape: Hashable {
    case upper, lower
}

private func stringCaseShapes(
    _ model: AnalyzedModel
) -> Set<StringCaseShape> {
    var shapes: Set<StringCaseShape> = []
    func scan(_ expression: Expr) {
        if case .call(_, let method, _) = expression.kind {
            if method == "uppercased" { shapes.insert(.upper) }
            if method == "lowercased" { shapes.insert(.lower) }
        }
        for child in expressionChildren(of: expression) {
            scan(child)
        }
    }
    for analyzedOperator in model.allOperators {
        scan(analyzedOperator.expression)
    }
    for action in model.actions {
        for path in action.paths {
            for expression in path.guards + path.primeConstraints
                + path.assignments.map(\.value) {
                scan(expression)
            }
        }
    }
    for refinement in model.refinements {
        for field in refinement.fields {
            scan(field.expression)
        }
    }
    for constant in model.constants {
        scan(constant.value)
    }
    for variable in model.variables {
        scan(variable.initial)
    }
    return shapes
}

/// Whether the module mentions nil anywhere, and so must declare the
/// model value `Null`.
private func modelUsesNull(_ model: AnalyzedModel) -> Bool {
    func typeUsesNull(_ type: ValueType) -> Bool {
        switch type {
        case .optional: return true
        case .dictionary(_, let value, _): return typeUsesNull(value)
        case .array(let element), .set(let element): return typeUsesNull(element)
        case .record(let fields):
            return fields.contains { $0.type.map(typeUsesNull) ?? false }
        case .enumeration(_, let cases):
            return cases.contains { enumCase in
                enumCase.payloads.contains { typeUsesNull($0.type) }
            }
        case .int, .bool, .string: return false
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
            func valueUsesNull(_ value: Value) -> Bool {
                switch value {
                case .optional(let wrapped):
                    return wrapped.map(valueUsesNull) ?? true
                case .enumeration(_, _, let payloads):
                    return payloads.contains { valueUsesNull($0.value) }
                case .array(let elements), .set(let elements):
                    return elements.contains(where: valueUsesNull)
                case .dictionary(let entries):
                    return entries.contains {
                        valueUsesNull($0.key) || valueUsesNull($0.value)
                    }
                case .int, .bool, .string, .modelValue, .infiniteSet:
                    return false
                }
            }
            return valueUsesNull(value)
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
        case .tupleLiteral(let elements):
            return elements.contains { expressionUsesNull($0.value) }
        case .index(let base, let key), .append(let base, let key),
             .setInsert(let base, let key), .setRemove(let base, let key):
            return expressionUsesNull(base) || expressionUsesNull(key)
        case .dictionaryUpdate(let base, let key, let value),
             .arrayUpdate(let base, let key, let value):
            return expressionUsesNull(base) || expressionUsesNull(key)
                || expressionUsesNull(value)
        case .call(let base, _, let arguments):
            return expressionUsesNull(base) || arguments.contains(where: expressionUsesNull)
        case .allSatisfy(let base, let predicate):
            return expressionUsesNull(base)
                || expressionUsesNull(predicate)
        case .conditional(let condition, let thenExpr, let elseExpr):
            return expressionUsesNull(condition) || expressionUsesNull(thenExpr)
                || expressionUsesNull(elseExpr)
        case .functionCall(_, let arguments):
            return arguments.contains { expressionUsesNull($0.value) }
        case .quantified(_, let binders, let body):
            return binders.contains { expressionUsesNull($0.domain) }
                || expressionUsesNull(body)
        case .setBuilder(let element, let binders, let predicate):
            return expressionUsesNull(element)
                || binders.contains { expressionUsesNull($0.domain) }
                || (predicate.map(expressionUsesNull) ?? false)
        case .functionConstructor(let binders, let body):
            return binders.contains { expressionUsesNull($0.domain) }
                || expressionUsesNull(body)
        case .functionSet(let domain, let codomain):
            return expressionUsesNull(domain) || expressionUsesNull(codomain)
        case .recordSet(let fields):
            return fields.contains { expressionUsesNull($0.domain) }
        case .except(let base, let updates):
            return expressionUsesNull(base) || updates.contains {
                expressionUsesNull($0.value)
            }
        case .tlaIndex(let base, let key):
            return expressionUsesNull(base) || expressionUsesNull(key)
        case .choose(let binder, let body):
            return expressionUsesNull(binder.domain) || expressionUsesNull(body)
        case .letIn(let bindings, let body):
            return bindings.contains { expressionUsesNull($0.value) }
                || expressionUsesNull(body)
        case .prime(let inner), .unchanged(let inner), .always(let inner),
             .eventually(let inner), .enabled(let inner):
            return expressionUsesNull(inner)
        case .leadsTo(let left, let right):
            return expressionUsesNull(left) || expressionUsesNull(right)
        case .actionBox(let body, _, _), .actionDiamond(let body, _):
            return expressionUsesNull(body)
        case .fairness(_, _, let action):
            return expressionUsesNull(action)
        case .trap:
            return false
        case .lambda(_, let body), .label(_, let body),
             .subexpression(let body, _):
            return expressionUsesNull(body)
        case .subexpressionApply(let base, let arguments):
            return expressionUsesNull(base)
                || arguments.contains { expressionUsesNull($0) }
        case .actionCompose(let left, let right):
            return expressionUsesNull(left)
                || expressionUsesNull(right)
        case .enumCase(_, _, let arguments):
            return arguments.contains { expressionUsesNull($0.value) }
        case .enumPayload(let base, _, _),
             .enumCaseMatch(let base, _, _):
            return expressionUsesNull(base)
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

/// Types with primed state variables added, so printing a step
/// predicate still knows `count'` is an Int (or a String, for `\o`).
private func primedTypes(_ model: AnalyzedModel) -> [String: ValueType] {
    modelTypes(model).merging(
        Dictionary(uniqueKeysWithValues: model.variableTypes.map { ("\($0.key)'", $0.value) })
    ) { _, primed in primed }
}

/// A step predicate's expression as a TLA+ action predicate: plain
/// state variables are primed (the after state), `before.<variable>`
/// loses its prefix (the before state), and a parameterless operator
/// that reads state (computed property, invariant) is expanded with
/// its variables primed, since `total'` is not a TLA+ operator.
/// Helper calls stay calls; their arguments are primed.
private func primed(
    _ expression: Expr, operator analyzedOperator: AnalyzedOperator, model: AnalyzedModel
) -> Expr {
    let variableNames = Set(model.variables.map(\.name))
    func rewrite(_ inner: Expr) -> Expr {
        switch inner.kind {
        case .identifier(let name):
            if let parameter = analyzedOperator.beforeParameterName,
               name.hasPrefix(parameter + ".") {
                return Expr(
                    .identifier(String(name.dropFirst(parameter.count + 1))),
                    line: inner.line, column: inner.column
                )
            }
            if variableNames.contains(name) {
                return Expr(.identifier(name + "'"), line: inner.line, column: inner.column)
            }
            if let referenced = model.operatorsByName[name],
               referenced.parameters.isEmpty,
               referenced.kind != .actionProperty,
               referenced.kind != .actionConstraint {
                return rewrite(referenced.expression)
            }
            return inner
        case .literal, .memberAccess, .nilLiteral:
            return inner
        case .unary(let unaryOperator, let operand):
            return Expr(.unary(unaryOperator, rewrite(operand)), line: inner.line, column: inner.column)
        case .binary(let binaryOperator, let left, let right):
            return Expr(
                .binary(binaryOperator, rewrite(left), rewrite(right)), line: inner.line, column: inner.column
            )
        case .dictionaryLiteral(let entries):
            return Expr(.dictionaryLiteral(entries.map {
                DictionaryLiteralEntry(key: rewrite($0.key), value: rewrite($0.value))
            }), line: inner.line, column: inner.column)
        case .index(let base, let key):
            return Expr(.index(base: rewrite(base), key: rewrite(key)), line: inner.line, column: inner.column)
        case .dictionaryUpdate(let base, let key, let value):
            return Expr(.dictionaryUpdate(
                base: rewrite(base), key: rewrite(key), value: rewrite(value)
            ), line: inner.line, column: inner.column)
        case .coalesce(let left, let right):
            return Expr(.coalesce(rewrite(left), rewrite(right)), line: inner.line, column: inner.column)
        case .unwrap(let operand):
            return Expr(.unwrap(rewrite(operand)), line: inner.line, column: inner.column)
        case .arrayLiteral(let elements):
            return Expr(.arrayLiteral(elements.map(rewrite)), line: inner.line, column: inner.column)
        case .setLiteral(let elements):
            return Expr(.setLiteral(elements.map(rewrite)), line: inner.line, column: inner.column)
        case .tupleLiteral(let elements):
            return Expr(.tupleLiteral(elements.map {
                CallArgument(label: $0.label, value: rewrite($0.value))
            }), line: inner.line, column: inner.column)
        case .member(let base, let name):
            return Expr(.member(base: rewrite(base), name: name), line: inner.line, column: inner.column)
        case .call(let base, let method, let arguments):
            return Expr(.call(
                base: rewrite(base), method: method, arguments: arguments.map(rewrite)
            ), line: inner.line, column: inner.column)
        case .allSatisfy(let base, let predicate):
            return Expr(.allSatisfy(
                base: rewrite(base), predicate: rewrite(predicate)
            ), line: inner.line, column: inner.column)
        case .append(let base, let element):
            return Expr(.append(base: rewrite(base), element: rewrite(element)), line: inner.line, column: inner.column)
        case .tail(let base):
            return Expr(.tail(base: rewrite(base)), line: inner.line, column: inner.column)
        case .arrayUpdate(let base, let index, let value):
            return Expr(.arrayUpdate(
                base: rewrite(base), index: rewrite(index), value: rewrite(value)
            ), line: inner.line, column: inner.column)
        case .setInsert(let base, let element):
            return Expr(
                .setInsert(base: rewrite(base), element: rewrite(element)), line: inner.line, column: inner.column
            )
        case .setRemove(let base, let element):
            return Expr(
                .setRemove(base: rewrite(base), element: rewrite(element)), line: inner.line, column: inner.column
            )
        case .conditional(let condition, let thenExpr, let elseExpr):
            return Expr(.conditional(
                condition: rewrite(condition),
                then: rewrite(thenExpr), else: rewrite(elseExpr)
            ), line: inner.line, column: inner.column)
        case .functionCall(let name, let arguments):
            return Expr(.functionCall(name: name, arguments: arguments.map {
                CallArgument(label: $0.label, value: rewrite($0.value))
            }), line: inner.line, column: inner.column)
        case .enumCase(let typeName, let caseName, let arguments):
            return Expr(.enumCase(
                typeName: typeName, caseName: caseName,
                arguments: arguments.map {
                    CallArgument(label: $0.label, value: rewrite($0.value))
                }), line: inner.line, column: inner.column)
        case .enumPayload(let base, let caseName, let index):
            return Expr(.enumPayload(
                base: rewrite(base), caseName: caseName, index: index),
                line: inner.line, column: inner.column)
        case .enumCaseMatch(let subject, let typeName, let caseName):
            return Expr(.enumCaseMatch(
                subject: rewrite(subject), typeName: typeName,
                caseName: caseName), line: inner.line, column: inner.column)
        case .quantified, .setBuilder, .functionConstructor, .functionSet,
             .recordSet, .except, .tlaIndex, .choose, .letIn, .prime,
             .unchanged, .always, .eventually, .leadsTo, .actionBox,
             .actionDiamond, .fairness, .trap, .lambda, .enabled, .label, .subexpression, .subexpressionApply, .actionCompose:
            // TLA+ frontend constructs never reach a Swift step
            // predicate; leave them as written.
            return inner
        }
    }
    return rewrite(expression)
}
