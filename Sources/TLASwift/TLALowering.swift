/// Lowering a parsed TLA+ module (plus an optional .cfg) to the
/// common IR, so the existing checker and liveness engine run it.
///
/// Transition construction is the design constraint: successors of
/// an arbitrary `Next` predicate cannot be enumerated without
/// variable domains, so `Next` must have the generated/typical
/// shape — a disjunction of actions, each an existential over finite
/// (constant) domains of a conjunction of guards, primed equalities,
/// and `UNCHANGED`. Anything else is a clear error naming the
/// construct, and stays a TODO item.

struct TLAConfig {
    var specification: String?
    var initName: String?
    var nextName: String?
    var invariants: [String] = []
    var properties: [String] = []
    var constraints: [String] = []
    var actionConstraints: [String] = []
    var constants: [(name: String, value: Expr)] = []
    var checkDeadlock: Bool?
}

private let tlaConfigKeywords: Set<String> = [
    "SPECIFICATION", "INIT", "NEXT", "INVARIANT", "INVARIANTS",
    "PROPERTY", "PROPERTIES", "CONSTRAINT", "CONSTRAINTS",
    "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS", "CONSTANTS", "CONSTANT",
    "CHECK_DEADLOCK", "SYMMETRY", "VIEW", "POSTCONDITION", "ALIAS",
]

func parseTLAConfig(source: String) throws(TLAError) -> TLAConfig {
    var parser = try TLAParser(source: source)
    var config = TLAConfig()
    while parser.current.kind != .end {
        guard case .identifier(let keyword) = parser.current.kind,
              tlaConfigKeywords.contains(keyword) else {
            throw parser.error(
                "expected a .cfg entry (SPECIFICATION, INVARIANT, "
                    + "CONSTANTS, ...), found '\(parser.current.text)'"
            )
        }
        parser.advance()
        switch keyword {
        case "SPECIFICATION":
            config.specification = try parser.expectIdentifier().name
        case "INIT":
            config.initName = try parser.expectIdentifier().name
        case "NEXT":
            config.nextName = try parser.expectIdentifier().name
        case "INVARIANT", "INVARIANTS":
            config.invariants += try parseConfigNames(&parser)
        case "PROPERTY", "PROPERTIES":
            config.properties += try parseConfigNames(&parser)
        case "CONSTRAINT", "CONSTRAINTS":
            config.constraints += try parseConfigNames(&parser)
        case "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS":
            config.actionConstraints += try parseConfigNames(&parser)
        case "CONSTANTS", "CONSTANT":
            while case .identifier(let name) = parser.current.kind,
                  !tlaConfigKeywords.contains(name) {
                parser.advance()
                if parser.isSymbol("<") {
                    throw parser.error(
                        "constant override '\(name) <- ...' is not supported yet"
                    )
                }
                try parser.expectSymbol("=")
                let value = try parser.parseExpr(minPrecedence: 0, bullet: nil)
                config.constants.append((name: name, value: value))
                if parser.isSymbol(",") { parser.advance() }
            }
        case "CHECK_DEADLOCK":
            guard case .identifier(let value) = parser.current.kind,
                  value == "TRUE" || value == "FALSE" else {
                throw parser.error("CHECK_DEADLOCK takes TRUE or FALSE")
            }
            parser.advance()
            config.checkDeadlock = value == "TRUE"
        case "SYMMETRY":
            throw parser.error("SYMMETRY is not supported yet")
        case "VIEW":
            throw parser.error("VIEW is not supported yet")
        default:
            throw parser.error("\(keyword) in a .cfg is not supported yet")
        }
    }
    return config
}

private func parseConfigNames(
    _ parser: inout TLAParser
) throws(TLAError) -> [String] {
    var names: [String] = []
    while case .identifier(let name) = parser.current.kind,
          !tlaConfigKeywords.contains(name) {
        names.append(name)
        parser.advance()
        if parser.isSymbol(",") { parser.advance() }
    }
    guard !names.isEmpty else {
        throw parser.error("expected at least one name in this .cfg entry")
    }
    return names
}

private let tlaStandardModules: Set<String> = [
    "Integers", "Naturals", "Sequences", "FiniteSets", "TLC",
]

private let tlaBuiltinOperators: [String: ClosedRange<Int>] = [
    "Len": 1...1, "Head": 1...1, "Tail": 1...1, "Append": 2...2,
    "SubSeq": 3...3, "Cardinality": 1...1, "IsFiniteSet": 1...1,
    "PrintT": 1...1, "Assert": 2...2, "Seq": 1...1,
    "SelectSeq": 2...2, "SortSeq": 2...2, "ToString": 1...1,
    "Permutations": 1...1,
]

private let tlaBuiltinIdentifiers: Set<String> = ["Nat", "Int", "STRING"]

/// Model checks a TLA+ module. `config` is the text of the `.cfg`
/// file (SPECIFICATION / INVARIANT / PROPERTY / CONSTANTS / ...);
/// without one, the specification is taken from `Spec` (or the
/// `Init`/`Next` definitions) and invariants and properties are
/// inferred from definitions — a documented deviation from TLC,
/// which checks nothing without a .cfg, matching the convenience of
/// `tla file.swift`. Deadlock is reported only when asked for, by
/// `checkDeadlock` or `CHECK_DEADLOCK TRUE` in the .cfg.
public func checkTLA(
    source: String,
    config: String? = nil,
    maxStates: Int = 10_000,
    checkDeadlock: Bool = false
) throws(TLAError) -> CheckResult {
    guard maxStates > 0 else {
        throw TLAError.invalidBound(maxStates)
    }
    var parser = try TLAParser(source: source)
    let module = try parser.parseModule()
    let parsedConfig: TLAConfig?
    if let config {
        parsedConfig = try parseTLAConfig(source: config)
    } else {
        parsedConfig = nil
    }
    var lowering = TLALowering(module: module, config: parsedConfig)
    let model = try lowering.lower()
    return try runCheck(
        model: model, maxStates: maxStates,
        checkDeadlock: checkDeadlock || (parsedConfig?.checkDeadlock ?? false)
    )
}

private struct TLALowering {
    let module: TLAModule
    let config: TLAConfig?
    var definitions: [String: TLAModule.Definition] = [:]
    var constantValues: [String: Value] = [:]
    var fairness: [(isStrong: Bool, actionName: String, binders: [TLABinder])] = []
    var specProperties: [(name: String, body: Expr)] = []
    var initName: String?
    var nextName: String?
    var specName: String?

    var variableNames: Set<String> { Set(module.variables) }

    func semanticError(_ message: String, line: Int? = nil) -> TLAError {
        .semantic(line: line, message: message)
    }

    mutating func lower() throws(TLAError) -> AnalyzedModel {
        for name in module.extends where !tlaStandardModules.contains(name) {
            throw semanticError(
                "EXTENDS \(name) is not supported yet (standard modules "
                    + "Integers, Naturals, Sequences, FiniteSets, TLC are); "
                    + "there is no module loading yet"
            )
        }
        var declared: Set<String> = []
        for name in module.variables + module.constants {
            guard declared.insert(name).inserted else {
                throw semanticError("'\(name)' is declared more than once")
            }
        }
        for definition in module.definitions {
            guard declared.insert(definition.name).inserted else {
                throw semanticError(
                    "'\(definition.name)' is declared more than once",
                    line: definition.line
                )
            }
            definitions[definition.name] = definition
        }
        try resolveConstants()
        if config == nil {
            // A constant used as a binder domain needs a .cfg set
            // assignment; as a bare model value it cannot be
            // enumerated. (Generated modules only use Null inside a
            // set literal, which is fine.)
            for definition in module.definitions {
                try checkConstantDomains(definition.body)
            }
        }
        for definition in module.definitions {
            try validate(
                definition.body,
                bound: Set(definition.parameters).subtracting(
                    definition.operatorParameters.keys
                ),
                boundOperators: definition.operatorParameters
            )
        }
        for assumption in module.assumptions {
            try validate(assumption, bound: [])
            let value = try evaluate(
                assumption, environment: constantValues,
                operators: definitionOperators()
            )
            guard value == .bool(true) else {
                throw semanticError(
                    "an ASSUME is false under the .cfg constants: \(value)",
                    line: assumption.line
                )
            }
        }

        let (initExpr, nextExpr) = try resolveSpec()
        let initialValues = try solveInit(initExpr)
        var actions = try extractActions(nextExpr)
        try applyFairness(to: &actions)

        var invariants: [AnalyzedInvariant] = []
        var temporalProperties: [AnalyzedTemporalProperty] = []
        var constraints: [String] = []
        var actionConstraints: [String] = []
        var actionProperties: [String] = []
        var replacedOperators: [String: AnalyzedOperator] = [:]
        var syntheticOperators: [AnalyzedOperator] = []

        func addProperty(name: String, body: Expr) throws(TLAError) {
            switch try classifyProperty(name: name, body: body) {
            case .temporal(let kind, let predicate, let target):
                replacedOperators[name] = AnalyzedOperator(
                    name: name, kind: .temporal, parameters: [],
                    returnType: .int, expression: predicate, line: body.line
                )
                var targetName: String?
                if let target {
                    targetName = uniqueName(name + "Target")
                    syntheticOperators.append(AnalyzedOperator(
                        name: targetName!, kind: .temporal, parameters: [],
                        returnType: .int, expression: target, line: body.line
                    ))
                }
                temporalProperties.append(AnalyzedTemporalProperty(
                    name: name, kind: kind, targetName: targetName,
                    line: body.line
                ))
            case .actionProperty(let predicate):
                var analyzed = AnalyzedOperator(
                    name: name, kind: .actionProperty, parameters: [],
                    returnType: .int,
                    expression: stepPredicate(predicate), line: body.line
                )
                analyzed.beforeParameterName = "before"
                replacedOperators[name] = analyzed
                actionProperties.append(name)
            case .invariant(let predicate):
                invariants.append(AnalyzedInvariant(
                    name: name, expression: predicate, line: body.line
                ))
            case .fairness(let isStrong, let actionName, let binders):
                fairness.append((isStrong, actionName, binders))
            }
        }

        if let config {
            for name in config.invariants {
                invariants.append(try invariant(named: name))
            }
            for name in config.properties {
                guard let definition = definitions[name] else {
                    throw semanticError(
                        ".cfg PROPERTY '\(name)' is not defined in the module"
                    )
                }
                try addProperty(name: name, body: definition.body)
            }
            for (name, body) in specProperties {
                try addProperty(name: name, body: body)
            }
            for name in config.constraints {
                _ = try invariant(named: name)
                constraints.append(name)
            }
            for name in config.actionConstraints {
                guard let definition = definitions[name] else {
                    throw semanticError(
                        ".cfg ACTION_CONSTRAINT '\(name)' is not defined in the module"
                    )
                }
                var analyzed = AnalyzedOperator(
                    name: name, kind: .actionConstraint, parameters: [],
                    returnType: .int,
                    expression: stepPredicate(definition.body),
                    line: definition.line
                )
                analyzed.beforeParameterName = "before"
                replacedOperators[name] = analyzed
                actionConstraints.append(name)
            }
        } else {
            let inferred = try inferChecks(
                initialValues: initialValues, actions: actions,
                addProperty: addProperty,
                constraints: &constraints,
                actionConstraints: &actionConstraints
            )
            invariants += inferred.invariants
            for (name, analyzed) in inferred.replacedOperators {
                replacedOperators[name] = analyzed
            }
        }

        // Fairness named in a PROPERTY is applied here, after every
        // property has been classified.
        try applyFairness(to: &actions)

        var allOperators: [AnalyzedOperator] = []
        for definition in module.definitions {
            if let replaced = replacedOperators[definition.name] {
                allOperators.append(replaced)
            } else {
                allOperators.append(AnalyzedOperator(
                    name: definition.name, kind: .helper,
                    parameters: definition.parameters.map {
                        AnalyzedParameter(
                            label: nil, name: $0, type: .int,
                            line: definition.line
                        )
                    },
                    returnType: .int, expression: definition.body,
                    line: definition.line,
                    operatorParameters: definition.operatorParameters
                ))
            }
        }
        for (name, analyzed) in replacedOperators
        where definitions[name] == nil {
            allOperators.append(analyzed)
        }
        allOperators += syntheticOperators

        return AnalyzedModel(
            enums: [],
            variables: module.variables.map {
                VariableDecl(
                    name: $0, annotation: nil,
                    initial: Expr(.literal(.int(0)), line: 0), line: 0
                )
            },
            variableTypes: Dictionary(
                uniqueKeysWithValues: module.variables.map { ($0, ValueType.int) }
            ),
            initialValues: initialValues,
            constants: [],
            constantValues: constantValues,
            constantTypes: Dictionary(
                uniqueKeysWithValues: module.constants.map { ($0, ValueType.int) }
            ),
            actions: actions,
            invariants: invariants,
            temporalProperties: temporalProperties,
            constraints: constraints,
            actionProperties: actionProperties,
            actionConstraints: actionConstraints,
            operators: [],
            allOperators: allOperators
        )
    }

    func uniqueName(_ base: String) -> String {
        var name = base
        while definitions[name] != nil || variableNames.contains(name) {
            name += "Property"
        }
        return name
    }

    func definitionOperators() -> [String: AnalyzedOperator] {
        Dictionary(uniqueKeysWithValues: module.definitions.map { definition in
            (definition.name, AnalyzedOperator(
                name: definition.name, kind: .helper,
                parameters: definition.parameters.map {
                    AnalyzedParameter(
                        label: nil, name: $0, type: .int, line: definition.line
                    )
                },
                returnType: .int, expression: definition.body,
                line: definition.line,
                operatorParameters: definition.operatorParameters
            ))
        })
    }

    mutating func resolveConstants() throws(TLAError) {
        guard let config else {
            // Without a .cfg every constant is its own model value,
            // so `CONSTANTS Null` works as generated. A constant
            // meant as a number needs a .cfg assignment.
            for name in module.constants {
                constantValues[name] = .modelValue(name)
            }
            return
        }
        for (name, value) in config.constants {
            guard module.constants.contains(name) else {
                throw semanticError(
                    ".cfg assigns constant '\(name)', which the module "
                        + "does not declare"
                )
            }
            var environment = constantValues
            var calls: Set<String> = []
            var identifiers: Set<String> = []
            collectNames(in: value, calls: &calls, identifiers: &identifiers)
            for identifier in identifiers
            where environment[identifier] == nil
                && definitions[identifier] == nil
                && !tlaBuiltinIdentifiers.contains(identifier) {
                // An undeclared name in a .cfg value is a model value:
                // RM = {rm1, rm2}, Null = Null.
                environment[identifier] = .modelValue(identifier)
            }
            constantValues[name] = try evaluate(
                value, environment: environment,
                operators: definitionOperators()
            )
        }
        let missing = module.constants.filter { constantValues[$0] == nil }
        guard missing.isEmpty else {
            throw semanticError(
                "the .cfg does not assign constant(s) "
                    + missing.joined(separator: ", ")
                    + "; add CONSTANTS \(missing[0]) = ... to the .cfg"
            )
        }
    }

    func checkConstantDomains(_ expression: Expr) throws(TLAError) {
        let binders: [TLABinder]
        switch expression.kind {
        case .quantified(_, let found, _),
             .functionConstructor(let found, _):
            binders = found
        case .setBuilder(_, let found, _):
            binders = found
        case .choose(let binder, _):
            binders = [binder]
        default:
            binders = []
        }
        for binder in binders {
            if case .identifier(let name) = binder.domain.kind,
               module.constants.contains(name) {
                throw semanticError(
                    "the domain of '\(binder.name)' is the constant "
                        + "'\(name)', which needs a .cfg assignment "
                        + "(CONSTANTS \(name) = {...})",
                    line: binder.domain.line
                )
            }
        }
        for child in children(of: expression) {
            try checkConstantDomains(child)
        }
    }

    // MARK: Scope validation

    func validate(
        _ expression: Expr, bound: Set<String>,
        boundOperators: [String: Int] = [:]
    ) throws(TLAError) {
        func checkRebinding(
            _ names: [String], line: Int
        ) throws(TLAError) {
            // SANY rejects rebinding an enclosing name; silently
            // shadowing it would miscompile the inner body.
            var seen: Set<String> = []
            for name in names {
                guard seen.insert(name).inserted,
                      !bound.contains(name),
                      boundOperators[name] == nil else {
                    throw semanticError(
                        "'\(name)' is already bound in an enclosing "
                            + "scope; TLA+ does not allow rebinding it",
                        line: line
                    )
                }
            }
        }
        switch expression.kind {
        case .identifier(let name):
            guard bound.contains(name) || boundOperators[name] != nil
                || variableNames.contains(name)
                || module.constants.contains(name)
                || definitions[name] != nil
                || tlaBuiltinIdentifiers.contains(name)
                || name == "@" else {
                throw semanticError(
                    "unknown name '\(name)'", line: expression.line
                )
            }
        case .functionCall(let name, let arguments):
            if let arity = boundOperators[name] {
                guard arity == arguments.count else {
                    throw semanticError(
                        "'\(name)' takes \(arity) argument(s), "
                            + "found \(arguments.count)",
                        line: expression.line
                    )
                }
            } else if let definition = definitions[name] {
                guard definition.parameters.count == arguments.count else {
                    throw semanticError(
                        "'\(name)' takes \(definition.parameters.count) "
                            + "argument(s), found \(arguments.count)",
                        line: expression.line
                    )
                }
            } else if let arity = tlaBuiltinOperators[name] {
                guard arity.contains(arguments.count) else {
                    throw semanticError(
                        "'\(name)' takes \(arity.lowerBound) argument(s), "
                            + "found \(arguments.count)",
                        line: expression.line
                    )
                }
            } else if bound.contains(name) {
                throw semanticError(
                    "calling the bound name '\(name)' as an operator is "
                        + "not supported yet",
                    line: expression.line
                )
            } else {
                throw semanticError(
                    "unknown operator '\(name)'", line: expression.line
                )
            }
            for argument in arguments {
                try validate(
                    argument.value, bound: bound,
                    boundOperators: boundOperators
                )
            }
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            try checkRebinding(
                binders.flatMap(\.boundNames), line: expression.line
            )
            var inner = bound
            for binder in binders {
                try validate(
                    binder.domain, bound: inner,
                    boundOperators: boundOperators
                )
                inner.formUnion(binder.boundNames)
            }
            try validate(
                body, bound: inner, boundOperators: boundOperators
            )
        case .setBuilder(let element, let binders, let predicate):
            try checkRebinding(
                binders.flatMap(\.boundNames), line: expression.line
            )
            var inner = bound
            for binder in binders {
                try validate(
                    binder.domain, bound: inner,
                    boundOperators: boundOperators
                )
                inner.formUnion(binder.boundNames)
            }
            try validate(
                element, bound: inner, boundOperators: boundOperators
            )
            if let predicate {
                try validate(
                    predicate, bound: inner,
                    boundOperators: boundOperators
                )
            }
        case .choose(let binder, let body):
            try checkRebinding(binder.boundNames, line: expression.line)
            try validate(
                binder.domain, bound: bound,
                boundOperators: boundOperators
            )
            try validate(
                body, bound: bound.union(binder.boundNames),
                boundOperators: boundOperators
            )
        case .lambda(let parameters, let body):
            try checkRebinding(parameters, line: expression.line)
            try validate(
                body, bound: bound.union(parameters),
                boundOperators: boundOperators
            )
        case .letIn(let bindings, let body):
            try checkRebinding(bindings.map(\.name), line: expression.line)
            let names = bound.union(bindings.map(\.name))
            for binding in bindings {
                try validate(
                    binding.value,
                    bound: names.union(binding.parameters).subtracting(
                        binding.operatorParameters.keys
                    ),
                    boundOperators: boundOperators.merging(
                        binding.operatorParameters
                    ) { _, new in new }
                )
            }
            try validate(body, bound: names, boundOperators: boundOperators)
        case .except(let base, let updates):
            try validate(base, bound: bound, boundOperators: boundOperators)
            for update in updates {
                for component in update.path {
                    if case .key(let key) = component {
                        try validate(key, bound: bound)
                    }
                }
                try validate(
                    update.value, bound: bound.union(["@"]),
                    boundOperators: boundOperators
                )
            }
        default:
            for child in children(of: expression) {
                try validate(
                    child, bound: bound, boundOperators: boundOperators
                )
            }
        }
    }

    func children(of expression: Expr) -> [Expr] {
        switch expression.kind {
        case .literal, .identifier, .memberAccess, .nilLiteral, .trap:
            return []
        case .unary(_, let inner), .unwrap(let inner), .tail(let inner),
             .prime(let inner), .unchanged(let inner), .always(let inner),
             .eventually(let inner):
            return [inner]
        case .binary(_, let left, let right), .coalesce(let left, let right),
             .leadsTo(let left, let right):
            return [left, right]
        case .dictionaryLiteral(let entries):
            return entries.flatMap { [$0.key, $0.value] }
        case .arrayLiteral(let elements), .setLiteral(let elements):
            return elements
        case .index(let base, let key), .tlaIndex(let base, let key),
             .append(let base, let key), .setInsert(let base, let key),
             .setRemove(let base, let key):
            return [base, key]
        case .dictionaryUpdate(let base, let key, let value),
             .arrayUpdate(let base, let key, let value):
            return [base, key, value]
        case .member(let base, _):
            return [base]
        case .call(let base, _, let arguments):
            return [base] + arguments
        case .conditional(let condition, let thenExpr, let elseExpr):
            return [condition, thenExpr, elseExpr]
        case .functionCall(_, let arguments):
            return arguments.map(\.value)
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            return binders.map(\.domain) + [body]
        case .setBuilder(let element, let binders, let predicate):
            return [element] + binders.map(\.domain)
                + (predicate.map { [$0] } ?? [])
        case .functionSet(let domain, let codomain):
            return [domain, codomain]
        case .recordSet(let fields):
            return fields.map(\.domain)
        case .except(let base, let updates):
            return [base] + updates.flatMap { update in
                update.path.compactMap { component in
                    if case .key(let key) = component { return key }
                    return nil
                } + [update.value]
            }
        case .choose(let binder, let body):
            return [binder.domain, body]
        case .letIn(let bindings, let body):
            return bindings.map(\.value) + [body]
        case .actionBox(let body, let subscriptExpression, _),
             .actionDiamond(let body, let subscriptExpression):
            return [body, subscriptExpression]
        case .fairness(_, let subscriptExpression, let action):
            return [subscriptExpression, action]
        case .lambda(_, let body):
            return [body]
        }
    }

    func containsPrime(_ expression: Expr) -> Bool {
        if case .prime = expression.kind { return true }
        return children(of: expression).contains(where: containsPrime)
    }

    func containsTemporal(_ expression: Expr) -> Bool {
        switch expression.kind {
        case .always, .eventually, .leadsTo, .actionBox, .actionDiamond,
             .fairness:
            return true
        default:
            return children(of: expression).contains(where: containsTemporal)
        }
    }

    // MARK: Definition expansion

    /// Expands a top-level definition reference or call, and LET
    /// bindings, one layer. Helper calls inside an expression are
    /// not expanded; they evaluate through the operator table.
    func expanded(_ expression: Expr, depth: Int = 0) throws(TLAError) -> Expr {
        guard depth < 100 else {
            throw semanticError(
                "definition expansion is too deep (recursive definition?)",
                line: expression.line
            )
        }
        switch expression.kind {
        case .identifier(let name):
            if let definition = definitions[name],
               definition.parameters.isEmpty {
                return try expanded(definition.body, depth: depth + 1)
            }
            return expression
        case .functionCall(let name, let arguments):
            if let definition = definitions[name],
               definition.parameters.count == arguments.count {
                let assignments = zip(
                    definition.parameters, arguments.map(\.value)
                ).map { (name: $0.0, value: $0.1) }
                return try expanded(
                    substituting(definition.body, assignments: assignments),
                    depth: depth + 1
                )
            }
            return expression
        case .letIn(let bindings, let body):
            var result = body
            for binding in bindings where binding.parameters.isEmpty {
                result = substituting(
                    result,
                    assignments: [(name: binding.name, value: binding.value)]
                )
            }
            let parameterized = bindings.filter { !$0.parameters.isEmpty }
            if !parameterized.isEmpty {
                result = substitutingCalls(result, bindings: parameterized)
            }
            return try expanded(result, depth: depth + 1)
        default:
            return expression
        }
    }

    func substitutingCalls(_ expression: Expr, bindings: [TLALetBinding]) -> Expr {
        if case .functionCall(let name, let arguments) = expression.kind,
           let binding = bindings.first(where: { $0.name == name }),
           binding.parameters.count == arguments.count {
            let assignments = zip(
                binding.parameters, arguments.map(\.value)
            ).map { (name: $0.0, value: $0.1) }
            return substituting(binding.value, assignments: assignments)
        }
        // Rebuild through the generic substitution of a fresh name is
        // not possible; walk the common shapes LET bodies use.
        switch expression.kind {
        case .binary(let binaryOperator, let left, let right):
            return Expr(.binary(
                binaryOperator,
                substitutingCalls(left, bindings: bindings),
                substitutingCalls(right, bindings: bindings)
            ), line: expression.line)
        case .unary(let unaryOperator, let inner):
            return Expr(
                .unary(unaryOperator, substitutingCalls(inner, bindings: bindings)),
                line: expression.line
            )
        case .conditional(let condition, let thenExpr, let elseExpr):
            return Expr(.conditional(
                condition: substitutingCalls(condition, bindings: bindings),
                then: substitutingCalls(thenExpr, bindings: bindings),
                else: substitutingCalls(elseExpr, bindings: bindings)
            ), line: expression.line)
        default:
            return expression
        }
    }

    func flatten(
        _ expression: Expr, operator binaryOperator: BinaryOperator
    ) throws(TLAError) -> [Expr] {
        let expanded = try expanded(expression)
        if case .binary(let op, let left, let right) = expanded.kind,
           op == binaryOperator {
            return try flatten(left, operator: binaryOperator)
                + flatten(right, operator: binaryOperator)
        }
        return [expanded]
    }

    // MARK: Spec, Init, Next

    mutating func resolveSpec() throws(TLAError) -> (init: Expr, next: Expr) {
        if let config, let initName = config.initName,
           let nextName = config.nextName {
            self.initName = initName
            self.nextName = nextName
            guard let initDefinition = definitions[initName] else {
                throw semanticError(".cfg INIT '\(initName)' is not defined")
            }
            guard let nextDefinition = definitions[nextName] else {
                throw semanticError(".cfg NEXT '\(nextName)' is not defined")
            }
            return (initDefinition.body, nextDefinition.body)
        }
        let specDefinition: TLAModule.Definition?
        if let name = config?.specification {
            specName = name
            guard let definition = definitions[name] else {
                throw semanticError(
                    ".cfg SPECIFICATION '\(name)' is not defined in the module"
                )
            }
            specDefinition = definition
        } else {
            specDefinition = definitions["Spec"]
            if specDefinition != nil { specName = "Spec" }
        }
        guard let specDefinition else {
            guard let initDefinition = definitions["Init"],
                  let nextDefinition = definitions["Next"] else {
                throw semanticError(
                    "no Spec, Init, or Next definition to check; add a "
                        + "SPECIFICATION to the .cfg or define Spec"
                )
            }
            initName = "Init"
            nextName = "Next"
            return (initDefinition.body, nextDefinition.body)
        }
        var initExpr: Expr?
        var nextExpr: Expr?
        var initConjuncts: [Expr] = []
        for conjunct in try flatten(specDefinition.body, operator: .and) {
            switch conjunct.kind {
            case .actionBox(let body, let subscriptExpression, _):
                try validateSubscript(subscriptExpression, line: conjunct.line)
                nextExpr = body
                if case .identifier(let name) = body.kind { nextName = name }
            case .fairness(let isStrong, let subscriptExpression, let action):
                try validateSubscript(subscriptExpression, line: conjunct.line)
                fairness.append((
                    isStrong, try fairnessActionName(action), []
                ))
            case .quantified(true, let binders, let body):
                if case .fairness(let isStrong, let subscriptExpression, let action)
                    = body.kind {
                    try validateSubscript(
                        subscriptExpression, line: conjunct.line
                    )
                    fairness.append((
                        isStrong, try fairnessActionName(action), binders
                    ))
                } else {
                    specProperties.append((
                        name: uniqueName("SpecProperty"), body: conjunct
                    ))
                }
            case .always, .eventually, .leadsTo:
                specProperties.append((
                    name: uniqueName("SpecProperty"), body: conjunct
                ))
            case .identifier(let name) where definitions[name] != nil:
                if initExpr == nil {
                    initExpr = conjunct
                    initName = name
                } else {
                    specProperties.append((name: name, body: conjunct))
                }
            default:
                // An inline Init conjunct, e.g. Spec == x = 0 /\ ...
                initConjuncts.append(conjunct)
            }
        }
        if initExpr == nil, !initConjuncts.isEmpty {
            initExpr = initConjuncts.dropFirst().reduce(initConjuncts[0]) {
                Expr(.binary(.and, $0, $1), line: $1.line)
            }
        }
        guard let initExpr, let nextExpr else {
            throw semanticError(
                "Spec must have the shape Init /\\ [][Next]_vars "
                    + "(fairness and temporal conjuncts aside)",
                line: specDefinition.line
            )
        }
        return (initExpr, nextExpr)
    }

    func fairnessActionName(_ action: Expr) throws(TLAError) -> String {
        switch action.kind {
        case .identifier(let name):
            return name
        case .functionCall(let name, let arguments):
            // WF_vars(deposit(amount)) under \A amount: the arguments
            // must be the quantified binders, checked in applyFairness
            // through the binder domains. A constant argument is
            // fairness for one instance, which the checker does not
            // model separately.
            for argument in arguments {
                guard case .identifier = argument.value.kind else {
                    throw semanticError(
                        "fairness for a single argument instance "
                            + "('\(name)(...)') is not supported yet; "
                            + "quantify over the argument instead",
                        line: action.line
                    )
                }
            }
            return name
        default:
            throw semanticError(
                "fairness must name an action, as in WF_vars(Next)",
                line: action.line
            )
        }
    }

    func validateSubscript(_ expression: Expr, line: Int) throws(TLAError) {
        let expanded = try expanded(expression)
        let names: [String]
        switch expanded.kind {
        case .arrayLiteral(let elements):
            names = try elements.map { (element) throws(TLAError) in
                guard case .identifier(let name) = element.kind else {
                    throw semanticError(
                        "the _vars subscript must list variables", line: line
                    )
                }
                return name
            }
        case .identifier(let name):
            names = [name]
        default:
            throw semanticError(
                "the _vars subscript must be vars or a tuple of variables",
                line: line
            )
        }
        guard Set(names) == variableNames else {
            throw semanticError(
                "a subscript over a subset of the variables "
                    + "(\(names.joined(separator: ", "))) is not supported "
                    + "yet; use _vars over every variable",
                line: line
            )
        }
    }

    func solveInit(_ initExpr: Expr) throws(TLAError) -> [Value] {
        var assigned: [String: Value] = [:]
        var pending: [(name: String, value: Expr)] = []
        var guards: [Expr] = []
        for conjunct in try flatten(initExpr, operator: .and) {
            switch conjunct.kind {
            case .binary(.equal, let left, let right):
                if case .identifier(let name) = left.kind,
                   variableNames.contains(name) {
                    pending.append((name, right))
                } else if case .identifier(let name) = right.kind,
                          variableNames.contains(name) {
                    pending.append((name, left))
                } else {
                    guards.append(conjunct)
                }
            case .binary(.membership, let left, let right):
                guard case .identifier(let name) = left.kind,
                      variableNames.contains(name) else {
                    guards.append(conjunct)
                    continue
                }
                let domain = try setElements(
                    of: evaluate(
                        right, environment: constantValues,
                        operators: definitionOperators()
                    ),
                    context: "initial domain of '\(name)'"
                )
                guard domain.count == 1 else {
                    throw semanticError(
                        "Init leaves '\(name)' nondeterministic over "
                            + "\(domain.count) values; multiple initial "
                            + "states are not supported yet",
                        line: conjunct.line
                    )
                }
                assigned[name] = domain[0]
            case .literal(.bool(true)):
                continue
            default:
                if containsPrime(conjunct) {
                    throw semanticError(
                        "Init must not mention primed variables",
                        line: conjunct.line
                    )
                }
                guards.append(conjunct)
            }
        }
        var progress = true
        while progress {
            progress = false
            pending = try pending.filter { (assignment) throws(TLAError) in
                var calls: Set<String> = []
                var identifiers: Set<String> = []
                collectNames(
                    in: assignment.value, calls: &calls,
                    identifiers: &identifiers
                )
                let unassigned = identifiers.intersection(variableNames)
                    .subtracting(assigned.keys)
                guard unassigned.isEmpty else { return true }
                var environment = constantValues
                for (name, value) in assigned { environment[name] = value }
                let value = try evaluate(
                    assignment.value, environment: environment,
                    operators: definitionOperators()
                )
                if let existing = assigned[assignment.name],
                   !valuesEqual(existing, value) {
                    throw semanticError(
                        "Init assigns '\(assignment.name)' both "
                            + "\(existing) and \(value)",
                        line: assignment.value.line
                    )
                }
                assigned[assignment.name] = value
                progress = true
                return false
            }
        }
        let missing = module.variables.filter { assigned[$0] == nil }
        guard missing.isEmpty else {
            throw semanticError(
                "Init does not determine an initial value for "
                    + missing.joined(separator: ", ")
                    + " (unconstrained or circular initial values are "
                    + "not supported yet)"
            )
        }
        var environment = constantValues
        for (name, value) in assigned { environment[name] = value }
        for guardExpression in guards {
            let value = try evaluate(
                guardExpression, environment: environment,
                operators: definitionOperators()
            )
            guard value == .bool(true) else {
                throw semanticError(
                    "no initial state satisfies Init", line: guardExpression.line
                )
            }
        }
        return module.variables.map { assigned[$0]! }
    }

    // MARK: Actions

    func extractActions(_ nextExpr: Expr) throws(TLAError) -> [AnalyzedAction] {
        let disjuncts = try nextDisjuncts(nextExpr)
        var actions: [AnalyzedAction] = []
        for (index, disjunct) in disjuncts.enumerated() {
            actions += try extractAction(
                disjunct, binders: [],
                inlineName: disjuncts.count == 1 ? "Next" : "Next\(index + 1)"
            )
        }
        return actions
    }

    /// The finite domain a `\E` binder ranges over. A domain may
    /// depend on earlier binders (`\E seat \in Seats : \E fork \in
    /// {Left(seat), Right(seat)} : ...`, the philosophers shape):
    /// the parameter then ranges over the union of its domains and
    /// a membership guard restores the exact domain for each
    /// combination of the earlier binders.
    func binderDomain(
        _ binder: TLABinder,
        earlier: [(name: String, domain: [Value], domainGuard: Expr?)]
    ) throws(TLAError) -> (domain: [Value], domainGuard: Expr?) {
        var calls: Set<String> = []
        var identifiers: Set<String> = []
        collectNames(in: binder.domain, calls: &calls, identifiers: &identifiers)
        let stateDependent = identifiers.intersection(variableNames)
        guard stateDependent.isEmpty else {
            throw semanticError(
                "the domain of '\(binder.name)' depends on state "
                    + "(\(stateDependent.sorted().joined(separator: ", "))); "
                    + "state-dependent action domains are not supported yet",
                line: binder.domain.line
            )
        }
        let earlierNames = Set(earlier.map(\.name))
        guard !identifiers.intersection(earlierNames).isEmpty else {
            do {
                return (try setElements(
                    of: evaluate(
                        binder.domain, environment: constantValues,
                        operators: definitionOperators()
                    ),
                    context: "domain of '\(binder.name)'"
                ), nil)
            } catch {
                let constantNames = identifiers.intersection(module.constants)
                guard !constantNames.isEmpty, config == nil else { throw error }
                throw semanticError(
                    "the domain of '\(binder.name)' depends on constant(s) "
                        + constantNames.sorted().joined(separator: ", ")
                        + ", which need a .cfg assignment "
                        + "(CONSTANTS \(constantNames.sorted()[0]) = {...})",
                    line: binder.domain.line
                )
            }
        }
        var combinations: [[(name: String, value: Value)]] = [[]]
        for earlierBinder in earlier {
            combinations = combinations.flatMap { combination in
                earlierBinder.domain.map {
                    combination + [(name: earlierBinder.name, value: $0)]
                }
            }
            guard combinations.count <= 1_000_000 else {
                throw semanticError(
                    "the domain of '\(binder.name)' depends on earlier "
                        + "binders with over 1,000,000 combinations",
                    line: binder.domain.line
                )
            }
        }
        var domain: [Value] = []
        var seen: Set<Value> = []
        for combination in combinations {
            var environment = constantValues
            for entry in combination {
                environment[entry.name] = entry.value
            }
            let elements = try setElements(
                of: evaluate(
                    binder.domain, environment: environment,
                    operators: definitionOperators()
                ),
                context: "domain of '\(binder.name)'"
            )
            for element in elements where seen.insert(element).inserted {
                domain.append(element)
            }
        }
        let domainGuard = Expr(
            .binary(
                .membership,
                Expr(.identifier(binder.name), line: binder.domain.line),
                binder.domain
            ),
            line: binder.domain.line
        )
        return (domain, domainGuard)
    }

    /// The disjuncts of Next, preserving action references so traces
    /// name the action (`increment`, not `Next`). A definition that
    /// expands to a disjunction is split; anything else is one
    /// disjunct as written.
    func nextDisjuncts(_ expression: Expr) throws(TLAError) -> [Expr] {
        let expanded = try expanded(expression)
        if case .binary(.or, let left, let right) = expanded.kind {
            return try nextDisjuncts(left) + nextDisjuncts(right)
        }
        // Next == increment: follow the reference so the action
        // keeps its own name. An action definition whose body is a
        // conjunction is not followed; it is the disjunct.
        if case .identifier(let name) = expression.kind,
           let definition = definitions[name] {
            switch definition.body.kind {
            case .identifier, .functionCall, .quantified, .letIn:
                return try nextDisjuncts(definition.body)
            default:
                break
            }
        }
        return [expression]
    }

    func extractAction(
        _ expression: Expr,
        binders: [(name: String, domain: [Value], domainGuard: Expr?)],
        inlineName: String
    ) throws(TLAError) -> [AnalyzedAction] {
        // A named action keeps its name for traces and fairness;
        // expanding it first would lose it.
        if case .identifier(let name) = expression.kind,
           let definition = definitions[name] {
            return [try makeAction(
                name: name, body: definition.body,
                binders: binders, line: expression.line
            )]
        }
        if case .functionCall(let name, _) = expression.kind,
           definitions[name] != nil {
            return [try makeAction(
                name: name, body: try expanded(expression),
                binders: binders, line: expression.line,
                alreadyExpanded: true
            )]
        }
        let expanded = try expanded(expression)
        switch expanded.kind {
        case .quantified(false, let quantifiedBinders, let body):
            var allBinders = binders
            for binder in quantifiedBinders {
                guard !variableNames.contains(binder.name),
                      !module.constants.contains(binder.name),
                      definitions[binder.name] == nil else {
                    throw semanticError(
                        "binder '\(binder.name)' shadows a declared name; "
                            + "rename the binder",
                        line: binder.domain.line
                    )
                }
                let resolved = try binderDomain(binder, earlier: allBinders)
                allBinders.append((binder.name, resolved.domain, resolved.domainGuard))
            }
            return try extractAction(
                body, binders: allBinders, inlineName: inlineName
            )
        case .identifier(let name) where definitions[name] != nil:
            return [try makeAction(
                name: name, body: definitions[name]!.body,
                binders: binders, line: expanded.line
            )]
        case .functionCall(let name, _) where definitions[name] != nil:
            // expanded() already substituted the call arguments.
            return [try makeAction(
                name: name, body: expanded, binders: binders,
                line: expanded.line, alreadyExpanded: true
            )]
        case .binary(.or, _, _):
            // A disjunction under Next's binders distributes over
            // them: `\E seat \in Seats : Hunger(seat) \/ Eat(seat)`
            // is two actions, each quantified over seat. This also
            // lets a later binder's domain depend on an earlier one
            // (`\E fork \in {Left(seat), Right(seat)} : Pick(...)`).
            var actions: [AnalyzedAction] = []
            for (index, disjunct) in try flatten(expanded, operator: .or)
                .enumerated() {
                actions += try extractAction(
                    disjunct, binders: binders,
                    inlineName: "\(inlineName)_\(index + 1)"
                )
            }
            return actions
        default:
            return [try makeAction(
                name: inlineName, body: expanded, binders: binders,
                line: expanded.line, alreadyExpanded: true
            )]
        }
    }

    func makeAction(
        name: String,
        body: Expr,
        binders: [(name: String, domain: [Value], domainGuard: Expr?)],
        line: Int,
        alreadyExpanded: Bool = false
    ) throws(TLAError) -> AnalyzedAction {
        let combinations = binders.reduce(1) { $0 * $1.domain.count }
        guard combinations <= 1_000_000 else {
            throw semanticError(
                "action '\(name)' has \(combinations) argument "
                    + "combinations, over the 1,000,000 cap",
                line: line
            )
        }
        var paths = try extractPaths(body)
        // A binder whose domain depends on an earlier binder ranges
        // over the union of its domains here; the membership guard
        // restores the exact dependent domain per combination.
        let domainGuards = binders.compactMap(\.domainGuard)
        if !domainGuards.isEmpty {
            for index in paths.indices {
                paths[index].guards = domainGuards + paths[index].guards
            }
        }
        return AnalyzedAction(
            name: name,
            parameters: binders.map { binder in
                var parameter = AnalyzedParameter(
                    label: nil, name: binder.name, type: .int, line: line
                )
                parameter.domainOverride = binder.domain
                return parameter
            },
            paths: paths,
            line: line
        )
    }

    struct PathBuilder {
        var guards: [Expr] = []
        var assignments: [String: Expr] = [:]
        var unchanged: Set<String> = []
    }

    func extractPaths(_ body: Expr) throws(TLAError) -> [ActionPath] {
        var builders: [PathBuilder] = []
        for disjunct in try flatten(body, operator: .or) {
            builders += try processConjuncts(
                try flatten(disjunct, operator: .and), into: [PathBuilder()]
            )
        }
        guard builders.count <= 1024 else {
            throw semanticError(
                "an action expands to \(builders.count) paths, over the cap",
                line: body.line
            )
        }
        return try builders.map { (builder) throws(TLAError) in
            let unconstrained = module.variables.filter {
                builder.assignments[$0] == nil
                    && !builder.unchanged.contains($0)
            }
            guard unconstrained.isEmpty else {
                throw semanticError(
                    "an action does not constrain "
                        + unconstrained.map { "\($0)'" }.joined(separator: ", ")
                        + "; add an assignment or UNCHANGED (an "
                        + "unconstrained next value cannot be enumerated)",
                    line: body.line
                )
            }
            let conflicting = builder.unchanged.filter {
                builder.assignments[$0] != nil
            }
            guard conflicting.isEmpty else {
                throw semanticError(
                    "an action both assigns and leaves UNCHANGED "
                        + conflicting.sorted().joined(separator: ", "),
                    line: body.line
                )
            }
            var path = ActionPath()
            path.guards = builder.guards
            path.assignments = module.variables.compactMap { name in
                builder.assignments[name].map { (name: name, value: $0) }
            }
            return path
        }
    }

    func processConjuncts(
        _ conjuncts: [Expr], into builders: [PathBuilder]
    ) throws(TLAError) -> [PathBuilder] {
        var builders = builders
        for conjunct in conjuncts {
            builders = try processConjunct(conjunct, into: builders)
            guard builders.count <= 1024 else {
                throw semanticError(
                    "an action expands to too many paths", line: conjunct.line
                )
            }
        }
        return builders
    }

    func processConjunct(
        _ conjunct: Expr, into builders: [PathBuilder]
    ) throws(TLAError) -> [PathBuilder] {
        let expanded = try expanded(conjunct)
        switch expanded.kind {
        case .binary(.and, _, _):
            return try processConjuncts(
                try flatten(expanded, operator: .and), into: builders
            )
        case .binary(.or, _, _):
            var result: [PathBuilder] = []
            for disjunct in try flatten(expanded, operator: .or) {
                result += try processConjuncts(
                    try flatten(disjunct, operator: .and), into: builders
                )
            }
            return result
        case .quantified(false, let binders, let body):
            var result: [PathBuilder] = []
            for combination in try binderCombinations(
                binders, environment: constantValues,
                operators: definitionOperators(), depth: 0
            ) {
                let assignments = combination.map {
                    (name: $0.name, value: Expr(.literal($0.value), line: conjunct.line))
                }
                result += try processConjuncts(
                    try flatten(
                        substituting(body, assignments: assignments),
                        operator: .and
                    ),
                    into: builders
                )
            }
            return result
        case .conditional(let condition, let thenExpr, let elseExpr):
            let thenBuilders = try processConjuncts(
                [condition] + flatten(thenExpr, operator: .and),
                into: builders
            )
            let elseBuilders = try processConjuncts(
                [negated(condition)] + flatten(elseExpr, operator: .and),
                into: builders
            )
            return thenBuilders + elseBuilders
        case .unchanged(let inner):
            let names = try unchangedNames(inner, line: conjunct.line)
            return builders.map { builder in
                var builder = builder
                builder.unchanged.formUnion(names)
                return builder
            }
        case .binary(.equal, let left, let right):
            if let assignment = primedAssignment(left: left, right: right) {
                return try addingAssignment(assignment, to: builders, line: conjunct.line)
            }
            if let assignment = primedAssignment(left: right, right: left) {
                return try addingAssignment(assignment, to: builders, line: conjunct.line)
            }
            if containsPrime(expanded) {
                throw relationalError(conjunct)
            }
            return addingGuard(expanded, to: builders)
        case .literal(.bool(true)):
            return builders
        default:
            if containsPrime(expanded) || containsTemporal(expanded) {
                throw relationalError(conjunct)
            }
            return addingGuard(expanded, to: builders)
        }
    }

    func relationalError(_ conjunct: Expr) -> TLAError {
        semanticError(
            "this Next conjunct is not a guard, a primed equality, or "
                + "UNCHANGED, so successors cannot be constructed from "
                + "it; write the action in that shape",
            line: conjunct.line
        )
    }

    func primedAssignment(
        left: Expr, right: Expr
    ) -> [(name: String, value: Expr)]? {
        guard case .prime(let primed) = left.kind,
              !containsPrime(right) else { return nil }
        if case .identifier(let name) = primed.kind,
           variableNames.contains(name) {
            return [(name, right)]
        }
        if case .arrayLiteral(let primedElements) = primed.kind,
           case .arrayLiteral(let values) = right.kind,
           primedElements.count == values.count {
            var assignments: [(name: String, value: Expr)] = []
            for (element, value) in zip(primedElements, values) {
                guard case .identifier(let name) = element.kind,
                      variableNames.contains(name),
                      !containsPrime(value) else { return nil }
                assignments.append((name, value))
            }
            return assignments
        }
        return nil
    }

    func addingAssignment(
        _ assignments: [(name: String, value: Expr)],
        to builders: [PathBuilder],
        line: Int
    ) throws(TLAError) -> [PathBuilder] {
        try builders.map { (builder) throws(TLAError) in
            var builder = builder
            for assignment in assignments {
                if let existing = builder.assignments[assignment.name],
                   existing != assignment.value {
                    throw semanticError(
                        "an action assigns '\(assignment.name)' twice "
                            + "with different values",
                        line: line
                    )
                }
                builder.assignments[assignment.name] = assignment.value
            }
            return builder
        }
    }

    func addingGuard(
        _ guardExpression: Expr, to builders: [PathBuilder]
    ) -> [PathBuilder] {
        builders.map { builder in
            var builder = builder
            builder.guards.append(guardExpression)
            return builder
        }
    }

    func unchangedNames(_ expression: Expr, line: Int) throws(TLAError) -> [String] {
        let expanded = try expanded(expression)
        switch expanded.kind {
        case .identifier(let name) where variableNames.contains(name):
            return [name]
        case .arrayLiteral(let elements):
            return try elements.map { (element) throws(TLAError) in
                guard case .identifier(let name) = element.kind,
                      variableNames.contains(name) else {
                    throw semanticError(
                        "UNCHANGED must list variables", line: line
                    )
                }
                return name
            }
        default:
            throw semanticError("UNCHANGED must list variables", line: line)
        }
    }

    mutating func applyFairness(
        to actions: inout [AnalyzedAction]
    ) throws(TLAError) {
        for entry in fairness {
            var matched = false
            for index in actions.indices
            where actions[index].name == entry.actionName {
                matched = true
                if !entry.binders.isEmpty {
                    // \A amount \in D : WF_vars(deposit(amount)) must
                    // quantify over exactly the action's domains.
                    guard entry.binders.count == actions[index].parameters.count
                    else {
                        throw semanticError(
                            "fairness for '\(entry.actionName)' quantifies "
                                + "over \(entry.binders.count) binder(s) but "
                                + "the action takes "
                                + "\(actions[index].parameters.count) argument(s)"
                        )
                    }
                    var earlier: [(
                        name: String, domain: [Value], domainGuard: Expr?
                    )] = []
                    for (binder, parameter) in zip(
                        entry.binders, actions[index].parameters
                    ) {
                        let domain = try binderDomain(
                            binder, earlier: earlier
                        ).domain
                        earlier.append((binder.name, domain, nil))
                        guard Set(domain) == Set(parameter.domain) else {
                            throw semanticError(
                                "fairness for '\(entry.actionName)' ranges "
                                    + "over a different domain than the action"
                            )
                        }
                    }
                }
                actions[index].fairness = entry.isStrong ? .strong : .weak
            }
            guard matched else {
                throw semanticError(
                    "fairness names '\(entry.actionName)', which is not "
                        + "an action in Next"
                )
            }
        }
    }

    // MARK: Properties, invariants, inference

    enum ClassifiedProperty {
        case temporal(kind: TemporalKind, predicate: Expr, target: Expr?)
        case actionProperty(predicate: Expr)
        case invariant(predicate: Expr)
        case fairness(isStrong: Bool, actionName: String, binders: [TLABinder])
    }

    func classifyProperty(
        name: String, body: Expr
    ) throws(TLAError) -> ClassifiedProperty {
        let expanded = try expanded(body)
        switch expanded.kind {
        case .eventually(let inner):
            if case .always(let predicate) = inner.kind {
                return .temporal(
                    kind: .eventuallyAlways, predicate: predicate, target: nil
                )
            }
            return .temporal(kind: .eventually, predicate: inner, target: nil)
        case .always(let inner):
            if case .eventually(let predicate) = inner.kind {
                return .temporal(
                    kind: .alwaysEventually, predicate: predicate, target: nil
                )
            }
            return .invariant(predicate: inner)
        case .leadsTo(let predicate, let target):
            return .temporal(
                kind: .leadsTo, predicate: predicate, target: target
            )
        case .actionBox(let action, let subscriptExpression, true):
            try validateSubscript(subscriptExpression, line: body.line)
            return .actionProperty(predicate: action)
        case .fairness(let isStrong, let subscriptExpression, let action):
            try validateSubscript(subscriptExpression, line: body.line)
            return .fairness(
                isStrong: isStrong,
                actionName: try fairnessActionName(action), binders: []
            )
        case .quantified(true, let binders, let inner):
            if case .fairness(let isStrong, let subscriptExpression, let action)
                = inner.kind {
                try validateSubscript(subscriptExpression, line: body.line)
                return .fairness(
                    isStrong: isStrong,
                    actionName: try fairnessActionName(action),
                    binders: binders
                )
            }
            throw semanticError(
                "PROPERTY '\(name)' is not a temporal formula this "
                    + "checker supports (<>P, []<>P, <>[]P, P ~> Q, "
                    + "[][A]_vars, fairness)",
                line: body.line
            )
        default:
            if containsPrime(expanded) {
                // A step predicate named as a PROPERTY: [][P]_vars
                // without the box, as our generator emits for
                // @always under a PROPERTY comment hint.
                return .actionProperty(predicate: expanded)
            }
            if containsTemporal(expanded) {
                throw semanticError(
                    "PROPERTY '\(name)' is not a temporal formula this "
                        + "checker supports (<>P, []<>P, <>[]P, P ~> Q, "
                        + "[][A]_vars, fairness)",
                    line: body.line
                )
            }
            // PROPERTY P for a state predicate P means []P in TLC.
            return .invariant(predicate: expanded)
        }
    }

    /// A step predicate as the checker reads it: plain names are the
    /// after state, `before.<variable>` is the before state. TLA+
    /// spells the after state primed and the before state plain.
    func stepPredicate(_ expression: Expr, bound: Set<String> = []) -> Expr {
        switch expression.kind {
        case .prime(let inner):
            if case .identifier(let name) = inner.kind,
               variableNames.contains(name), !bound.contains(name) {
                return Expr(.identifier(name), line: expression.line)
            }
            return stepPredicate(inner, bound: bound)
        case .identifier(let name)
        where variableNames.contains(name) && !bound.contains(name):
            return Expr(.identifier("before.\(name)"), line: expression.line)
        case .quantified(let isUniversal, let binders, let body):
            return Expr(.quantified(
                isUniversal: isUniversal,
                binders: binders.map {
                    TLABinder(
                        name: $0.name,
                        domain: stepPredicate($0.domain, bound: bound)
                    )
                },
                body: stepPredicate(body, bound: bound.union(binders.map(\.name)))
            ), line: expression.line)
        case .setBuilder(let element, let binders, let predicate):
            let inner = bound.union(binders.map(\.name))
            return Expr(.setBuilder(
                element: stepPredicate(element, bound: inner),
                binders: binders.map {
                    TLABinder(
                        name: $0.name,
                        domain: stepPredicate($0.domain, bound: bound)
                    )
                },
                predicate: predicate.map { stepPredicate($0, bound: inner) }
            ), line: expression.line)
        case .functionConstructor(let binders, let body):
            return Expr(.functionConstructor(
                binders: binders.map {
                    TLABinder(
                        name: $0.name,
                        domain: stepPredicate($0.domain, bound: bound)
                    )
                },
                body: stepPredicate(body, bound: bound.union(binders.map(\.name)))
            ), line: expression.line)
        case .choose(let binder, let body):
            return Expr(.choose(
                binder: TLABinder(
                    name: binder.name,
                    domain: stepPredicate(binder.domain, bound: bound)
                ),
                body: stepPredicate(body, bound: bound.union([binder.name]))
            ), line: expression.line)
        case .letIn(let bindings, let body):
            let names = bound.union(bindings.map(\.name))
            return Expr(.letIn(
                bindings: bindings.map {
                    TLALetBinding(
                        name: $0.name, parameters: $0.parameters,
                        value: stepPredicate(
                            $0.value, bound: names.union($0.parameters)
                        )
                    )
                },
                body: stepPredicate(body, bound: names)
            ), line: expression.line)
        case .binary(let binaryOperator, let left, let right):
            return Expr(.binary(
                binaryOperator,
                stepPredicate(left, bound: bound),
                stepPredicate(right, bound: bound)
            ), line: expression.line)
        case .unary(let unaryOperator, let inner):
            return Expr(
                .unary(unaryOperator, stepPredicate(inner, bound: bound)),
                line: expression.line
            )
        case .conditional(let condition, let thenExpr, let elseExpr):
            return Expr(.conditional(
                condition: stepPredicate(condition, bound: bound),
                then: stepPredicate(thenExpr, bound: bound),
                else: stepPredicate(elseExpr, bound: bound)
            ), line: expression.line)
        case .functionCall(let name, let arguments):
            // A parameterless operator that reads state must be
            // expanded: `total'` is not an operator, and plain
            // `total` would read the after state in the checker
            // while TLA+ reads the before state.
            if arguments.isEmpty, let definition = definitions[name],
               definition.parameters.isEmpty {
                return stepPredicate(definition.body, bound: bound)
            }
            return Expr(.functionCall(
                name: name,
                arguments: arguments.map {
                    CallArgument(
                        label: $0.label,
                        value: stepPredicate($0.value, bound: bound)
                    )
                }
            ), line: expression.line)
        case .tlaIndex(let base, let key):
            return Expr(.tlaIndex(
                base: stepPredicate(base, bound: bound),
                key: stepPredicate(key, bound: bound)
            ), line: expression.line)
        case .except(let base, let updates):
            return Expr(.except(
                base: stepPredicate(base, bound: bound),
                updates: updates.map { update in
                    TLAExceptUpdate(
                        path: update.path.map { component in
                            switch component {
                            case .key(let key):
                                return .key(stepPredicate(key, bound: bound))
                            case .field:
                                return component
                            }
                        },
                        value: stepPredicate(update.value, bound: bound)
                    )
                }
            ), line: expression.line)
        default:
            return expression
        }
    }

    func invariant(named name: String) throws(TLAError) -> AnalyzedInvariant {
        guard let definition = definitions[name] else {
            throw semanticError(
                ".cfg names '\(name)', which is not defined in the module"
            )
        }
        guard definition.parameters.isEmpty else {
            throw semanticError(
                "'\(name)' takes parameters and cannot be an invariant",
                line: definition.line
            )
        }
        guard !containsPrime(definition.body),
              !containsTemporal(definition.body) else {
            throw semanticError(
                "invariant '\(name)' mentions primed variables or "
                    + "temporal operators",
                line: definition.line
            )
        }
        return AnalyzedInvariant(
            name: name, expression: definition.body, line: definition.line
        )
    }

    func inferChecks(
        initialValues: [Value],
        actions: [AnalyzedAction],
        addProperty: (String, Expr) throws(TLAError) -> Void,
        constraints: inout [String],
        actionConstraints: inout [String]
    ) throws(TLAError) -> (
        invariants: [AnalyzedInvariant],
        replacedOperators: [String: AnalyzedOperator]
    ) {
        var invariants: [AnalyzedInvariant] = []
        var replacedOperators: [String: AnalyzedOperator] = [:]
        let actionNames = Set(actions.map(\.name))
        let hinted = Dictionary(
            module.hints.map { ($0.name, $0.kind) },
            uniquingKeysWith: { first, _ in first }
        )
        // Names referenced by another definition are helpers or
        // predicates, not obligations of their own.
        var referenced: Set<String> = []
        for definition in module.definitions {
            var calls: Set<String> = []
            var identifiers: Set<String> = []
            collectNames(
                in: definition.body, calls: &calls, identifiers: &identifiers
            )
            referenced.formUnion(calls.union(identifiers).subtracting([definition.name]))
        }
        var environment = constantValues
        for (name, value) in zip(module.variables, initialValues) {
            environment[name] = value
        }
        for definition in module.definitions {
            let name = definition.name
            if name == initName || name == nextName || name == specName
                || name == "vars" || actionNames.contains(name) {
                continue
            }
            if let hint = hinted[name] {
                switch hint {
                case "PROPERTY":
                    try addProperty(name, definition.body)
                case "CONSTRAINT":
                    constraints.append(name)
                case "ACTION_CONSTRAINT":
                    var analyzed = AnalyzedOperator(
                        name: name, kind: .actionConstraint, parameters: [],
                        returnType: .int,
                        expression: stepPredicate(definition.body),
                        line: definition.line
                    )
                    analyzed.beforeParameterName = "before"
                    replacedOperators[name] = analyzed
                    actionConstraints.append(name)
                default:
                    break
                }
                continue
            }
            guard definition.parameters.isEmpty else { continue }
            if containsTemporal(definition.body) {
                try addProperty(name, definition.body)
                continue
            }
            guard !containsPrime(definition.body),
                  !referenced.contains(name) else { continue }
            // An unreferenced parameterless Bool definition is an
            // invariant, as `small` is in the generated counter.
            if let value = try? evaluate(
                definition.body, environment: environment,
                operators: definitionOperators()
            ), case .bool = value {
                invariants.append(AnalyzedInvariant(
                    name: name, expression: definition.body,
                    line: definition.line
                ))
            }
        }
        for (name, body) in specProperties {
            try addProperty(name, body)
        }
        return (invariants, replacedOperators)
    }
}
