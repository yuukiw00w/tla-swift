/// `@refines` resolution and checking support.
///
/// The mapping function names an abstract contract file, as in
/// tla-ts: a hand-written `.tla` module (optionally naming a
/// specification operator, with sibling `.cfg` constants loaded)
/// or a `.swift` model. The concrete model's mapped states must
/// form a behavior of the abstract specification: the mapped
/// initial state satisfies the abstract Init, every concrete step
/// either leaves the mapped state unchanged (stuttering) or is an
/// abstract Next step, abstract invariants hold in mapped states,
/// and a named `.tla` specification's fairness and temporal
/// conjuncts hold over the concrete graph. A `.swift` abstract
/// model is checked on its own first and then refined against as
/// a reachable-state graph (its temporal properties are its own,
/// as in tla-ts's `.tla.ts` targets).

/// Looks a target path up in the supplied files: exact key, then
/// without a leading `./`, then by file name.
private func lookupFile(
    _ target: String, in files: [String: String]
) -> (key: String, text: String)? {
    if let text = files[target] { return (target, text) }
    var stripped = target
    while stripped.hasPrefix("./") { stripped = String(stripped.dropFirst(2)) }
    if let text = files[stripped] { return (stripped, text) }
    let base = lastPathComponent(of: target)
    for (key, text) in files.sorted(by: { $0.key < $1.key })
    where lastPathComponent(of: key) == base {
        return (key, text)
    }
    return nil
}

/// Sibling `.tla` modules by module name, for EXTENDS / INSTANCE
/// inside an abstract `.tla` target.
private func siblingModules(
    in files: [String: String]
) -> [String: String] {
    var modules: [String: String] = [:]
    for (key, text) in files where key.hasSuffix(".tla") {
        let base = lastPathComponent(of: key)
        modules[String(base.dropLast(".tla".count))] = text
    }
    return modules
}

/// Resolves every `@refines` mapping in the model against the
/// supplied files. `checkAbstract` also model checks a `.swift`
/// abstract target on its own (the check path; compiling only
/// needs the contract's shape).
func resolveRefinements(
    in model: inout AnalyzedModel,
    files: [String: String],
    checkAbstract: Bool,
    maxStates: Int,
    stack: Set<String> = []
) throws(TLAError) {
    for index in model.refinements.indices {
        let refinement = model.refinements[index]
        guard let found = lookupFile(refinement.target, in: files) else {
            throw TLAError.semantic(
                line: refinement.line,
                message: "@refines can't read \(refinement.target); "
                    + "supply it beside the model (the CLI reads the "
                    + "files beside the model file, the API takes "
                    + "them as `files:`)"
            )
        }
        guard !stack.contains(found.key) else {
            throw TLAError.semantic(
                line: refinement.line,
                message: "@refines forms a cycle involving "
                    + refinement.target
            )
        }
        let abstract: ResolvedRefinement
        if found.key.hasSuffix(".tla") {
            abstract = try resolveTLARefinement(
                refinement, source: found.text, files: files)
        } else if found.key.hasSuffix(".swift") {
            abstract = try resolveSwiftRefinement(
                refinement, source: found.text, fileName: found.key,
                files: files, checkAbstract: checkAbstract,
                maxStates: maxStates, stack: stack.union([found.key]))
        } else {
            throw TLAError.semantic(
                line: refinement.line,
                message: "@refines target \(refinement.target) must be "
                    + "a .tla or .swift file"
            )
        }
        // The mapping must name exactly the abstract variables.
        let mapped = refinement.fields.map(\.name)
        let missing = abstract.variables.filter { !mapped.contains($0) }
        let extra = mapped.filter { !abstract.variables.contains($0) }
        guard missing.isEmpty, extra.isEmpty else {
            var problems: [String] = []
            if !missing.isEmpty {
                problems.append(
                    "missing \(missing.joined(separator: ", "))")
            }
            if !extra.isEmpty {
                problems.append(
                    "unknown field \(extra.joined(separator: ", "))")
            }
            throw TLAError.semantic(
                line: refinement.line,
                message: "@refines function '\(refinement.name)' must "
                    + "return a mapping with one field per abstract "
                    + "variable (\(abstract.variables.joined(separator: ", "))); "
                    + problems.joined(separator: "; ")
            )
        }
        model.refinements[index].abstract = abstract
    }
}

private func resolveTLARefinement(
    _ refinement: AnalyzedRefinement,
    source: String,
    files: [String: String]
) throws(TLAError) -> ResolvedRefinement {
    var parser = try TLAParser(source: source)
    let parsed = try parser.parseModule()
    guard !parsed.variables.isEmpty else {
        throw TLAError.semantic(
            line: refinement.line,
            message: "@refines target \(refinement.target) declares "
                + "no VARIABLES to map to"
        )
    }
    // Sibling .cfg: constants and SPECIFICATION are loaded, as in
    // tla-ts; its INVARIANT / PROPERTY entries are not transferred
    // (the refinement property is the abstract specification).
    let cfgTarget = String(refinement.target.dropLast(".tla".count)) + ".cfg"
    var config = TLAConfig()
    if let cfg = lookupFile(cfgTarget, in: files) {
        config = try parseTLAConfig(source: cfg.text)
    }
    let defined = Set(parsed.definitions.map(\.name))
    let specName: String?
    if let named = refinement.specName {
        guard defined.contains(named) else {
            throw TLAError.semantic(
                line: refinement.line,
                message: "@refines target \(refinement.target) doesn't "
                    + "define \(named)"
            )
        }
        specName = named
        config.specification = named
        config.initName = nil
        config.nextName = nil
    } else if config.specification != nil,
              config.initName == nil, config.nextName == nil {
        specName = config.specification
    } else {
        // The Init / Next pair, as tla-ts reads a target with no
        // specification named.
        specName = nil
        config.specification = nil
        config.initName = config.initName ?? "Init"
        config.nextName = config.nextName ?? "Next"
        for name in [config.initName!, config.nextName!]
        where !defined.contains(name) {
            throw TLAError.semantic(
                line: refinement.line,
                message: "@refines target \(refinement.target) "
                    + "doesn't define \(name)"
            )
        }
    }
    config.invariants = []
    config.properties = []
    config.constraints = []
    config.actionConstraints = []
    config.postconditions = []
    config.view = nil
    config.symmetry = nil
    config.alias = nil
    config.possible = []
    config.reward = nil
    config.checkDeadlock = nil
    let (_, model) = try lowerTLAModule(
        source: source, config: config,
        modules: siblingModules(in: files))
    // Constants substituted in the generated INSTANCE: the .cfg
    // values, so the generated module is self-contained.
    var substitutions: [(name: String, value: Expr)] = []
    for constant in parsed.constants where constant != "Null" {
        guard let assignment = config.constants.first(
            where: { $0.name == constant }
        ) else {
            throw TLAError.semantic(
                line: refinement.line,
                message: "@refines target \(refinement.target) "
                    + "constant \(constant) has no value in its .cfg; "
                    + "assign it there so the refinement can "
                    + "substitute it"
            )
        }
        substitutions.append((name: constant, value: assignment.value))
    }
    return ResolvedRefinement(
        moduleName: parsed.name,
        variables: parsed.variables,
        initName: config.initName ?? "Init",
        nextName: config.nextName ?? "Next",
        specName: specName,
        model: model,
        isTLA: true,
        constantSubstitutions: substitutions
    )
}

private func resolveSwiftRefinement(
    _ refinement: AnalyzedRefinement,
    source: String,
    fileName: String,
    files: [String: String],
    checkAbstract: Bool,
    maxStates: Int,
    stack: Set<String>
) throws(TLAError) -> ResolvedRefinement {
    if let specName = refinement.specName, specName != "Spec" {
        throw TLAError.semantic(
            line: refinement.line,
            message: "@refines target \(refinement.target) is a Swift "
                + "model; omit the spec name or use Spec"
        )
    }
    let moduleName = moduleName(fromFileName: fileName)
    var abstract = try parseAndAnalyze(
        source: source, moduleName: moduleName)
    try resolveRefinements(
        in: &abstract, files: files, checkAbstract: checkAbstract,
        maxStates: maxStates, stack: stack)
    if checkAbstract {
        // The abstract contract must hold on its own before it
        // means anything to refine against, as in tla-ts.
        let result = try runCheck(
            model: abstract, maxStates: maxStates,
            checkDeadlock: false, options: CheckOptions())
        guard case .noViolationExhausted = result else {
            throw TLAError.semantic(
                line: refinement.line,
                message: "@refines target \(refinement.target) "
                    + "failed model checking: \(result)"
            )
        }
        // The abstract run's registers are not the concrete run's.
        TLCRuntime.shared.reset()
    }
    if let viewName = abstract.viewName {
        return try resolveViewRefinement(
            refinement, abstract: abstract, viewName: viewName,
            moduleName: moduleName, maxStates: maxStates)
    }
    guard !abstract.variables.isEmpty else {
        throw TLAError.semantic(
            line: refinement.line,
            message: "@refines target \(refinement.target) has no "
                + "state variables or @view to map to"
        )
    }
    return ResolvedRefinement(
        moduleName: moduleName,
        variables: abstract.variables.map(\.name),
        initName: "Init",
        nextName: "Next",
        specName: refinement.specName,
        model: abstract,
        isTLA: false,
        constantSubstitutions: []
    )
}

/// A `.swift` abstract model whose observable state is its
/// `@view`: explore it, and take the view record's fields as the
/// abstract variables with the explored graph as the step
/// relation, as tla-ts does for a `.tla.ts` target with `@view`.
private func resolveViewRefinement(
    _ refinement: AnalyzedRefinement,
    abstract: AnalyzedModel,
    viewName: String,
    moduleName: String,
    maxStates: Int
) throws(TLAError) -> ResolvedRefinement {
    var operators = abstract.operatorTable
    guard let view = operators[viewName] else {
        throw TLAError.semantic(
            line: refinement.line,
            message: "@refines target \(refinement.target) view "
                + "'\(viewName)' is not defined"
        )
    }
    func viewState(_ state: [Value]) throws(TLAError) -> [String: Value] {
        let value = try evaluate(
            view.expression,
            environment: environment(for: state, model: abstract),
            operators: operators,
            variables: abstract.variables.map(\.name))
        guard case .dictionary(let entries) = value,
              entries.allSatisfy({
                  if case .string = $0.key { return true }
                  return false
              })
        else {
            throw TLAError.semantic(
                line: refinement.line,
                message: "@refines target \(refinement.target)'s "
                    + "@view must return a dictionary keyed by the "
                    + "abstract variables"
            )
        }
        var record: [String: Value] = [:]
        for entry in entries {
            if case .string(let field) = entry.key {
                record[field] = entry.value
            }
        }
        return record
    }
    func constraintHolds(_ state: [Value]) -> Bool {
        for name in abstract.constraints {
            guard let predicate = operators[name],
                  let value = try? evaluate(
                      predicate.expression,
                      environment: environment(for: state, model: abstract),
                      operators: operators,
                      variables: abstract.variables.map(\.name)),
                  value == .bool(true)
            else { return false }
        }
        return true
    }
    let combinations = abstract.actions.map {
        argumentCombinations($0.parameters)
    }
    let variableIndexByName = Dictionary(
        uniqueKeysWithValues: abstract.variables.enumerated().map {
            ($0.element.name, $0.offset)
        })
    var fields: [String] = []
    var initialViewStates: [[Value]] = []
    var edges: [(before: [Value], after: [Value])] = []
    var seenEdges: Set<[Value]> = []
    var representatives: [[Value]: [Value]] = [:]
    var queue: [[Value]] = []
    func ordered(_ record: [String: Value]) -> [Value] {
        fields.map { record[$0] ?? .modelValue("Null") }
    }
    for initial in abstract.initialStates where constraintHolds(initial) {
        let record = try viewState(initial)
        if fields.isEmpty {
            fields = record.keys.sorted()
            guard !fields.isEmpty else {
                throw TLAError.semantic(
                    line: refinement.line,
                    message: "@refines target \(refinement.target)'s "
                        + "@view returned an empty dictionary with no "
                        + "fields to map to"
                )
            }
        }
        let viewValues = ordered(record)
        if representatives[viewValues] == nil {
            representatives[viewValues] = initial
            queue.append(initial)
            initialViewStates.append(viewValues)
        }
    }
    guard !fields.isEmpty else {
        throw TLAError.semantic(
            line: refinement.line,
            message: "@refines target \(refinement.target) has no "
                + "reachable states to map to"
        )
    }
    var frontier = 0
    while frontier < queue.count {
        guard representatives.count <= maxStates else {
            throw TLAError.semantic(
                line: refinement.line,
                message: "@refines target \(refinement.target) has "
                    + "more than \(maxStates) abstract states; raise "
                    + "the state bound to refine against it"
            )
        }
        let state = queue[frontier]
        frontier += 1
        let before = ordered(try viewState(state))
        var expansionEnvironment = environment(
            for: state, model: abstract)
        for (actionIndex, action) in abstract.actions.enumerated() {
            for step in successors(
                of: state, action: action, model: abstract,
                combinations: combinations[actionIndex],
                environment: &expansionEnvironment,
                operators: &operators,
                variableIndexByName: variableIndexByName,
                variableNames: abstract.variables.map(\.name)
            ) {
                guard let successor = step.state,
                      constraintHolds(successor)
                else { continue }
                // Action constraints prune abstract transitions.
                var pruned = false
                for name in abstract.actionConstraints {
                    guard let predicate = operators[name] else { continue }
                    var environment = environment(
                        for: successor, model: abstract)
                    if let parameter = predicate.beforeParameterName {
                        for (variable, value) in zip(
                            abstract.variables, state) {
                            environment["\(parameter).\(variable.name)"] = value
                        }
                    }
                    let value = try? evaluate(
                        predicate.expression, environment: &environment,
                        operators: &operators,
                        variables: abstract.variables.map(\.name))
                    if value != .bool(true) { pruned = true }
                }
                if pruned { continue }
                let after = ordered(try viewState(successor))
                let edgeKey = before + after
                if seenEdges.insert(edgeKey).inserted {
                    edges.append((before: before, after: after))
                }
                if representatives[after] == nil {
                    representatives[after] = successor
                    queue.append(successor)
                }
            }
        }
    }
    // A synthetic abstract model over the view fields: Init is
    // the explored initial view states, Next is the explored
    // graph (checked through `viewEdges`, not actions).
    var model = abstract
    model = AnalyzedModel(
        enums: [],
        variables: fields.map {
            VariableDecl(
                name: $0, annotation: nil,
                initial: Expr(.literal(.int(0)), line: 0), line: 0)
        },
        variableTypes: Dictionary(
            uniqueKeysWithValues: fields.map { ($0, ValueType.int) }),
        initialStates: initialViewStates,
        constants: [],
        constantValues: [:],
        constantTypes: [:],
        actions: [],
        invariants: [],
        temporalProperties: [],
        constraints: [],
        actionProperties: [],
        actionConstraints: [],
        operators: [],
        allOperators: []
    )
    var resolved = ResolvedRefinement(
        moduleName: moduleName,
        variables: fields,
        initName: "Init",
        nextName: "Next",
        specName: refinement.specName,
        model: model,
        isTLA: false,
        constantSubstitutions: []
    )
    resolved.viewEdges = edges
    return resolved
}

/// A mapped value in the abstract contract's representation: for a
/// `.tla` target, enum cases are the strings code generation
/// prints and `nil` is the `Null` model value.
func normalizedMappedValue(_ value: Value, isTLA: Bool) -> Value {
    guard isTLA else { return value }
    switch value {
    case .enumeration(_, let caseName, let payloads):
        if payloads.isEmpty { return .string(caseName) }
        // A payload case maps to the record it prints as.
        return .dictionary(
            [DictionaryEntry(key: .string("tag"), value: .string(caseName))]
                + payloads.enumerated().map { index, payload in
                    DictionaryEntry(
                        key: .string(payload.label ?? "arg\(index + 1)"),
                        value: normalizedMappedValue(
                            payload.value, isTLA: true))
                })
    case .optional(let wrapped):
        return wrapped.map { normalizedMappedValue($0, isTLA: true) }
            ?? .modelValue("Null")
    case .dictionary(let entries):
        return .dictionary(entries.map {
            DictionaryEntry(
                key: normalizedMappedValue($0.key, isTLA: true),
                value: normalizedMappedValue($0.value, isTLA: true))
        })
    case .array(let elements):
        return .array(elements.map { normalizedMappedValue($0, isTLA: true) })
    case .set(let elements):
        return .set(canonicalSetElements(
            elements.map { normalizedMappedValue($0, isTLA: true) }))
    default:
        return value
    }
}

/// Whether two abstract states are the same state.
func abstractStatesEqual(_ left: [Value], _ right: [Value]) -> Bool {
    left.count == right.count
        && zip(left, right).allSatisfy { valuesEqual($0, $1) }
}

/// One refinement during a check: mapped-state evaluation and
/// abstract successor generation, cached per state. Fairness
/// instances for abstract actions are keyed with an action-index
/// offset so they share the liveness graph with concrete ones.
final class RefinementContext {
    let refinement: AnalyzedRefinement
    let abstract: ResolvedRefinement
    let instanceOffset: Int
    private let concreteOperators: OperatorTable
    private let concreteVariableNames: [String]
    private let abstractOperators: OperatorTable
    private let abstractCombinations: [[[Value]]]
    private let abstractVariableIndex: [String: Int]
    private var mappedCache: [[Value]: [Value]] = [:]
    private var successorCache: [[Value]: [(instance: ActionInstance, state: [Value])]] = [:]

    init(
        refinement: AnalyzedRefinement,
        abstract: ResolvedRefinement,
        instanceOffset: Int,
        model: AnalyzedModel
    ) {
        self.refinement = refinement
        self.abstract = abstract
        self.instanceOffset = instanceOffset
        concreteOperators = model.operatorTable
        concreteVariableNames = model.variables.map(\.name)
        abstractOperators = abstract.model.operatorTable
        abstractCombinations = abstract.model.actions.map {
            argumentCombinations($0.parameters)
        }
        abstractVariableIndex = Dictionary(
            uniqueKeysWithValues: abstract.model.variables.enumerated().map {
                ($0.element.name, $0.offset)
            })
    }

    /// Whether the abstract specification carries temporal
    /// properties or fairness that transfer to the concrete
    /// graph (a named `.tla` specification; a `.swift` target's
    /// temporal properties are checked on the abstract model
    /// itself, as in tla-ts).
    var hasTemporal: Bool {
        abstract.isTLA && abstract.specName != nil
            && (!abstract.model.temporalProperties.isEmpty
                || abstract.model.actions.contains { $0.fairness != nil })
    }

    var hasTemporalProperties: Bool {
        abstract.isTLA && abstract.specName != nil
            && !abstract.model.temporalProperties.isEmpty
    }

    /// The abstract state a concrete state maps to, in abstract
    /// variable order.
    func mapped(
        _ state: [Value], model: AnalyzedModel
    ) -> (state: [Value]?, crash: String?) {
        if let cached = mappedCache[state] { return (cached, nil) }
        let environment = environment(for: state, model: model)
        var byField: [String: Value] = [:]
        for field in refinement.fields {
            do throws(TLAError) {
                let value = try evaluate(
                    field.expression, environment: environment,
                    operators: concreteOperators,
                    variables: concreteVariableNames)
                if let infiniteName = infiniteSetName(in: value) {
                    return (nil, "@refines mapping '\(refinement.name)' "
                        + "field '\(field.name)' contains \(infiniteName)")
                }
                byField[field.name] = normalizedMappedValue(
                    value, isTLA: abstract.isTLA)
            } catch {
                return (nil, "@refines mapping '\(refinement.name)' "
                    + "field '\(field.name)' crashed: "
                    + crashMessage(error))
            }
        }
        let mapped = abstract.variables.map {
            byField[$0] ?? .modelValue("Null")
        }
        mappedCache[state] = mapped
        return (mapped, nil)
    }

    private func abstractEnvironment(_ state: [Value]) -> Environment {
        environment(for: state, model: abstract.model)
    }

    /// Abstract successors of a mapped state, per action instance,
    /// with abstract action constraints pruning transitions.
    func abstractSuccessors(
        of mapped: [Value]
    ) -> (steps: [(instance: ActionInstance, state: [Value])],
          crash: String?) {
        if let viewEdges = abstract.viewEdges {
            let steps = viewEdges
                .filter { abstractStatesEqual($0.before, mapped) }
                .map {
                    (instance: ActionInstance(
                        actionIndex: instanceOffset, arguments: []),
                     state: $0.after)
                }
            return (steps, nil)
        }
        if let cached = successorCache[mapped] { return (cached, nil) }
        var steps: [(instance: ActionInstance, state: [Value])] = []
        var abstractOperators = abstractOperators
        var expansionEnvironment = abstractEnvironment(mapped)
        for (actionIndex, action) in abstract.model.actions.enumerated() {
            for step in successors(
                of: mapped, action: action, model: abstract.model,
                combinations: abstractCombinations[actionIndex],
                environment: &expansionEnvironment,
                operators: &abstractOperators,
                variableIndexByName: abstractVariableIndex,
                variableNames: abstract.variables
            ) {
                if let crash = step.crash {
                    return ([], "@refines target "
                        + "\(refinement.target) action "
                        + "'\(action.name)' crashed on the mapped "
                        + "state: \(crash)")
                }
                guard let successor = step.state else { continue }
                if !actionConstraintsHold(
                    before: mapped, after: successor) {
                    continue
                }
                steps.append((
                    instance: ActionInstance(
                        actionIndex: instanceOffset + actionIndex,
                        arguments: abstractCombinations[actionIndex][
                            step.combination]),
                    state: successor))
            }
        }
        successorCache[mapped] = steps
        return (steps, nil)
    }

    private func actionConstraintsHold(
        before: [Value], after: [Value]
    ) -> Bool {
        for name in abstract.model.actionConstraints {
            guard let predicate = abstractOperators[name] else {
                continue
            }
            var environment = abstractEnvironment(after)
            var abstractOperators = abstractOperators
            if let parameter = predicate.beforeParameterName {
                for (variable, value) in zip(abstract.variables, before) {
                    environment["\(parameter).\(variable)"] = value
                }
            }
            let value = try? evaluate(
                predicate.expression, environment: &environment,
                operators: &abstractOperators,
                variables: abstract.variables)
            if value != .bool(true) { return false }
        }
        return true
    }

    /// Abstract invariants and constraints in a mapped state.
    /// Returns a violation reason, or a crash message.
    func checkState(
        _ mapped: [Value], initial: Bool
    ) -> (violation: String?, crash: String?) {
        var environment = abstractEnvironment(mapped)
        var abstractOperators = abstractOperators
        for invariant in abstract.model.invariants
        where initial || !invariant.initialOnly {
            do throws(TLAError) {
                let value = try evaluate(
                    invariant.expression, environment: &environment,
                    operators: &abstractOperators,
                    variables: abstract.variables)
                guard case .bool(let holds) = value else {
                    return (nil, "abstract invariant "
                        + "'\(invariant.name)' did not evaluate to Bool")
                }
                if !holds {
                    return ("abstract invariant '\(invariant.name)' "
                        + "does not hold in the mapped state", nil)
                }
            } catch {
                return (nil, "abstract invariant '\(invariant.name)' "
                    + "crashed: \(crashMessage(error))")
            }
        }
        for name in abstract.model.constraints {
            guard let predicate = abstractOperators[name] else { continue }
            do throws(TLAError) {
                let value = try evaluate(
                    predicate.expression, environment: &environment,
                    operators: &abstractOperators,
                    variables: abstract.variables)
                if value != .bool(true) {
                    return ("the mapped state is outside the abstract "
                        + "constraint '\(name)'", nil)
                }
            } catch {
                return (nil, "abstract constraint '\(name)' crashed: "
                    + crashMessage(error))
            }
        }
        return (nil, nil)
    }

    /// The mapped initial state must be an abstract initial state.
    func checkInitial(
        _ mapped: [Value]
    ) -> (violation: String?, crash: String?) {
        let stateCheck = checkState(mapped, initial: true)
        if stateCheck.violation != nil || stateCheck.crash != nil {
            return stateCheck
        }
        guard abstract.model.initialStates.contains(where: {
            abstractStatesEqual($0, mapped)
        }) else {
            return ("the mapped initial state does not satisfy the "
                + "abstract Init of \(refinement.target)", nil)
        }
        return (nil, nil)
    }

    /// A concrete step, mapped: stuttering, or an abstract Next
    /// step, with abstract action properties holding on it.
    func checkStep(
        before: [Value], after: [Value]
    ) -> (violation: String?, crash: String?) {
        let stateCheck = checkState(after, initial: false)
        if stateCheck.violation != nil || stateCheck.crash != nil {
            return stateCheck
        }
        if abstractStatesEqual(before, after) { return (nil, nil) }
        let successors = abstractSuccessors(of: before)
        if let crash = successors.crash { return (nil, crash) }
        guard successors.steps.contains(where: {
            abstractStatesEqual($0.state, after)
        }) else {
            return ("the mapped step is not a step of the abstract "
                + "Next of \(refinement.target)", nil)
        }
        for name in abstract.model.actionProperties {
            guard let predicate = abstractOperators[name] else {
                continue
            }
            var environment = abstractEnvironment(after)
            var abstractOperators = abstractOperators
            if let parameter = predicate.beforeParameterName {
                for (variable, value) in zip(abstract.variables, before) {
                    environment["\(parameter).\(variable)"] = value
                }
            }
            do throws(TLAError) {
                let value = try evaluate(
                    predicate.expression, environment: &environment,
                    operators: &abstractOperators,
                    variables: abstract.variables)
                if value != .bool(true) {
                    return ("abstract action property '\(name)' does "
                        + "not hold on the mapped step", nil)
                }
            } catch {
                return (nil, "abstract action property '\(name)' "
                    + "crashed: \(crashMessage(error))")
            }
        }
        return (nil, nil)
    }

    /// Abstract fair instances enabled in a mapped state (a
    /// variable-changing abstract step exists), with their
    /// fairness, for the liveness graph.
    func enabledFairInstances(
        in mapped: [Value]
    ) -> (instances: [ActionInstance: Fairness], crash: String?) {
        guard hasTemporal else { return ([:], nil) }
        let successors = abstractSuccessors(of: mapped)
        if let crash = successors.crash { return ([:], crash) }
        var instances: [ActionInstance: Fairness] = [:]
        for step in successors.steps
        where !abstractStatesEqual(step.state, mapped) {
            let actionIndex = step.instance.actionIndex - instanceOffset
            if abstract.model.actions.indices.contains(actionIndex),
               let fairness = abstract.model.actions[actionIndex].fairness {
                instances[step.instance] = fairness
            }
        }
        return (instances, nil)
    }

    /// Abstract fair instances a mapped step takes.
    func takenFairInstances(
        before: [Value], after: [Value]
    ) -> Set<ActionInstance> {
        guard hasTemporal, !abstractStatesEqual(before, after)
        else { return [] }
        let successors = abstractSuccessors(of: before)
        var taken: Set<ActionInstance> = []
        for step in successors.steps
        where abstractStatesEqual(step.state, after) {
            let actionIndex = step.instance.actionIndex - instanceOffset
            if abstract.model.actions.indices.contains(actionIndex),
               abstract.model.actions[actionIndex].fairness != nil {
                taken.insert(step.instance)
            }
        }
        return taken
    }

    /// An abstract temporal predicate's values over mapped states.
    func predicateValues(
        named name: String, mappedStates: [[Value]]
    ) -> (values: [Bool]?, crash: String?) {
        guard let predicate = abstractOperators[name] else {
            return (nil, "unknown abstract predicate '\(name)'")
        }
        var values: [Bool] = []
        for mapped in mappedStates {
            do throws(TLAError) {
                let value = try evaluate(
                    predicate.expression,
                    environment: abstractEnvironment(mapped),
                    operators: abstractOperators,
                    variables: abstract.variables)
                guard case .bool(let holds) = value else {
                    return (nil, "abstract predicate '\(name)' did "
                        + "not evaluate to Bool")
                }
                values.append(holds)
            } catch {
                return (nil, "abstract predicate '\(name)' crashed: "
                    + crashMessage(error))
            }
        }
        return (values, nil)
    }
}

/// Refinement contexts for a model, with fairness instance
/// offsets clear of the concrete action indices.
func refinementContexts(
    for model: AnalyzedModel
) -> [RefinementContext] {
    model.refinements.enumerated().compactMap { index, refinement in
        guard let abstract = refinement.abstract else { return nil }
        return RefinementContext(
            refinement: refinement, abstract: abstract,
            instanceOffset: 10_000 + index * 1_000, model: model)
    }
}
