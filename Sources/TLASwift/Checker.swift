/// One action instance: an action with specific argument values.
/// Fairness is per instance, as tla-ts prints it
/// (`\\A amount \\in -3..3 : WF_vars(deposit(amount))`).
struct ActionInstance: Equatable, Hashable, Sendable {
    let actionIndex: Int
    let arguments: [Value]
}

/// One edge of the explored state graph.
struct GraphEdge: Equatable, Sendable {
    let to: Int
    let instance: ActionInstance
    let call: String
}

/// The explored state graph, with everything liveness checking needs:
/// edges, the fair action instances enabled (with a variable-changing
/// step) in each state, and whether any action is enabled at all.
struct StateGraph {
    var states: [[Value]] = []
    var depths: [Int] = []
    var parents: [Int?] = []
    var parentCalls: [String?] = []
    var edges: [[GraphEdge]] = []
    /// Nil for states with no enabled fair instance (the common
    /// case in a safety-only search), so no set is allocated.
    var enabledFairInstances: [Set<ActionInstance>?] = []
    var hasEnabledAction: [Bool] = []
    var fairnessByInstance: [ActionInstance: Fairness] = [:]

    func traceSteps(
        to nodeIndex: Int, model: AnalyzedModel
    ) -> [TraceStep] {
        var steps: [TraceStep] = []
        var current: Int? = nodeIndex
        while let index = current {
            steps.append(TraceStep(
                action: parentCalls[index],
                state: displayState(states[index], model: model)
            ))
            current = parents[index]
        }
        return steps.reversed()
    }

    func traceStep(
        nodeIndex: Int, action: String?, model: AnalyzedModel
    ) -> TraceStep {
        TraceStep(
            action: action,
            state: displayState(states[nodeIndex], model: model)
        )
    }
}

/// A state as shown in a trace: the variables, unless a `.cfg
/// ALIAS` record replaces them with its fields (TLC semantics).
/// A non-record alias is ignored; an alias that fails to evaluate
/// leaves the state and adds `_ALIASEvalError`. A `_format` field
/// formats the other fields with `%s` placeholders.
func displayState(
    _ state: [Value], model: AnalyzedModel
) -> [VariableValue] {
    let plain = zip(model.variables, state).map {
        VariableValue(name: $0.name, value: $1)
    }
    guard let alias = model.aliasExpression else { return plain }
    var environment = model.constantValues
    for (variable, value) in zip(model.variables, state) {
        environment[variable.name] = value
    }
    do {
        let value = try evaluate(
            alias, environment: environment,
            operators: model.operatorsByName,
            variables: model.variables.map(\.name)
        )
        guard case .dictionary(let entries) = value,
              entries.allSatisfy({
                  if case .string = $0.key { return true }
                  return false
              }) else { return plain }
        if let format = entries.first(where: {
            $0.key == .string("_format")
        }), case .string(let template) = format.value {
            var text = template
            for entry in entries where entry.key != .string("_format") {
                if let range = text.range(of: "%s") {
                    text.replaceSubrange(
                        range, with: tlaToString(entry.value))
                }
            }
            return [VariableValue(name: "_format", value: .string(text))]
        }
        return entries.map { entry in
            guard case .string(let field) = entry.key else {
                return VariableValue(name: "\(entry.key)", value: entry.value)
            }
            return VariableValue(name: field, value: entry.value)
        }
    } catch {
        return plain + [VariableValue(
            name: "_ALIASEvalError",
            value: .string("\(error)")
        )]
    }
}

/// Breadth-first search over reachable states, building the state
/// graph. BFS order means the first safety violation or crash found
/// has a shortest counterexample trace, and those are reported before
/// deadlock or liveness, which need the whole graph.
func runCheck(
    model: AnalyzedModel, maxStates: Int, checkDeadlock: Bool
) throws(TLAError) -> CheckResult {
    TLCRuntime.shared.specVariables = model.variables.map(\.name)
    TLCRuntime.shared.specActions = model.actions.map(\.name)
    let result = try runCheckSearch(
        model: model, maxStates: maxStates, checkDeadlock: checkDeadlock
    )
    return evaluatePostconditions(model: model, result: result)
}

/// `.cfg` POSTCONDITIONs run after the search, whatever its
/// outcome, with no state: reading a variable is an evaluation
/// failure (a crash result), a false postcondition is reported only
/// when the search itself found nothing worse, and `CounterExample`
/// / registers / statistics describe the finished run. Level is 0.
private func evaluatePostconditions(
    model: AnalyzedModel, result: CheckResult
) -> CheckResult {
    let runtime = TLCRuntime.shared
    runtime.level = 0
    runtime.trace = []
    runtime.successorSeen = false
    let trace: [TraceStep]
    switch result {
    case .violated(let violation): trace = violation.trace
    case .actionViolated(let violation): trace = violation.trace
    case .temporalViolated(let violation): trace = violation.trace
    case .deadlocked(let deadlock): trace = deadlock.trace
    case .crashed(let crash): trace = crash.trace
    default: trace = []
    }
    runtime.counterExample = trace.isEmpty
        ? emptyCounterExample()
        : makeCounterExample(trace: trace)
    guard !model.postconditions.isEmpty else { return result }
    let operators = model.operatorsByName
    for name in model.postconditions {
        do throws(TLAError) {
            let value: Value
            if name == "_JsonTrace", operators[name] == nil {
                value = try evaluate(
                    Expr(.functionCall(name: "_JsonTrace", arguments: []), line: 0),
                    environment: model.constantValues,
                    operators: operators,
                    variables: model.variables.map(\.name)
                )
            } else if let predicate = operators[name] {
                value = try evaluate(
                    predicate.expression,
                    environment: model.constantValues,
                    operators: operators,
                    variables: model.variables.map(\.name)
                )
            } else {
                return .crashed(Crash(
                    message: "postcondition '\(name)' is not defined",
                    trace: trace,
                    exploredStates: result.exploredStates
                ))
            }
            guard case .bool(let holds) = value else {
                return .crashed(Crash(
                    message: "postcondition '\(name)' did not evaluate to Bool",
                    trace: trace,
                    exploredStates: result.exploredStates
                ))
            }
            if !holds {
                switch result {
                case .noViolationExhausted, .noViolationWithinBound,
                     .temporalUndecidedWithinBound:
                    return .postconditionViolated(PostconditionViolation(
                        name: name,
                        exploredStates: result.exploredStates
                    ))
                default:
                    return result
                }
            }
        } catch {
            return .crashed(Crash(
                message: "postcondition '\(name)' crashed: \(crashMessage(error))",
                trace: trace,
                exploredStates: result.exploredStates
            ))
        }
    }
    return result
}

private func runCheckSearch(
    model: AnalyzedModel, maxStates: Int, checkDeadlock: Bool
) throws(TLAError) -> CheckResult {
    // Computed once: operatorsByName builds a dictionary, and the
    // argument combinations and variable indices are fixed for the
    // whole search. Rebuilding any of them per state or per successor
    // dominated the conformance benchmarks.
    let operators = model.operatorsByName
    let combinationsByAction = model.actions.map {
        argumentCombinations($0.parameters)
    }
    let variableIndexByName = Dictionary(
        uniqueKeysWithValues: model.variables.enumerated().map {
            ($0.element.name, $0.offset)
        }
    )
    func evaluatePredicate(
        named name: String, in state: [Value]
    ) -> (holds: Bool?, crash: String?) {
        guard let predicate = operators[name] else {
            return (nil, "unknown predicate '\(name)'")
        }
        do throws(TLAError) {
            let value = try evaluate(
                predicate.expression,
                environment: environment(for: state, model: model),
                operators: operators,
                variables: model.variables.map(\.name)
            )
            guard case .bool(let holds) = value else {
                return (nil, "predicate '\(name)' did not evaluate to Bool")
            }
            return (holds, nil)
        } catch {
            return (nil, "predicate '\(name)' crashed: \(crashMessage(error))")
        }
    }

    /// The violated invariant's name, or a crash message when evaluating
    /// an invariant traps (e.g. it reads `queue[0]` of an empty queue).
    func violatedInvariant(in state: [Value]) -> (invariant: String?, crash: String?) {
        let environment = environment(for: state, model: model)
        for invariant in model.invariants {
            do throws(TLAError) {
                let value = try evaluate(
                    invariant.expression, environment: environment,
                    operators: operators,
                    variables: model.variables.map(\.name)
                )
                guard case .bool(let holds) = value else {
                    return (nil, "invariant '\(invariant.name)' did not evaluate to Bool")
                }
                if !holds {
                    return (invariant.name, nil)
                }
            } catch {
                return (nil, "invariant '\(invariant.name)' crashed: \(crashMessage(error))")
            }
        }
        return (nil, nil)
    }

    /// Whether every `@constraint` holds in a state. A state where one
    /// fails is outside the search: it is not explored, and invariants
    /// are not checked there (tla-ts: "a bug that needs count = 3 is
    /// outside the search").
    func constraintHolds(in state: [Value]) -> (holds: Bool, crash: String?) {
        for name in model.constraints {
            let result = evaluatePredicate(named: name, in: state)
            if let crash = result.crash { return (false, crash) }
            if result.holds != true { return (false, nil) }
        }
        return (true, nil)
    }

    /// Whether a step predicate (`@always` / `@actionConstraint`)
    /// holds on a transition. Plain names read the after state;
    /// `before.<variable>` reads the before state.
    func stepPredicateHolds(
        named name: String, kind: String, before: [Value], after: [Value]
    ) -> (holds: Bool, crash: String?) {
        guard let predicate = operators[name] else {
            return (false, "unknown predicate '\(name)'")
        }
        var environment = environment(for: after, model: model)
        if let parameter = predicate.beforeParameterName {
            for (variable, value) in zip(model.variables, before) {
                environment["\(parameter).\(variable.name)"] = value
            }
        }
        do throws(TLAError) {
            let value = try evaluate(
                predicate.expression, environment: environment,
                operators: operators,
                variables: model.variables.map(\.name)
            )
            guard case .bool(let holds) = value else {
                return (false, "\(kind) '\(name)' did not evaluate to Bool")
            }
            return (holds, nil)
        } catch {
            return (false, "\(kind) '\(name)' crashed: \(crashMessage(error))")
        }
    }

    /// The identity a state is deduplicated by: the concrete
    /// state, its VIEW value, and/or the least permuted form under
    /// SYMMETRY (Symmetry.swift). A view that traps, or holds an
    /// infinite set TLC cannot fingerprint, is a crash.
    func identity(of state: [Value]) -> (key: [Value]?, crash: String?) {
        guard model.viewName != nil || !model.symmetryPermutations.isEmpty
        else { return (state, nil) }
        var base = state
        if let viewName = model.viewName {
            guard let view = operators[viewName] else {
                return (nil, "unknown view '\(viewName)'")
            }
            do throws(TLAError) {
                let value = try evaluate(
                    view.expression,
                    environment: environment(for: state, model: model),
                    operators: operators,
                    variables: model.variables.map(\.name)
                )
                if let infiniteName = infiniteSetName(in: value) {
                    return (nil, "TLC has found a state in which the "
                        + "value of a variable contains \(infiniteName)")
                }
                base = [value]
            } catch {
                return (nil, "view '\(viewName)' crashed: "
                    + crashMessage(error))
            }
        }
        return (canonicalIdentity(
            of: base, permutations: model.symmetryPermutations
        ), nil)
    }

    var graph = StateGraph()
    var indexByIdentity: [[Value]: Int] = [:]
    var expandable: [Bool] = []
    var firstDeadlock: Int?

    func boundReached() -> CheckResult {
        if checkDeadlock, let firstDeadlock {
            return .deadlocked(Deadlock(
                trace: graph.traceSteps(to: firstDeadlock, model: model),
                exploredStates: graph.states.count
            ))
        }
        if !model.temporalProperties.isEmpty {
            return .temporalUndecidedWithinBound(
                exploredStates: graph.states.count,
                bound: maxStates,
                properties: model.temporalProperties.map(\.name)
            )
        }
        return .noViolationWithinBound(
            exploredStates: graph.states.count, bound: maxStates
        )
    }

    /// Point the TLC runtime (level, Trace, statistics) at a state
    /// before evaluating anything that may read it.
    func setRuntimeContext(to index: Int) {
        let runtime = TLCRuntime.shared
        runtime.level = graph.depths[index] + 1
        runtime.trace = graph.traceSteps(to: index, model: model).map(\.state)
        runtime.distinctStates = graph.states.count
        runtime.diameter = max(runtime.diameter, graph.depths[index] + 1)
        runtime.queueStates = graph.states.count - index
    }

    // Seed every initial state in Init's domain order. TLC checks
    // the invariant on each generated initial state even when a
    // state constraint excludes it; an excluded initial state is
    // not a distinct state and is not explored.
    for initialState in model.initialStates {
        TLCRuntime.shared.generatedStates += 1
        let initialTrace = [TraceStep(
            action: nil,
            state: displayState(initialState, model: model)
        )]
        let initialIdentity = identity(of: initialState)
        if let crash = initialIdentity.crash {
            return .crashed(Crash(
                message: crash,
                trace: initialTrace,
                exploredStates: graph.states.count
            ))
        }
        // A merged initial state counts as seen: like a merged
        // successor, its invariant is not checked.
        if let key = initialIdentity.key,
           indexByIdentity[key] != nil { continue }
        let runtime = TLCRuntime.shared
        runtime.level = 1
        runtime.trace = [zip(model.variables, initialState).map {
            VariableValue(name: $0.name, value: $1)
        }]
        runtime.distinctStates = graph.states.count
        let initialCheck = violatedInvariant(in: initialState)
        if let crash = initialCheck.crash {
            return .crashed(Crash(
                message: crash,
                trace: initialTrace,
                exploredStates: graph.states.count + 1
            ))
        }
        if let invariant = initialCheck.invariant {
            return .violated(Violation(
                invariant: invariant,
                trace: initialTrace,
                exploredStates: graph.states.count + 1
            ))
        }
        let initialConstraint = constraintHolds(in: initialState)
        if let crash = initialConstraint.crash {
            return .crashed(Crash(
                message: crash,
                trace: initialTrace,
                exploredStates: graph.states.count + 1
            ))
        }
        guard initialConstraint.holds else { continue }
        if let infiniteName = infiniteSetName(in: initialState) {
            return .crashed(Crash(
                message: "TLC has found a state in which the value of "
                    + "a variable contains \(infiniteName)",
                trace: initialTrace,
                exploredStates: graph.states.count
            ))
        }
        if graph.states.count >= maxStates {
            return boundReached()
        }
        let index = graph.states.count
        if let key = initialIdentity.key {
            indexByIdentity[key] = index
        }
        graph.states.append(initialState)
        graph.depths.append(0)
        graph.parents.append(nil)
        graph.parentCalls.append(nil)
        graph.edges.append([])
        graph.enabledFairInstances.append(nil)
        graph.hasEnabledAction.append(false)
        expandable.append(true)
        TLCRuntime.shared.initialStates = graph.states.count
        setRuntimeContext(to: index)
    }

    var frontier = 0
    while frontier < graph.states.count {
        let state = graph.states[frontier]
        setRuntimeContext(to: frontier)
        if expandable[frontier] {
            let baseEnvironment = environment(for: state, model: model)
            for (actionIndex, action) in model.actions.enumerated() {
                for step in successors(
                    of: state, action: action, model: model,
                    combinations: combinationsByAction[actionIndex],
                    baseEnvironment: baseEnvironment,
                    operators: operators,
                    variableIndexByName: variableIndexByName
                ) {
                    if let crash = step.crash {
                        // The crashing call is the last trace step, in
                        // the state it crashed in (the action did not
                        // complete).
                        var crashTrace = graph.traceSteps(to: frontier, model: model)
                        crashTrace.append(graph.traceStep(
                            nodeIndex: frontier, action: step.call, model: model
                        ))
                        return .crashed(Crash(
                            message: crash,
                            trace: crashTrace,
                            exploredStates: graph.states.count
                        ))
                    }
                    guard let successor = step.state else { continue }
                    TLCRuntime.shared.generatedStates += 1
                    let instance = ActionInstance(
                        actionIndex: actionIndex, arguments: step.arguments
                    )
                    func traceToSuccessor() -> [TraceStep] {
                        var trace = graph.traceSteps(to: frontier, model: model)
                        trace.append(TraceStep(
                            action: step.call,
                            state: displayState(successor, model: model)
                        ))
                        return trace
                    }
                    // Generating a successor counts for deadlock
                    // even when a constraint excludes it (TLC).
                    graph.hasEnabledAction[frontier] = true
                    // Identity first: a successor merged by VIEW or
                    // SYMMETRY counts as seen, so its invariant and
                    // constraints are not checked and it is not
                    // explored (the corpus view/symmetry cases).
                    let successorIdentity = identity(of: successor)
                    if let crash = successorIdentity.crash {
                        return .crashed(Crash(
                            message: crash,
                            trace: traceToSuccessor(),
                            exploredStates: graph.states.count
                        ))
                    }
                    let successorKey = successorIdentity.key ?? successor
                    let isNewIdentity = indexByIdentity[successorKey] == nil
                    TLCRuntime.shared.successorSeen = !isNewIdentity
                    // TLC checks the invariant on a generated
                    // successor before constraints exclude it. A
                    // successor already in the graph passed when it
                    // was first generated, so it is not rechecked
                    // (a PrintT side effect there is the deviation).
                    if isNewIdentity {
                        // The invariant reads the successor's level
                        // and trace (TLCGet("level") in an invariant
                        // sees the generated state).
                        let runtime = TLCRuntime.shared
                        runtime.level = graph.depths[frontier] + 2
                        runtime.trace = traceToSuccessor().map(\.state)
                        runtime.distinctStates = graph.states.count
                        let successorCheck = violatedInvariant(in: successor)
                        setRuntimeContext(to: frontier)
                        if let crash = successorCheck.crash {
                            return .crashed(Crash(
                                message: crash,
                                trace: traceToSuccessor(),
                                exploredStates: graph.states.count + 1
                            ))
                        }
                        if let invariant = successorCheck.invariant {
                            return .violated(Violation(
                                invariant: invariant,
                                trace: traceToSuccessor(),
                                exploredStates: graph.states.count + 1
                            ))
                        }
                    }
                    // State constraints evaluate before action
                    // constraints; a false state constraint means
                    // the action constraint is not reached. A
                    // merged successor is seen, so they are not
                    // evaluated on it at all.
                    if isNewIdentity {
                        let successorConstraint = constraintHolds(in: successor)
                        if let crash = successorConstraint.crash {
                            return .crashed(Crash(
                                message: crash,
                                trace: traceToSuccessor(),
                                exploredStates: graph.states.count
                            ))
                        }
                        guard successorConstraint.holds else { continue }
                    }
                    // `@actionConstraint` prunes the transition: it
                    // is not a step of the searched model, so it is
                    // not enabled for fairness and `@always` does
                    // not check it. It still counts for deadlock,
                    // above.
                    var isPruned = false
                    for name in model.actionConstraints {
                        let result = stepPredicateHolds(
                            named: name, kind: "action constraint",
                            before: state, after: successor
                        )
                        if let crash = result.crash {
                            return .crashed(Crash(
                                message: crash,
                                trace: traceToSuccessor(),
                                exploredStates: graph.states.count
                            ))
                        }
                        if !result.holds {
                            isPruned = true
                            break
                        }
                    }
                    if isPruned { continue }
                    if successor != state, let fairness = action.fairness {
                        // Fairness is WF_vars / SF_vars: only a step
                        // that changes a variable counts as enabled
                        // or taken.
                        if graph.enabledFairInstances[frontier] == nil {
                            graph.enabledFairInstances[frontier] = [instance]
                        } else {
                            graph.enabledFairInstances[frontier]?.insert(instance)
                        }
                        graph.fairnessByInstance[instance] = fairness
                    }
                    // `@always` is `[][P]_vars`: a step that changes
                    // no variable is exempt, stuttering included.
                    if successor != state {
                        for name in model.actionProperties {
                            let result = stepPredicateHolds(
                                named: name, kind: "action property",
                                before: state, after: successor
                            )
                            if let crash = result.crash {
                                return .crashed(Crash(
                                    message: crash,
                                    trace: traceToSuccessor(),
                                    exploredStates: graph.states.count
                                ))
                            }
                            if !result.holds {
                                return .actionViolated(ActionViolation(
                                    property: name,
                                    trace: traceToSuccessor(),
                                    exploredStates: graph.states.count
                                        + (isNewIdentity ? 1 : 0)
                                ))
                            }
                        }
                    }
                    if isNewIdentity,
                       let infiniteName = infiniteSetName(in: successor) {
                        return .crashed(Crash(
                            message: "TLC has found a state in which the "
                                + "value of a variable contains \(infiniteName)",
                            trace: traceToSuccessor(),
                            exploredStates: graph.states.count
                        ))
                    }
                    let successorIndex: Int
                    if let existing = indexByIdentity[successorKey] {
                        successorIndex = existing
                    } else {
                        if graph.states.count >= maxStates {
                            return boundReached()
                        }
                        successorIndex = graph.states.count
                        indexByIdentity[successorKey] = successorIndex
                        graph.states.append(successor)
                        graph.depths.append(graph.depths[frontier] + 1)
                        graph.parents.append(frontier)
                        graph.parentCalls.append(step.call)
                        graph.edges.append([])
                        graph.enabledFairInstances.append(nil)
                        graph.hasEnabledAction.append(false)
                        expandable.append(true)
                    }
                    // Edges are only read by liveness checking; a
                    // safety-only search (the benchmark shape) does
                    // not store the graph.
                    if !model.temporalProperties.isEmpty {
                        let edge = GraphEdge(
                            to: successorIndex, instance: instance,
                            call: step.call
                        )
                        if !graph.edges[frontier].contains(edge) {
                            graph.edges[frontier].append(edge)
                        }
                    }
                }
            }
            if checkDeadlock, firstDeadlock == nil,
               !graph.hasEnabledAction[frontier] {
                firstDeadlock = frontier
            }
        }
        frontier += 1
    }

    if checkDeadlock, let firstDeadlock {
        return .deadlocked(Deadlock(
            trace: graph.traceSteps(to: firstDeadlock, model: model),
            exploredStates: graph.states.count
        ))
    }
    if let temporal = checkTemporalProperties(model: model, graph: graph) {
        return temporal
    }
    return .noViolationExhausted(exploredStates: graph.states.count)
}


/// The name of an infinite set contained in a value, if any. TLC
/// cannot fingerprint Nat / Int / STRING / Seq(S), so a state
/// variable holding one (nested included) is an evaluation failure.
func infiniteSetName(in value: Value) -> String? {
    switch value {
    case .infiniteSet(let set):
        return set.description
    case .dictionary(let entries):
        for entry in entries {
            if let name = infiniteSetName(in: entry.key) { return name }
            if let name = infiniteSetName(in: entry.value) { return name }
        }
        return nil
    case .optional(let wrapped):
        return wrapped.flatMap { infiniteSetName(in: $0) }
    case .array(let elements), .set(let elements):
        for element in elements {
            if let name = infiniteSetName(in: element) { return name }
        }
        return nil
    case .int, .bool, .string, .enumeration, .modelValue:
        return nil
    }
}

func infiniteSetName(in state: [Value]) -> String? {
    for value in state {
        if let name = infiniteSetName(in: value) { return name }
    }
    return nil
}

func crashMessage(_ error: TLAError) -> String {
    if case .evaluation(let message) = error {
        return message
    }
    return error.description
}

func environment(for state: [Value], model: AnalyzedModel) -> [String: Value] {
    var environment = model.constantValues
    for (variable, value) in zip(model.variables, state) {
        environment[variable.name] = value
    }
    return environment
}

/// Successor states of one action, over every combination of parameter
/// values from their bounded domains. A path whose guards do not hold is
/// disabled for that combination; paths are mutually exclusive by
/// construction (if/else), so each combination yields at most one
/// successor — except a relational path (primed variables
/// constrained rather than assigned), whose successors are every
/// predicate-solver solution. A trap while evaluating a guard or an assignment (an
/// out-of-bounds subscript, `removeFirst()` on an empty array, overflow)
/// is reported as a crash for that call, never as a disabled action:
/// silently disabling it would let a buggy model pass.
private func successors(
    of state: [Value],
    action: AnalyzedAction,
    model: AnalyzedModel,
    combinations: [[Value]],
    baseEnvironment: [String: Value],
    operators: [String: AnalyzedOperator],
    variableIndexByName: [String: Int]
) -> [(call: String, arguments: [Value], state: [Value]?, crash: String?)] {
    var results: [(call: String, arguments: [Value], state: [Value]?, crash: String?)] = []
    for arguments in combinations {
        var environment = baseEnvironment
        for (parameter, value) in zip(action.parameters, arguments) {
            environment[parameter.name] = value
        }
        for path in action.paths {
            do throws(TLAError) {
                var enabled = true
                for guardExpression in path.guards {
                    let value = try evaluate(
                        guardExpression, environment: environment,
                        operators: operators,
                        variables: model.variables.map(\.name)
                    )
                    guard case .bool(let holds) = value else {
                        throw TLAError.evaluation(
                            message: "guard in action '\(action.name)' did not evaluate to Bool"
                        )
                    }
                    if !holds {
                        enabled = false
                        break
                    }
                }
                guard enabled else { continue }
                if !path.primeConstraints.isEmpty {
                    // Relational path: successors are the solver's
                    // solutions for the constraints plus the
                    // assignments and UNCHANGED variables, read as
                    // primed equalities.
                    var conjuncts = path.primeConstraints
                    for assignment in path.assignments {
                        conjuncts.append(Expr(
                            .binary(
                                .equal,
                                Expr(
                                    .prime(Expr(
                                        .identifier(assignment.name),
                                        line: assignment.value.line
                                    )),
                                    line: assignment.value.line
                                ),
                                assignment.value
                            ),
                            line: assignment.value.line
                        ))
                    }
                    for name in path.unchangedNames {
                        conjuncts.append(Expr(
                            .unchanged(Expr(.identifier(name), line: path.guards.first?.line ?? 0)),
                            line: path.guards.first?.line ?? 0
                        ))
                    }
                    let predicate = conjuncts.dropFirst().reduce(conjuncts[0]) {
                        Expr(.binary(.and, $0, $1), line: $1.line)
                    }
                    var solver = PredicateSolver(
                        variables: model.variables.map(\.name),
                        operators: operators, primed: true
                    )
                    let solutions = try solver.solve(
                        predicate, environment: environment, bound: [],
                        assignment: [:], domains: [:], depth: 0
                    )
                    var seen: Set<[Value]> = []
                    for solution in solutions {
                        var next = state
                        for (index, variable) in model.variables.enumerated() {
                            guard let value = solution[variable.name] else {
                                throw TLAError.evaluation(
                                    message: "action '\(action.name)' does "
                                        + "not determine '\(variable.name)'"
                                )
                            }
                            if let type = model.variableTypes[variable.name] {
                                next[index] = normalized(value, as: type)
                            } else {
                                next[index] = value
                            }
                        }
                        if seen.insert(next).inserted {
                            results.append((call: action.callDescription(arguments: arguments), arguments: arguments, state: next, crash: nil))
                        }
                    }
                    continue
                }
                var next = state
                for assignment in path.assignments {
                    guard let index = variableIndexByName[assignment.name] else {
                        throw TLAError.evaluation(
                            message: "unknown variable '\(assignment.name)'"
                        )
                    }
                    let assigned = try evaluate(
                        assignment.value, environment: environment,
                        operators: operators,
                        variables: model.variables.map(\.name)
                    )
                    if let type = model.variableTypes[assignment.name] {
                        next[index] = normalized(assigned, as: type)
                    } else {
                        next[index] = assigned
                    }
                }
                results.append((call: action.callDescription(arguments: arguments), arguments: arguments, state: next, crash: nil))
            } catch {
                results.append((call: action.callDescription(arguments: arguments), arguments: arguments, state: nil, crash: crashMessage(error)))
            }
        }
    }
    return results
}

/// Every combination of parameter values, in domain order (Int -3 first),
/// so traces are deterministic.
private func argumentCombinations(_ parameters: [AnalyzedParameter]) -> [[Value]] {
    parameters.reduce([[]]) { combinations, parameter in
        combinations.flatMap { combination in
            parameter.domain.map { combination + [$0] }
        }
    }
}
