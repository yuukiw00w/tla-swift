/// Liveness checking over the explored state graph.
///
/// An execution is an infinite path that may stutter (stay in one
/// state forever, as `[][Next]_vars` allows) subject to the fairness
/// tags: a weakly fair action instance that stays enabled forever
/// must eventually be taken, a strongly fair one that is enabled
/// infinitely often must eventually be taken. Enabled and taken mean
/// a step that changes a variable, as in `WF_vars` / `SF_vars`.
///
/// Every violated property here has a lasso counterexample: a prefix
/// into a fair cycle (or a stuttering state no fair action can leave).
/// Finding one is fair-cycle detection in a subgraph:
///
/// - eventually P: a fair cycle in the ¬P states, reached without
///   passing P;
/// - alwaysEventually P: a fair cycle in the ¬P states;
/// - eventuallyAlways P: a fair cycle through a ¬P state;
/// - leadsTo: a fair cycle in the ¬Q states, reached from a P state
///   without passing Q.
///
/// Fair cycles are found by pruning strongly connected components.
/// A node where a strongly fair instance is enabled, in a component
/// where that instance is never taken, lies on no fair cycle. A
/// component where a weakly fair instance is enabled everywhere and
/// taken nowhere contains no fair cycle. Removing those and
/// repeating leaves exactly the components that contain a fair
/// cycle: a closed walk that traverses one taken edge of every fair
/// instance taken in the component and visits a disabled state for
/// every weakly fair instance taken nowhere in it is fair.
func checkTemporalProperties(
    model: AnalyzedModel, graph: StateGraph,
    refinements: [RefinementContext] = []
) -> CheckResult? {
    // `<>[][A]_e` Spec assumptions: fair cycles may
    // only traverse steps satisfying every assumption.
    var cycleExcludedEdges: Set<EdgeKey> = []
    if !model.specStepAssumptions.isEmpty {
        // Decided per edge when it was generated, with
        // before/after bodies in hand.
        for from in 0..<graph.count {
            for edge in graph.edges[from]
            where edge.to != from
                && !edge.satisfiesSpecAssumptions {
                cycleExcludedEdges.insert(EdgeKey(
                    from: from, to: edge.to, call: edge.call))
            }
        }
    }
    for property in model.temporalProperties {
        switch checkTemporalProperty(
            property, model: model, graph: graph,
            cycleExcludedEdges: cycleExcludedEdges) {
        case .holds:
            continue
        case .violated(let violation):
            return .temporalViolated(violation)
        case .crashed(let crash):
            return .crashed(crash)
        }
    }
    // Abstract temporal properties of a named `.tla`
    // specification, evaluated over the mapped states.
    for context in refinements where context.hasTemporalProperties {
        var mappedStates: [[Value]] = []
        // `@refines` models retain every body (StateGraph), so
        // the mapped states evaluate over the whole graph here.
        for index in 0..<graph.count {
            let state = graph.bodies[index]!
            let mapped = context.mapped(state, model: model)
            if let crash = mapped.crash {
                return .crashed(Crash(
                    message: crash,
                    trace: graph.traceSteps(to: index, model: model),
                    exploredStates: graph.count))
            }
            mappedStates.append(mapped.state ?? [])
        }
        for property in context.abstract.model.temporalProperties {
            let predicate = context.predicateValues(
                named: property.name, mappedStates: mappedStates)
            if let crash = predicate.crash {
                return .crashed(Crash(
                    message: crash,
                    trace: graph.traceSteps(to: 0, model: model),
                    exploredStates: graph.count))
            }
            guard let values = predicate.values else { continue }
            var targetValues: [Bool]?
            if property.kind == .leadsTo
                || property.kind == .alwaysImpliesAlways,
               let targetName = property.targetName {
                let target = context.predicateValues(
                    named: targetName, mappedStates: mappedStates)
                if let crash = target.crash {
                    return .crashed(Crash(
                        message: crash,
                        trace: graph.traceSteps(to: 0, model: model),
                        exploredStates: graph.count))
                }
                targetValues = target.values
            }
            var check = TemporalCheck(
                name: context.refinement.name,
                kind: property.kind, values: values,
                targetName: property.targetName,
                targetValues: targetValues)
            check.cycleExcludedEdges = cycleExcludedEdges
            switch checkTemporal(check, model: model, graph: graph) {
            case .holds:
                continue
            case .violated(let violation):
                return .temporalViolated(violation)
            case .crashed(let crash):
                return .crashed(crash)
            }
        }
    }
    return nil
}

/// One temporal property with its predicate values already
/// evaluated over the graph's states (concrete or mapped).
struct TemporalCheck {
    let name: String
    let kind: TemporalKind
    let values: [Bool]
    let targetName: String?
    let targetValues: [Bool]?
    /// `P => <>Q`: false when P fails in the initial state,
    /// and the property holds vacuously.
    var initialHolds = true
    /// Edges the violating cycle may not traverse: the
    /// A-steps of a `[]<><<A>>_e` property, whose absence
    /// from a fair cycle is the violation.
    var excludedEdges: Set<EdgeKey> = []
    /// Edges the violating cycle may not traverse
    /// because a `<>[][A]_e` Spec assumption excludes
    /// them from every fair cycle. The prefix may still
    /// traverse them.
    var cycleExcludedEdges: Set<EdgeKey> = []
    /// The predicate is TRUE everywhere and the step edges
    /// carry the property, so the allowed subgraph is every
    /// state, not the (empty) ¬P states.
    var isStepProperty = false
}

/// One directed edge of the state graph, by endpoints and
/// call (parallel edges between the same states differ by
/// call).
struct EdgeKey: Hashable {
    let from: Int
    let to: Int
    let call: String
}

private enum TemporalOutcome {
    case holds
    case violated(TemporalViolation)
    case crashed(Crash)
}

private func checkTemporalProperty(
    _ property: AnalyzedTemporalProperty,
    model: AnalyzedModel,
    graph: StateGraph,
    cycleExcludedEdges: Set<EdgeKey> = []
) -> TemporalOutcome {
    func predicateValues(named name: String) -> (values: [Bool]?, crash: Crash?) {
        // In a pure model the values were evaluated at
        // insertion and the bodies dropped; a recorded crash
        // is reported here, from the liveness phase, with the
        // finished search's explored count, as before.
        if let values = graph.temporalValues[name],
           values.count == graph.count {
            if let crash = graph.temporalCrashes[name] {
                return (nil, Crash(
                    message: crash.message,
                    trace: graph.traceSteps(
                        to: crash.index, model: model),
                    exploredStates: graph.count
                ))
            }
            return (values, nil)
        }
        let operators = model.operatorTable
        guard let predicate = operators[name] else {
            return (nil, Crash(
                message: "unknown predicate '\(name)'",
                trace: graph.traceSteps(to: 0, model: model),
                exploredStates: graph.count
            ))
        }
        var values: [Bool] = []
        for index in 0..<graph.count {
            // Bodies replay from the parent chain where the
            // search dropped them (a predicate whose values
            // were not precomputed at insertion, like an
            // implication's initial condition).
            let state = graph.stateBody(at: index, model: model)
            do throws(TLAError) {
                let value = try evaluate(
                    predicate.expression,
                    environment: environment(for: state, model: model),
                    operators: operators,
                    variables: model.variables.map(\.name)
                )
                guard case .bool(let holds) = value else {
                    return (nil, Crash(
                        message: "predicate '\(name)' did not evaluate to Bool",
                        trace: graph.traceSteps(to: index, model: model),
                        exploredStates: graph.count
                    ))
                }
                values.append(holds)
            } catch {
                return (nil, Crash(
                    message: "predicate '\(name)' crashed: \(crashMessage(error))",
                    trace: graph.traceSteps(to: index, model: model),
                    exploredStates: graph.count
                ))
            }
        }
        return (values, nil)
    }

    let predicate = predicateValues(named: property.name)
    if let crash = predicate.crash { return .crashed(crash) }
    guard let values = predicate.values else { return .holds }
    var targetValues: [Bool]?
    if property.kind == .leadsTo
        || property.kind == .alwaysImpliesAlways,
       let targetName = property.targetName {
        let target = predicateValues(named: targetName)
        if let crash = target.crash { return .crashed(crash) }
        targetValues = target.values
    }
    var check = TemporalCheck(
        name: property.name, kind: property.kind, values: values,
        targetName: property.targetName, targetValues: targetValues)
    check.cycleExcludedEdges = cycleExcludedEdges
    if let initialName = property.initialPredicateName {
        let initial = predicateValues(named: initialName)
        if let crash = initial.crash { return .crashed(crash) }
        check.initialHolds = initial.values?.first ?? true
    }
    if let step = property.stepExpression,
       let subscriptExpression = property.stepSubscriptExpression {
        // `[]<>P \/ []<><<A>>_e`: P restricts the allowed
        // states; the pure step forms hold TRUE everywhere.
        check.isStepProperty = !property.stepPredicateRestricts
        // The A-steps: edges satisfying A with e changed.
        // Bodies replay from the parent chain where dropped.
        let operators = model.operatorTable
        for from in 0..<graph.count {
            for edge in graph.edges[from] where edge.to != from {
                let result = formulaStepTaken(
                    step: step,
                    subscriptExpression: subscriptExpression,
                    model: model,
                    before: graph.stateBody(at: from, model: model),
                    after: graph.stateBody(at: edge.to, model: model),
                    operators: operators)
                if let crash = result.crash {
                    return .crashed(Crash(
                        message: crash,
                        trace: graph.traceSteps(to: from, model: model),
                        exploredStates: graph.count))
                }
                if result.taken {
                    check.excludedEdges.insert(EdgeKey(
                        from: from, to: edge.to, call: edge.call))
                }
            }
        }
    }
    return checkTemporal(check, model: model, graph: graph)
}

private func checkTemporal(
    _ check: TemporalCheck, model: AnalyzedModel, graph: StateGraph
) -> TemporalOutcome {
    let property = check
    guard check.initialHolds else { return .holds }
    let values = check.values
    if property.kind == .alwaysImpliesAlways {
        // `[](P => []Q)`: a finite-prefix safety property.
        // Violated when a P state can reach a ¬Q state
        // (itself included); fairness cannot rescue it.
        guard let targetValues = check.targetValues else {
            return .holds
        }
        // Breadth-first over (state, P seen on the path),
        // so the counterexample trace shows the P state.
        var steps: [String: [TraceStep]] = [:]
        var queue: [(node: Int, seen: Bool)] = [(0, values[0])]
        steps["0/\(values[0])"] = graph.traceSteps(to: 0, model: model)
        var head = 0
        while head < queue.count {
            let (node, seen) = queue[head]
            head += 1
            if seen && !targetValues[node] {
                var trace = steps["\(node)/\(seen)"]
                    ?? graph.traceSteps(to: node, model: model)
                trace.append(graph.traceStep(
                    nodeIndex: node, action: "Stuttering",
                    model: model))
                return .violated(TemporalViolation(
                    property: property.name, kind: .always,
                    trace: trace, loopBackToState: nil,
                    loopAction: nil, exploredStates: graph.count))
            }
            for edge in graph.edges[node] {
                let nextSeen = seen || values[edge.to]
                let key = "\(edge.to)/\(nextSeen)"
                if steps[key] == nil {
                    steps[key] = (steps["\(node)/\(seen)"] ?? []) + [
                        graph.traceStep(
                            nodeIndex: edge.to, action: edge.call,
                            model: model)
                    ]
                    queue.append((edge.to, nextSeen))
                }
            }
        }
        return .holds
    }
    let allNodes = Set(0..<graph.count)

    let allowed: Set<Int>
    let designated: Set<Int>?
    // How to reach each allowed node, as trace steps from the initial
    // state, honouring the property's prefix condition.
    let prefixSteps: [Int: [TraceStep]]
    let kind: TemporalPropertyKind

    switch property.kind {
    case .alwaysImpliesAlways:
        // Decided above; unreachable here.
        return .holds
    case .eventually:
        kind = .eventually
        designated = nil
        let notPredicate = check.isStepProperty
            ? allNodes
            : Set(allNodes.filter { !values[$0] })
        prefixSteps = restrictedPrefixes(
            from: [0], within: notPredicate, graph: graph, model: model,
            excludedEdges: check.excludedEdges
        )
        allowed = Set(prefixSteps.keys)
    case .alwaysEventually:
        kind = .alwaysEventually
        designated = nil
        allowed = check.isStepProperty
            ? allNodes
            : Set(allNodes.filter { !values[$0] })
        prefixSteps = Dictionary(uniqueKeysWithValues: allowed.map {
            ($0, graph.traceSteps(to: $0, model: model))
        })
    case .eventuallyAlways:
        kind = .eventuallyAlways
        allowed = allNodes
        designated = Set(allNodes.filter { !values[$0] })
        prefixSteps = Dictionary(uniqueKeysWithValues: allowed.map {
            ($0, graph.traceSteps(to: $0, model: model))
        })
    case .leadsTo:
        guard let targetName = property.targetName else { return .holds }
        kind = .leadsTo(target: targetName)
        designated = nil
        guard let targetValues = check.targetValues else { return .holds }
        let notTarget = Set(allNodes.filter { !targetValues[$0] })
        let sources = allNodes.filter { values[$0] && !targetValues[$0] }.sorted()
        // Prefix: initial -> P state (any path), then within ¬Q.
        var steps: [Int: [TraceStep]] = [:]
        var queue: [Int] = []
        for source in sources {
            steps[source] = graph.traceSteps(to: source, model: model)
            queue.append(source)
        }
        var head = 0
        while head < queue.count {
            let node = queue[head]
            head += 1
            for edge in graph.edges[node]
            where notTarget.contains(edge.to) && steps[edge.to] == nil {
                steps[edge.to] = (steps[node] ?? []) + [
                    graph.traceStep(nodeIndex: edge.to, action: edge.call, model: model)
                ]
                queue.append(edge.to)
            }
        }
        prefixSteps = steps
        allowed = Set(steps.keys)
    }

    guard let cycle = fairCycle(
        within: allowed, designated: designated, graph: graph,
        excludedEdges: check.excludedEdges
            .union(check.cycleExcludedEdges)
    ) else {
        return .holds
    }
    var trace = prefixSteps[cycle.start] ?? graph.traceSteps(to: cycle.start, model: model)
    let loopStartState = trace.count
    for step in cycle.steps.dropLast() {
        trace.append(graph.traceStep(
            nodeIndex: step.to, action: step.call, model: model
        ))
    }
    if let closing = cycle.steps.last {
        return .violated(TemporalViolation(
            property: property.name,
            kind: kind,
            trace: trace,
            loopBackToState: loopStartState,
            loopAction: closing.call,
            exploredStates: graph.count
        ))
    }
    trace.append(graph.traceStep(
        nodeIndex: cycle.start, action: "Stuttering", model: model
    ))
    return .violated(TemporalViolation(
        property: property.name,
        kind: kind,
        trace: trace,
        loopBackToState: nil,
        loopAction: nil,
        exploredStates: graph.count
    ))
}

/// Trace steps from a source to every node reachable within `allowed`,
/// by breadth-first search. The first step is the initial state, so a
/// source other than the initial state still needs its own prefix;
/// callers here only pass the initial state.
private func restrictedPrefixes(
    from sources: [Int],
    within allowed: Set<Int>,
    graph: StateGraph,
    model: AnalyzedModel,
    excludedEdges: Set<EdgeKey> = []
) -> [Int: [TraceStep]] {
    var steps: [Int: [TraceStep]] = [:]
    var queue: [Int] = []
    for source in sources where allowed.contains(source) && steps[source] == nil {
        steps[source] = graph.traceSteps(to: source, model: model)
        queue.append(source)
    }
    var head = 0
    while head < queue.count {
        let node = queue[head]
        head += 1
        for edge in graph.edges[node]
        where allowed.contains(edge.to) && steps[edge.to] == nil
            && !excludedEdges.contains(EdgeKey(
                from: node, to: edge.to, call: edge.call)) {
            steps[edge.to] = (steps[node] ?? []) + [
                graph.traceStep(nodeIndex: edge.to, action: edge.call, model: model)
            ]
            queue.append(edge.to)
        }
    }
    return steps
}

private struct FairCycle {
    let start: Int
    /// The closed walk: each step's target, the last back at `start`.
    /// Empty means stuttering in `start` forever.
    let steps: [(call: String, to: Int)]
}

/// A fair cycle within `allowed`, through a `designated` node when
/// given, or nil when every fair execution leaves the subgraph.
private func fairCycle(
    within allowed: Set<Int>,
    designated: Set<Int>?,
    graph: StateGraph,
    excludedEdges: Set<EdgeKey> = []
) -> FairCycle? {
    func traversable(_ from: Int, _ edge: GraphEdge) -> Bool {
        !excludedEdges.contains(EdgeKey(
            from: from, to: edge.to, call: edge.call))
    }
    var remaining = allowed
    var components: [[Int]] = []
    while true {
        components = stronglyConnectedComponents(
            within: remaining, graph: graph,
            excludedEdges: excludedEdges)
        var removals: Set<Int> = []
        for component in components {
            let componentSet = Set(component)
            var takenInstances: Set<ActionInstance> = []
            var enabledInstances: Set<ActionInstance> = []
            for node in component {
                enabledInstances.formUnion(graph.enabledFairInstances[node] ?? [])
                for edge in graph.edges[node]
                where edge.to != node && componentSet.contains(edge.to)
                    && traversable(node, edge) {
                    for instance in edge.fairInstances
                    where graph.fairnessByInstance[instance] != nil {
                        takenInstances.insert(instance)
                    }
                }
            }
            for instance in enabledInstances.union(takenInstances) {
                guard let fairness = graph.fairnessByInstance[instance],
                      !takenInstances.contains(instance) else { continue }
                let enabledNodes = component.filter {
                    graph.enabledFairInstances[$0]?.contains(instance) == true
                }
                switch fairness {
                case .strong:
                    // Enabled here, taken nowhere in the component:
                    // no fair cycle passes through these nodes.
                    removals.formUnion(enabledNodes)
                case .weak:
                    // Enabled everywhere in the component and taken
                    // nowhere in it: every cycle here is unfair.
                    if enabledNodes.count == component.count {
                        removals.formUnion(component)
                    }
                }
            }
        }
        if removals.isEmpty { break }
        remaining.subtract(removals)
        if remaining.isEmpty { return nil }
    }

    let component: [Int]
    if let designated {
        guard let found = components.first(where: {
            $0.contains(where: designated.contains)
        }) else { return nil }
        component = found
    } else {
        guard let found = components.min(by: {
            ($0.min() ?? 0) < ($1.min() ?? 0)
        }) else { return nil }
        component = found
    }
    let componentSet = Set(component)
    let start = designated.flatMap { designatedSet in
        component.filter(designatedSet.contains).min()
    } ?? component.min() ?? 0

    if component.count == 1 {
        // Only stuttering closes a walk here, and pruning has already
        // established that no fair instance is enabled in this state.
        return FairCycle(start: start, steps: [])
    }

    // Requirements for the closed walk: traverse one taken edge of
    // every fair instance taken in the component, and visit a state
    // where every weakly fair instance taken nowhere is disabled.
    var takenEdges: [ActionInstance: (from: Int, edge: GraphEdge)] = [:]
    var enabledInstances: Set<ActionInstance> = []
    for node in component {
        enabledInstances.formUnion(graph.enabledFairInstances[node] ?? [])
        for edge in graph.edges[node]
        where edge.to != node && componentSet.contains(edge.to)
            && traversable(node, edge) {
            for instance in edge.fairInstances
            where graph.fairnessByInstance[instance] != nil
                && takenEdges[instance] == nil {
                takenEdges[instance] = (node, edge)
            }
        }
    }
    var walk: [(call: String, to: Int)] = []
    var current = start
    func walkTo(_ target: Int) {
        for step in shortestPath(
            from: current, to: target, within: componentSet, graph: graph,
            excludedEdges: excludedEdges
        ) {
            walk.append(step)
            current = step.to
        }
    }
    for instance in takenEdges.keys.sorted(by: {
        ($0.actionIndex, "\($0.arguments)") < ($1.actionIndex, "\($1.arguments)")
    }) {
        guard let (from, edge) = takenEdges[instance] else { continue }
        walkTo(from)
        walk.append((call: edge.call, to: edge.to))
        current = edge.to
    }
    for instance in enabledInstances.sorted(by: {
        ($0.actionIndex, "\($0.arguments)") < ($1.actionIndex, "\($1.arguments)")
    }) where takenEdges[instance] == nil
        && graph.fairnessByInstance[instance] == .weak {
        if let disabled = component.first(where: {
            graph.enabledFairInstances[$0]?.contains(instance) != true
        }) {
            walkTo(disabled)
        }
    }
    walkTo(start)
    return FairCycle(start: start, steps: walk)
}

private func shortestPath(
    from source: Int,
    to target: Int,
    within allowed: Set<Int>,
    graph: StateGraph,
    excludedEdges: Set<EdgeKey> = []
) -> [(call: String, to: Int)] {
    if source == target { return [] }
    var parent: [Int: (from: Int, call: String)] = [:]
    var queue = [source]
    var head = 0
    while head < queue.count {
        let node = queue[head]
        head += 1
        for edge in graph.edges[node]
        where edge.to != node && allowed.contains(edge.to)
            && parent[edge.to] == nil && edge.to != source
            && !excludedEdges.contains(EdgeKey(
                from: node, to: edge.to, call: edge.call)) {
            parent[edge.to] = (node, edge.call)
            if edge.to == target {
                var steps: [(call: String, to: Int)] = []
                var current = target
                while current != source, let step = parent[current] {
                    steps.append((call: step.call, to: current))
                    current = step.from
                }
                return steps.reversed()
            }
            queue.append(edge.to)
        }
    }
    return []
}

/// Tarjan's algorithm, iterative so a deep graph cannot overflow the
/// stack. Self-loop edges are ignored: stuttering is handled by the
/// fairness pruning, not by graph structure.
private func stronglyConnectedComponents(
    within allowed: Set<Int>, graph: StateGraph,
    excludedEdges: Set<EdgeKey> = []
) -> [[Int]] {
    var indexByNode: [Int: Int] = [:]
    var lowLink: [Int: Int] = [:]
    var onStack: Set<Int> = []
    var stack: [Int] = []
    var nextIndex = 0
    var components: [[Int]] = []

    for root in allowed.sorted() where indexByNode[root] == nil {
        var work: [(node: Int, edgeIndex: Int)] = [(root, 0)]
        indexByNode[root] = nextIndex
        lowLink[root] = nextIndex
        nextIndex += 1
        stack.append(root)
        onStack.insert(root)
        while let frame = work.last {
            let node = frame.node
            let edges = graph.edges[node].filter {
                $0.to != node && allowed.contains($0.to)
                    && !excludedEdges.contains(EdgeKey(
                        from: node, to: $0.to, call: $0.call))
            }
            if frame.edgeIndex < edges.count {
                work[work.count - 1].edgeIndex += 1
                let target = edges[frame.edgeIndex].to
                if indexByNode[target] == nil {
                    indexByNode[target] = nextIndex
                    lowLink[target] = nextIndex
                    nextIndex += 1
                    stack.append(target)
                    onStack.insert(target)
                    work.append((target, 0))
                } else if onStack.contains(target) {
                    lowLink[node] = min(lowLink[node] ?? 0, indexByNode[target] ?? 0)
                }
            } else {
                work.removeLast()
                if let parent = work.last?.node {
                    lowLink[parent] = min(
                        lowLink[parent] ?? 0, lowLink[node] ?? 0
                    )
                }
                if lowLink[node] == indexByNode[node] {
                    var component: [Int] = []
                    while let member = stack.popLast() {
                        onStack.remove(member)
                        component.append(member)
                        if member == node { break }
                    }
                    components.append(component.sorted())
                }
            }
        }
    }
    return components
}
