/// Breadth-first search over reachable states. BFS order means the first
/// violation found has a shortest counterexample trace.
func runCheck(model: AnalyzedModel, maxStates: Int) throws(TLAError) -> CheckResult {
    struct Node {
        let state: [Value]
        let parent: Int?
        let action: String?
    }

    func trace(to nodeIndex: Int, in nodes: [Node]) -> [TraceStep] {
        var steps: [TraceStep] = []
        var current: Int? = nodeIndex
        while let index = current {
            let node = nodes[index]
            steps.append(TraceStep(
                action: node.action,
                state: zip(model.variables, node.state).map {
                    VariableValue(name: $0.name, value: $1)
                }
            ))
            current = node.parent
        }
        return steps.reversed()
    }

    func violatedInvariant(in state: [Value]) throws(TLAError) -> String? {
        let environment = environment(for: state, model: model)
        for invariant in model.invariants {
            let value = try evaluate(invariant.expression, environment: environment)
            guard case .bool(let holds) = value else {
                throw TLAError.evaluation(
                    message: "invariant '\(invariant.name)' did not evaluate to Bool"
                )
            }
            if !holds {
                return invariant.name
            }
        }
        return nil
    }

    var nodes: [Node] = [Node(state: model.initialValues, parent: nil, action: nil)]
    var visited: Set<[Value]> = [model.initialValues]
    if let invariant = try violatedInvariant(in: model.initialValues) {
        return .violated(Violation(
            invariant: invariant,
            trace: trace(to: 0, in: nodes),
            exploredStates: 1
        ))
    }

    var frontier = 0
    while frontier < nodes.count {
        let node = nodes[frontier]
        for action in model.actions {
            for successor in try successors(of: node.state, action: action, model: model) {
                guard !visited.contains(successor) else { continue }
                if visited.count >= maxStates {
                    return .noViolationWithinBound(exploredStates: visited.count, bound: maxStates)
                }
                visited.insert(successor)
                nodes.append(Node(state: successor, parent: frontier, action: action.name))
                if let invariant = try violatedInvariant(in: successor) {
                    return .violated(Violation(
                        invariant: invariant,
                        trace: trace(to: nodes.count - 1, in: nodes),
                        exploredStates: visited.count
                    ))
                }
            }
        }
        frontier += 1
    }
    return .noViolationExhausted(exploredStates: visited.count)
}

private func environment(for state: [Value], model: AnalyzedModel) -> [String: Value] {
    var environment = model.constantValues
    for (variable, value) in zip(model.variables, state) {
        environment[variable.name] = value
    }
    return environment
}

/// Successor states of one action. A path whose guards do not hold is
/// disabled; paths are mutually exclusive by construction (if/else), so in
/// practice at most one successor is produced.
private func successors(
    of state: [Value],
    action: AnalyzedAction,
    model: AnalyzedModel
) throws(TLAError) -> [[Value]] {
    let environment = environment(for: state, model: model)
    var results: [[Value]] = []
    for path in action.paths {
        var enabled = true
        for guardExpression in path.guards {
            let value = try evaluate(guardExpression, environment: environment)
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
        var next = state
        for assignment in path.assignments {
            guard let index = model.variables.firstIndex(where: { $0.name == assignment.name }) else {
                throw TLAError.evaluation(message: "unknown variable '\(assignment.name)'")
            }
            next[index] = try evaluate(assignment.value, environment: environment)
        }
        results.append(next)
    }
    return results
}
