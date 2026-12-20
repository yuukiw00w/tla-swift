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

    /// The violated invariant's name, or a crash message when evaluating
    /// an invariant traps (e.g. it reads `queue[0]` of an empty queue).
    func violatedInvariant(in state: [Value]) -> (invariant: String?, crash: String?) {
        let environment = environment(for: state, model: model)
        for invariant in model.invariants {
            do throws(TLAError) {
                let value = try evaluate(
                    invariant.expression, environment: environment,
                    operators: model.operatorsByName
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

    var nodes: [Node] = [Node(state: model.initialValues, parent: nil, action: nil)]
    var visited: Set<[Value]> = [model.initialValues]
    let initialCheck = violatedInvariant(in: model.initialValues)
    if let crash = initialCheck.crash {
        return .crashed(Crash(
            message: crash,
            trace: trace(to: 0, in: nodes),
            exploredStates: 1
        ))
    }
    if let invariant = initialCheck.invariant {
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
            for step in successors(of: node.state, action: action, model: model) {
                if let crash = step.crash {
                    // The crashing call is the last trace step, in the
                    // state it crashed in (the action did not complete).
                    var crashTrace = trace(to: frontier, in: nodes)
                    crashTrace.append(TraceStep(
                        action: step.call,
                        state: zip(model.variables, node.state).map {
                            VariableValue(name: $0.name, value: $1)
                        }
                    ))
                    return .crashed(Crash(
                        message: crash,
                        trace: crashTrace,
                        exploredStates: visited.count
                    ))
                }
                guard let successor = step.state else { continue }
                guard !visited.contains(successor) else { continue }
                if visited.count >= maxStates {
                    return .noViolationWithinBound(exploredStates: visited.count, bound: maxStates)
                }
                visited.insert(successor)
                nodes.append(Node(state: successor, parent: frontier, action: step.call))
                let successorCheck = violatedInvariant(in: successor)
                if let crash = successorCheck.crash {
                    return .crashed(Crash(
                        message: crash,
                        trace: trace(to: nodes.count - 1, in: nodes),
                        exploredStates: visited.count
                    ))
                }
                if let invariant = successorCheck.invariant {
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

private func crashMessage(_ error: TLAError) -> String {
    if case .evaluation(let message) = error {
        return message
    }
    return error.description
}

private func environment(for state: [Value], model: AnalyzedModel) -> [String: Value] {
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
/// successor. A trap while evaluating a guard or an assignment (an
/// out-of-bounds subscript, `removeFirst()` on an empty array, overflow)
/// is reported as a crash for that call, never as a disabled action:
/// silently disabling it would let a buggy model pass.
private func successors(
    of state: [Value],
    action: AnalyzedAction,
    model: AnalyzedModel
) -> [(call: String, state: [Value]?, crash: String?)] {
    var results: [(call: String, state: [Value]?, crash: String?)] = []
    for arguments in argumentCombinations(action.parameters) {
        let call = action.callDescription(arguments: arguments)
        var environment = environment(for: state, model: model)
        for (parameter, value) in zip(action.parameters, arguments) {
            environment[parameter.name] = value
        }
        for path in action.paths {
            do throws(TLAError) {
                var enabled = true
                for guardExpression in path.guards {
                    let value = try evaluate(
                        guardExpression, environment: environment,
                        operators: model.operatorsByName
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
                var next = state
                for assignment in path.assignments {
                    guard let index = model.variables.firstIndex(
                        where: { $0.name == assignment.name }
                    ) else {
                        throw TLAError.evaluation(
                            message: "unknown variable '\(assignment.name)'"
                        )
                    }
                    let assigned = try evaluate(
                        assignment.value, environment: environment,
                        operators: model.operatorsByName
                    )
                    if let type = model.variableTypes[assignment.name] {
                        next[index] = normalized(assigned, as: type)
                    } else {
                        next[index] = assigned
                    }
                }
                results.append((call: call, state: next, crash: nil))
            } catch {
                results.append((call: call, state: nil, crash: crashMessage(error)))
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
            parameter.type.domain.map { combination + [$0] }
        }
    }
}
