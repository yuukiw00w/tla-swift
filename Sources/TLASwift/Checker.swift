#if !os(WASI)
import Foundation
#endif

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
    /// Fair instances this edge takes: its own concrete instance,
    /// plus any abstract `@refines` fair instances the mapped
    /// step takes.
    var fairInstances: Set<ActionInstance> = []
    /// Whether the step satisfies every `<>[][A]_e`
    /// Spec assumption, decided when the edge is
    /// generated (before/after bodies in hand) rather
    /// than by replaying bodies in liveness checking.
    var satisfiesSpecAssumptions = true
}

/// Whether a formula-fairness instance is enabled in a state:
/// `A /\ e' /= e` satisfiable, decided by the predicate
/// solver over the primed variables. A formula whose
/// subscript variables it does not constrain enough to decide
/// is a crash, never a guessed enabled (overstating enabled
/// would strengthen fairness and could hide a violation).
func formulaFairnessEnabled(
    _ instance: FormulaFairness.Instance,
    model: AnalyzedModel, state: [Value], operators: OperatorTable
) -> (enabled: Bool, crash: String?) {
    let line = instance.action.line
    let changed = Expr(.unary(.not, Expr(.binary(
        .equal,
        Expr(
            .prime(
                instance.enabledSubscript
                    ?? instance.subscriptExpression),
            line: line),
        instance.subscriptExpression), line: line)), line: line)
    let predicate = Expr(
        .binary(
            .and, instance.enabledAction ?? instance.action,
            changed),
        line: line)
    var solver = PredicateSolver(
        variables: model.variables.map(\.name)
            + instance.mappedNames,
        operators: operators, primed: true)
    solver.solutionLimit = 1
    do throws(TLAError) {
        let solutions = try solver.solve(
            predicate,
            environment: environment(for: state, model: model),
            bound: [], assignment: [:], domains: [:], depth: 0)
        return (!solutions.isEmpty, nil)
    } catch {
        return (false, "fairness enabled check crashed: "
            + crashMessage(error))
    }
}

/// Concrete variables a formula-fairness enabled check
/// reads in the current state, transitively through
/// operator definitions (primed reads are the solver's
/// targets, not current reads). The enabled result is
/// cached per distinct tuple of these values: a
/// refinement's abstract action reads only the mapped
/// state, which repeats across many concrete states
/// (TestGraphs), and re-solving it per state dominated
/// the check. Nil when the check can observe more than
/// the current state (TLC runtime, randomness): the
/// result must not be cached at all. A definition body
/// resolves its free names in the definition's scope,
/// not the caller's binder scope, so expanding one
/// resets the bound set to its parameters.
func formulaFairnessReadVariables(
    _ instance: FormulaFairness.Instance,
    model: AnalyzedModel, operators: OperatorTable
) -> [String]? {
    let variableNames = Set(model.variables.map(\.name))
    let uncacheableNames = impureNames.union([
        "RandomElement", "RandomSubset",
        "RandomSetOfSubsets", "RandomSubsetSet",
        "TestRandomSetOfSubsets", "TLCEvalDefinition",
    ])
    func isUncacheable(_ name: String) -> Bool {
        let plain = name.split(separator: "!")
            .last.map(String.init) ?? name
        return uncacheableNames.contains(plain)
    }
    var result: Set<String> = []
    var uncacheable = false
    func walk(
        _ expr: Expr, bound: Set<String>, visited: Set<String>
    ) {
        switch expr.kind {
        case .prime(let inner):
            // Primed reads are solver targets, but an
            // impure name under the prime (TLCGet' and
            // the like) still observes the run.
            walkImpure(inner, visited: visited)
        case .identifier(let name):
            if isUncacheable(name) { uncacheable = true }
            if variableNames.contains(name), !bound.contains(name) {
                result.insert(name)
            } else if !bound.contains(name),
                      !visited.contains(name),
                      let definition = operators[name],
                      definition.parameters.isEmpty {
                walk(
                    definition.expression, bound: [],
                    visited: visited.union([name]))
            }
        case .functionCall(let name, let arguments):
            if isUncacheable(name) { uncacheable = true }
            for argument in arguments {
                walk(argument.value, bound: bound, visited: visited)
            }
            if !bound.contains(name),
               !visited.contains(name),
               let definition = operators[name],
               definition.parameters.count == arguments.count {
                walk(
                    definition.expression,
                    bound: Set(
                        definition.parameters.map(\.name)),
                    visited: visited.union([name]))
            }
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            for binder in binders {
                walk(binder.domain, bound: bound, visited: visited)
            }
            walk(
                body,
                bound: bound.union(binders.flatMap(\.boundNames)),
                visited: visited)
        case .setBuilder(let element, let binders, let predicate):
            for binder in binders {
                walk(binder.domain, bound: bound, visited: visited)
            }
            let inner = bound.union(binders.flatMap(\.boundNames))
            walk(element, bound: inner, visited: visited)
            if let predicate {
                walk(predicate, bound: inner, visited: visited)
            }
        case .choose(let binder, let body):
            walk(binder.domain, bound: bound, visited: visited)
            walk(
                body, bound: bound.union(binder.boundNames),
                visited: visited)
        case .letIn(let bindings, let body):
            let names = bound.union(bindings.map(\.name))
            for binding in bindings {
                walk(
                    binding.value,
                    bound: names.union(binding.parameters),
                    visited: visited)
            }
            walk(body, bound: names, visited: visited)
        case .lambda(let parameters, let body):
            walk(
                body, bound: bound.union(parameters),
                visited: visited)
        default:
            for child in expressionChildren(of: expr) {
                walk(child, bound: bound, visited: visited)
            }
        }
    }
    func walkImpure(_ expr: Expr, visited: Set<String>) {
        switch expr.kind {
        case .identifier(let name):
            if isUncacheable(name) { uncacheable = true }
            if !visited.contains(name),
               let definition = operators[name],
               definition.parameters.isEmpty {
                walkImpure(
                    definition.expression,
                    visited: visited.union([name]))
            }
        case .functionCall(let name, let arguments):
            if isUncacheable(name) { uncacheable = true }
            for argument in arguments {
                walkImpure(argument.value, visited: visited)
            }
            if !visited.contains(name),
               let definition = operators[name],
               definition.parameters.count == arguments.count {
                walkImpure(
                    definition.expression,
                    visited: visited.union([name]))
            }
        default:
            for child in expressionChildren(of: expr) {
                walkImpure(child, visited: visited)
            }
        }
    }
    walk(
        instance.enabledAction ?? instance.action,
        bound: [], visited: [])
    walk(instance.subscriptExpression, bound: [], visited: [])
    if let enabledSubscript = instance.enabledSubscript {
        walk(enabledSubscript, bound: [], visited: [])
    }
    if uncacheable { return nil }
    return model.variables.map(\.name).filter {
        result.contains($0)
    }
}

/// The state-variable indices a fairness/assumption
/// subscript reads, when it is a variable or a tuple
/// of variables (through parameterless definitions,
/// as `vars == <<a, b>>`): its value in a state is
/// then those slices, and comparing them needs no
/// environment build or evaluation per edge
/// (slice 162). Nil for any other shape, whose
/// evaluation -- and its exact failure -- stays.
func subscriptVariableIndices(
    _ expression: Expr, model: AnalyzedModel,
    operators: OperatorTable
) -> [Int]? {
    // Linear in the variable count, which is small:
    // building a name dictionary per edge cost more
    // than the evaluation this replaces.
    func indexByName(_ name: String) -> Int? {
        model.variables.firstIndex { $0.name == name }
    }
    func flatten(
        _ expr: Expr, depth: Int, visited: Set<String>
    ) -> [Int]? {
        guard depth < 100 else { return nil }
        switch expr.kind {
        case .identifier(let name):
            if let index = indexByName(name) {
                return [index]
            }
            guard !visited.contains(name),
                  let definition = operators[name],
                  definition.parameters.isEmpty
            else { return nil }
            return flatten(
                definition.expression, depth: depth + 1,
                visited: visited.union([name]))
        case .arrayLiteral(let elements):
            var indices: [Int] = []
            for element in elements {
                guard let part = flatten(
                    element, depth: depth + 1,
                    visited: visited)
                else { return nil }
                indices += part
            }
            return indices
        case .tupleLiteral(let arguments):
            var indices: [Int] = []
            for argument in arguments {
                guard let part = flatten(
                    argument.value, depth: depth + 1,
                    visited: visited)
                else { return nil }
                indices += part
            }
            return indices
        case .label(_, let body):
            return flatten(
                body, depth: depth + 1, visited: visited)
        default:
            return nil
        }
    }
    return flatten(expression, depth: 0, visited: [])
}

/// Whether the subscript slices differ between the
/// two states (see `subscriptVariableIndices`).
func subscriptChanged(
    _ indices: [Int], before: [Value], after: [Value]
) -> Bool {
    indices.contains { before[$0] != after[$0] }
}

/// The step-predicate environment: the after state
/// plainly, the before state under `before.<name>`
/// (bound by interned id, slice 162).
func stepEnvironment(
    model: AnalyzedModel, before: [Value], after: [Value]
) -> Environment {
    var environment = environment(for: after, model: model)
    let beforeIDs = model.beforeVariableIDs.count
        == model.variables.count
        ? model.beforeVariableIDs
        : model.variables.map {
            NameInterner.id(for: "before.\($0.name)")
        }
    for (id, value) in zip(beforeIDs, before) {
        environment.set(value, forID: id)
    }
    return environment
}

/// Whether a step takes a formula: the step form holds and
/// the subscript value changes. Also the `<<A>>_e` step test
/// for action-diamond temporal properties.
func formulaStepTaken(
    step: Expr, subscriptExpression: Expr,
    model: AnalyzedModel, before: [Value], after: [Value],
    operators: OperatorTable
) -> (taken: Bool, crash: String?) {
    var operators = operators
    let variableNames = model.variables.map(\.name)
    do throws(TLAError) {
        let indices = subscriptVariableIndices(
            subscriptExpression, model: model,
            operators: operators)
        if let indices {
            guard subscriptChanged(
                indices, before: before, after: after)
            else { return (false, nil) }
        } else {
            var beforeEnvironment = environment(
                for: before, model: model)
            let beforeValue = try evaluate(
                subscriptExpression,
                environment: &beforeEnvironment,
                operators: &operators,
                variables: variableNames)
            var afterEnvironment = environment(
                for: after, model: model)
            let afterValue = try evaluate(
                subscriptExpression,
                environment: &afterEnvironment,
                operators: &operators,
                variables: variableNames)
            guard beforeValue != afterValue else {
                return (false, nil)
            }
        }
        var stepEnvironment = stepEnvironment(
            model: model, before: before, after: after)
        let value = try evaluate(
            step, environment: &stepEnvironment,
            operators: &operators, variables: variableNames)
        guard case .bool(let holds) = value else {
            return (false, "fairness action formula did not "
                + "evaluate to Bool")
        }
        return (holds, nil)
    } catch {
        return (false, "fairness action formula crashed: "
            + crashMessage(error))
    }
}

/// Whether a step satisfies `[A]_e`: A holds, or e is
/// unchanged. For `<>[][A]_e` Spec assumptions, whose
/// fair cycles may only traverse such steps.
func formulaStepSatisfiesBox(
    step: Expr, subscriptExpression: Expr,
    model: AnalyzedModel, before: [Value], after: [Value],
    operators: OperatorTable
) -> (satisfies: Bool, crash: String?) {
    var operators = operators
    let variableNames = model.variables.map(\.name)
    do throws(TLAError) {
        let indices = subscriptVariableIndices(
            subscriptExpression, model: model,
            operators: operators)
        if let indices {
            if !subscriptChanged(
                indices, before: before, after: after)
            {
                return (true, nil)
            }
        } else {
            var beforeEnvironment = environment(
                for: before, model: model)
            let beforeValue = try evaluate(
                subscriptExpression,
                environment: &beforeEnvironment,
                operators: &operators,
                variables: variableNames)
            var afterEnvironment = environment(
                for: after, model: model)
            let afterValue = try evaluate(
                subscriptExpression,
                environment: &afterEnvironment,
                operators: &operators,
                variables: variableNames)
            if beforeValue == afterValue {
                return (true, nil)
            }
        }
        var stepEnvironment = stepEnvironment(
            model: model, before: before, after: after)
        let value = try evaluate(
            step, environment: &stepEnvironment,
            operators: &operators, variables: variableNames)
        guard case .bool(let holds) = value else {
            return (false, "spec assumption action formula did not "
                + "evaluate to Bool")
        }
        return (holds, nil)
    } catch {
        return (false, "spec assumption action formula crashed: "
            + crashMessage(error))
    }
}

func specAssumptionsSatisfied(
    model: AnalyzedModel, before: [Value], after: [Value],
    operators: OperatorTable
) -> (satisfies: Bool, crash: String?) {
    for assumption in model.specStepAssumptions {
        let result = formulaStepSatisfiesBox(
            step: assumption.step,
            subscriptExpression: assumption.subscriptExpression,
            model: model, before: before, after: after,
            operators: operators)
        if let crash = result.crash { return (false, crash) }
        if !result.satisfies { return (false, nil) }
    }
    return (true, nil)
}

/// A generator step's solutions from one before
/// state, solved once for every edge out of it
/// (slice 162): the after states' fingerprints,
/// and whether any of them changes the subscript
/// (the fairness-enabled answer). Per-edge taken /
/// satisfies then read off this set instead of
/// re-evaluating the step -- MCCRDT evaluated nine
/// `WF_vars(Gossip(n, o))` steps and the existential
/// Gossip assumption for every generated successor.
struct DerivedStepSolutions {
    let afterFingerprints: Set<StateFingerprint>
    let enabled: Bool
}

/// Why a derivation did not produce solutions:
/// `disable` marks a shape that will not derive
/// from any state (partial assignment, too many
/// solutions), so later states skip the solve; a
/// crashing right-hand side may be state-dependent
/// and keeps trying, with the per-edge evaluation
/// reporting the crash exactly as before.
enum DerivedStepResult {
    case derived(DerivedStepSolutions)
    case fallback(disable: Bool)
}

/// Names whose evaluation can observe or change
/// the run: a step mentioning one is never derived
/// (the per-edge evaluation keeps its effects).
private let derivationImpureNames: Set<String> = [
    "PrintT", "Print", "TLCGet", "TLCSet",
    "TLCGetOrDefault", "TLCGetAndSet", "TLCCache",
    "PickSuccessor", "Trace", "CounterExample",
    "ToTrace", "_Counts", "_PrintCounts", "_Track",
    "_CheckName", "_JsonTrace", "JsonSerialize",
    "ndJsonSerialize", "JsonDeserialize",
    "ndJsonDeserialize", "Serialize", "Deserialize",
    "Assert", "AssertEq", "AssertError",
    "RandomElement", "RandomSubset",
    "RandomSetOfSubsets", "RandomSubsetSet",
    "TestRandomSetOfSubsets", "TLCEvalDefinition",
]

/// Whether `expression` reads a plain state
/// variable (the after state, in step form) or an
/// impure name, expanding definition references:
/// a definition's free names resolve in its own
/// scope, so expanding one resets the bound set to
/// its parameters. `before.<variable>` reads are
/// the before state and do not count. An operator
/// parameter or a prime counts as unsafe: what
/// they read is not decided here.
private func readsAfterStateOrImpure(
    _ expression: Expr, bound: Set<String>,
    variables: Set<String>, operators: OperatorTable,
    visited: Set<String>, depth: Int
) -> Bool {
    guard depth < 100 else { return true }
    func unsafe(
        _ expr: Expr, bound: Set<String> = bound,
        visited: Set<String> = visited
    ) -> Bool {
        readsAfterStateOrImpure(
            expr, bound: bound, variables: variables,
            operators: operators, visited: visited,
            depth: depth + 1)
    }
    func plainName(_ name: String) -> String {
        name.split(separator: "!").last.map(String.init)
            ?? name
    }
    switch expression.kind {
    case .prime, .enabled:
        return true
    case .identifier(let name):
        if bound.contains(name) { return false }
        if derivationImpureNames.contains(plainName(name)) {
            return true
        }
        if variables.contains(name) { return true }
        if name.hasPrefix("before.") { return false }
        guard !visited.contains(name),
              let definition = operators[name],
              definition.parameters.isEmpty,
              definition.operatorParameters.isEmpty
        else { return false }
        return unsafe(
            definition.expression, bound: [],
            visited: visited.union([name]))
    case .functionCall(let name, let arguments):
        if arguments.contains(where: { unsafe($0.value) }) {
            return true
        }
        if bound.contains(name) { return false }
        if derivationImpureNames.contains(plainName(name)) {
            return true
        }
        // A builtin reads only its arguments; a
        // parameter-count mismatch crashes evaluation
        // either way. An operator-parameter definition
        // is not expanded here and counts unsafe.
        guard let definition = operators[name] else {
            return false
        }
        guard definition.operatorParameters.isEmpty else {
            return true
        }
        guard !visited.contains(name),
              definition.parameters.count == arguments.count
        else { return false }
        return unsafe(
            definition.expression,
            bound: Set(definition.parameters.map(\.name)),
            visited: visited.union([name]))
    case .quantified(_, let binders, let body),
         .functionConstructor(let binders, let body):
        if binders.contains(where: { unsafe($0.domain) }) {
            return true
        }
        return unsafe(
            body,
            bound: bound.union(binders.flatMap(\.boundNames)))
    case .setBuilder(let element, let binders, let predicate):
        var inner = bound
        for binder in binders {
            if unsafe(binder.domain, bound: inner) {
                return true
            }
            inner.formUnion(binder.boundNames)
        }
        if unsafe(element, bound: inner) { return true }
        return predicate.map { unsafe($0, bound: inner) }
            ?? false
    case .choose(let binder, let body):
        if unsafe(binder.domain) { return true }
        return unsafe(
            body, bound: bound.union(binder.boundNames))
    case .letIn(let bindings, let body):
        let names = bound.union(bindings.map(\.name))
        for binding in bindings {
            if !binding.operatorParameters.isEmpty {
                return true
            }
            if unsafe(
                binding.value,
                bound: names.union(binding.parameters))
            {
                return true
            }
        }
        return unsafe(body, bound: names)
    case .lambda(let parameters, let body):
        return unsafe(body, bound: bound.union(parameters))
    case .except(let base, let updates):
        if unsafe(base) { return true }
        for update in updates {
            for component in update.path {
                if case .key(let key) = component,
                   unsafe(key)
                {
                    return true
                }
            }
            if unsafe(update.value, bound: bound.union(["@"])) {
                return true
            }
        }
        return false
    case .allSatisfy(let base, let predicate):
        return unsafe(base)
            || unsafe(predicate, bound: bound.union(["$0"]))
    default:
        return expressionChildren(of: expression)
            .contains { unsafe($0) }
    }
}

/// Whether a step predicate is a generator: an
/// existential, disjunction, or conjunction of
/// equalities assigning a plain variable from an
/// expression reading only the before state (and
/// binders/constants) and before-state guards,
/// possibly under a LET whose
/// bindings likewise read no after state. For
/// such a step, evaluating it against an after
/// state decides exactly whether that state is
/// one of the solutions the predicate solver
/// enumerates from the before state, and a crash
/// in a right-hand side crashes that enumeration
/// too -- so the caller falls back on a solve
/// crash and the per-edge evaluation reports it.
func isGeneratorStep(
    _ step: Expr, model: AnalyzedModel,
    operators: OperatorTable
) -> Bool {
    let variables = Set(model.variables.map(\.name))
    func readsAfter(_ expr: Expr, bound: Set<String>) -> Bool {
        readsAfterStateOrImpure(
            expr, bound: bound, variables: variables,
            operators: operators, visited: [], depth: 0)
    }
    func generator(_ expr: Expr, bound: Set<String>) -> Bool {
        switch expr.kind {
        case .binary(.and, let left, let right):
            // A conjunct reading only the before
            // state is a guard: the solver filters
            // solutions by it, as evaluation would.
            func conjunct(_ part: Expr) -> Bool {
                generator(part, bound: bound)
                    || !readsAfter(part, bound: bound)
            }
            return conjunct(left) && conjunct(right)
        case .binary(.or, let left, let right):
            return generator(left, bound: bound)
                && generator(right, bound: bound)
        case .binary(.equal, let left, let right):
            func assigns(
                _ target: Expr, from value: Expr
            ) -> Bool {
                guard case .identifier(let name)
                    = target.kind,
                    variables.contains(name),
                    !bound.contains(name)
                else { return false }
                return !readsAfter(value, bound: bound)
            }
            return assigns(left, from: right)
                || assigns(right, from: left)
        case .quantified(false, let binders, let body):
            if binders.contains(where: {
                readsAfter($0.domain, bound: bound)
            }) {
                return false
            }
            return generator(
                body,
                bound: bound.union(
                    binders.flatMap(\.boundNames)))
        case .letIn(let bindings, let body):
            let names = bound.union(bindings.map(\.name))
            for binding in bindings {
                if !binding.operatorParameters.isEmpty
                    || readsAfter(
                        binding.value,
                        bound: names.union(
                            binding.parameters))
                {
                    return false
                }
            }
            return generator(body, bound: names)
        case .label(_, let body):
            return generator(body, bound: bound)
        default:
            return false
        }
    }
    return generator(step, bound: [])
}

/// Solve a generator step once from `before`: every
/// solution must assign every variable (a partial
/// assignment leaves the after state open, so
/// taken cannot be read off it), and the solution
/// count is capped -- an existential over a large
/// domain enumerates here what per-edge evaluation
/// short-circuited, so past the cap the caller
/// disables derivation for this step.
func derivedStepSolutions(
    step: Expr, subscriptIndices: [Int],
    model: AnalyzedModel, before: [Value],
    operators: OperatorTable
) -> DerivedStepResult {
    var environment = model.constantEnvironment
    let beforeIDs = model.beforeVariableIDs.count
        == model.variables.count
        ? model.beforeVariableIDs
        : model.variables.map {
            NameInterner.id(for: "before.\($0.name)")
        }
    for (id, value) in zip(beforeIDs, before) {
        environment.set(value, forID: id)
    }
    var solver = PredicateSolver(
        variables: model.variables.map(\.name),
        operators: operators, primed: false)
    let solutions: [[String: Value]]
    do throws(TLAError) {
        solutions = try solver.solve(
            step, environment: environment, bound: [],
            assignment: [:], domains: [:], depth: 0)
    } catch {
        return .fallback(disable: false)
    }
    guard solutions.count <= 256 else {
        return .fallback(disable: true)
    }
    var fingerprints: Set<StateFingerprint> = []
    var enabled = false
    for solution in solutions {
        var after: [Value] = []
        after.reserveCapacity(model.variables.count)
        for variable in model.variables {
            guard let value = solution[variable.name]
            else { return .fallback(disable: true) }
            after.append(value)
        }
        fingerprints.insert(stateFingerprint(of: after))
        if subscriptChanged(
            subscriptIndices, before: before, after: after)
        {
            enabled = true
        }
    }
    return .derived(DerivedStepSolutions(
        afterFingerprints: fingerprints, enabled: enabled))
}

/// Reconstructed state bodies, cached across trace builds so a
/// liveness prefix walk does not replay shared ancestors per
/// node. Only the serial commit/report/liveness phases touch
/// it — worker threads never build traces — so the unchecked
/// conformance is sound; the cache is bounded and cleared
/// rather than allowed to re-retain the whole graph.
final class ReplayCache: @unchecked Sendable {
    var states: [Int: [Value]] = [:]
    var operators: OperatorTable?
    var variableIndexByName: [String: Int]?
}

/// The explored state graph, with everything liveness checking
/// needs: edges, the fair action instances enabled (with a
/// variable-changing step) in each state, and whether any
/// action is enabled at all.
///
/// State bodies are not all retained. In a pure model
/// (`modelIsPureForParallelSearch`) with no `@refines`, a body
/// is dropped once its state is expanded: what stays per state
/// is the parent link (parent, action, and argument-combination
/// indices — arguments always come from the action's
/// combinations, so no call string or argument array is kept),
/// the depth, and the concrete state's 128-bit fingerprint.
/// Initial-state bodies and the unexpanded frontier stay. A
/// trace is reconstructed by replaying the parent chain from
/// the initial state, at each step generating the parent
/// instance's successors and taking the one whose concrete
/// fingerprint is the child's — exact even when one instance
/// has several successors (a relational `Next`) or a VIEW /
/// SYMMETRY merge kept a particular concrete representative.
/// Replay re-evaluates guards and assignments, which is why
/// impure models (anything that can observe the run-global
/// runtime, print, or do file IO) and `@refines` models (whose
/// mapped states are evaluated over the whole graph) retain
/// every body, as before.
///
/// Temporal predicate values are likewise evaluated at
/// insertion in a pure model and stored per state, so liveness
/// needs only the graph structure plus those values; a
/// predicate crash is recorded with its first state and
/// reported from the liveness phase, as before.
struct StateGraph {
    /// Distinct states explored so far.
    var count = 0
    /// Retained bodies by state index; nil where dropped.
    var bodies: [[Value]?] = []
    var depths: [Int] = []
    /// Parent state index, -1 for an initial state.
    var parents: [Int32] = []
    /// The action that produced the state, -1 for initial.
    var parentActions: [Int32] = []
    /// Index into that action's argument combinations.
    var parentCombinations: [Int32] = []
    /// Concrete-state fingerprints, aligned with the indices
    /// above; only filled when bodies are dropped.
    var concreteFingerprints: [StateFingerprint] = []
    /// Whether every body is retained (impure / `@refines`).
    var retainBodies = true
    /// Argument combinations per action, for replay and for
    /// deriving a parent call description.
    var combinationsByAction: [[[Value]]] = []
    var edges: [[GraphEdge]] = []
    /// Nil for states with no enabled fair instance (the common
    /// case in a safety-only search), so no set is allocated.
    var enabledFairInstances: [Set<ActionInstance>?] = []
    var hasEnabledAction: [Bool] = []
    var fairnessByInstance: [ActionInstance: Fairness] = [:]
    /// Temporal predicate values by predicate name, evaluated
    /// at insertion (pure models only); empty when bodies are
    /// retained and liveness evaluates from them instead.
    var temporalValues: [String: [Bool]] = [:]
    /// The first state where a temporal predicate crashed, and
    /// the crash message liveness reports for it.
    var temporalCrashes: [String: (index: Int, message: String)] = [:]
    let replayCache = ReplayCache()

    /// The call that produced a state, derived from its parent
    /// link; nil for an initial state.
    func parentCall(at index: Int, model: AnalyzedModel) -> String? {
        let actionIndex = Int(parentActions[index])
        guard actionIndex >= 0 else { return nil }
        let combination = Int(parentCombinations[index])
        return model.actions[actionIndex].callDescription(
            arguments: combinationsByAction[actionIndex][combination])
    }

    /// A state's concrete body: retained, or reconstructed by
    /// replaying its parent chain from the initial state.
    func stateBody(at index: Int, model: AnalyzedModel) -> [Value] {
        if let body = bodies[index] { return body }
        if let cached = replayCache.states[index] { return cached }
        // The chain from the initial state down to `index`.
        var chain: [Int] = []
        var current = index
        while true {
            chain.append(current)
            let parent = Int(parents[current])
            if parent < 0 { break }
            current = parent
        }
        chain.reverse()
        let cache = replayCache
        if cache.operators == nil {
            cache.operators = model.operatorTable
            cache.variableIndexByName = Dictionary(
                uniqueKeysWithValues: model.variables.enumerated().map {
                    ($0.element.name, $0.offset)
                })
        }
        var operators = cache.operators ?? [:]
        let variableIndexByName = cache.variableIndexByName ?? [:]
        let variableNames = model.variables.map(\.name)
        // The initial body is always retained.
        var state = bodies[chain[0]] ?? []
        for node in chain.dropFirst() {
            if let cached = cache.states[node] {
                state = cached
                continue
            }
            let actionIndex = Int(parentActions[node])
            let action = model.actions[actionIndex]
            let combination =
                combinationsByAction[actionIndex][
                    Int(parentCombinations[node])]
            var expansionEnvironment = environment(
                for: state, model: model)
            let steps = successors(
                of: state, action: action, model: model,
                combinations: [combination],
                environment: &expansionEnvironment,
                operators: &operators,
                variableIndexByName: variableIndexByName,
                variableNames: variableNames,
                deferPickSuccessor: false)
            // The child is the successor whose concrete
            // fingerprint matches; a pure model replays
            // deterministically, so it is always among them.
            let target = concreteFingerprints[node]
            let found = steps.first {
                $0.state.map { stateFingerprint(of: $0) == target }
                    ?? false
            }?.state ?? steps.first { $0.state != nil }?.state ?? state
            state = found
            if cache.states.count > 16_384 {
                cache.states.removeAll()
            }
            cache.states[node] = state
        }
        return state
    }

    func traceSteps(
        to nodeIndex: Int, model: AnalyzedModel
    ) -> [TraceStep] {
        var chain: [Int] = []
        var current = nodeIndex
        while true {
            chain.append(current)
            let parent = Int(parents[current])
            if parent < 0 { break }
            current = parent
        }
        return chain.reversed().map { index in
            TraceStep(
                action: parentCall(at: index, model: model),
                state: displayState(
                    stateBody(at: index, model: model), model: model)
            )
        }
    }

    func traceStep(
        nodeIndex: Int, action: String?, model: AnalyzedModel
    ) -> TraceStep {
        TraceStep(
            action: action,
            state: displayState(
                stateBody(at: nodeIndex, model: model), model: model)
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
    var environment = Environment(model.constantValues)
    for (variable, value) in zip(model.variables, state) {
        environment[variable.name] = value
    }
    do {
        let value = try evaluate(
            alias, environment: environment,
            operators: model.operatorTable,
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
                if let range = text.firstRange(of: "%s") {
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
    model: AnalyzedModel, maxStates: Int, checkDeadlock: Bool,
    options: CheckOptions = CheckOptions()
) throws(TLAError) -> CheckResult {
    let runtime = TLCRuntime.shared
    runtime.specVariables = model.variables.map(\.name)
    runtime.specActions = model.actions.map(\.name)
    runtime.specInits = model.specInitName.map { [$0] } ?? []
    runtime.specInvariants = model.invariants.map(\.name)
    runtime.specConstraints = model.constraints + model.actionConstraints
    runtime.specProperties = model.temporalProperties.map(\.name)
        + model.actionProperties
    // CLI -D values seed the properties; one set by the model
    // during ASSUME evaluation wins for the same key.
    runtime.defines = options.defines.merging(runtime.defines) { $1 }
    runtime.simulating = options.simulation != nil
    runtime.workerID = 1
    guard options.workers >= 1 else {
        throw TLAError.semantic(
            line: nil,
            message: "-workers must be positive, got \(options.workers)")
    }
    if let depth = options.depthFirstDepth {
        guard depth >= 2 else {
            throw TLAError.semantic(
                line: nil,
                message: "-dfid \(depth) enters no iteration "
                    + "(TLC exits 255); the depth must be at least 2")
        }
        guard model.temporalProperties.isEmpty,
              !refinementContexts(for: model).contains(
                  where: { $0.hasTemporalProperties })
        else {
            throw TLAError.semantic(
                line: nil,
                message: "-dfid does not support liveness properties")
        }
    }
    if model.assumeOnly, options.simulation == nil {
        return evaluatePostconditions(
            model: model,
            result: .noViolationExhausted(exploredStates: 0),
            continueAfterViolation: options.continueAfterViolation)
    }
    runtime.coverage = options.coverage
    runtime.toolMode = options.toolMode
    let effectiveDeadlock = options.deadlockChecking ?? checkDeadlock
    runtime.configRecord = configRecord(
        options: options, deadlock: effectiveDeadlock)
    // The search evaluates the prepared model (constant folding
    // and small-operator inlining, PreparedModel.swift);
    // postconditions still see the model as written.
    let prepared = preparedForChecking(model)
    let result: CheckResult
    if let simulation = options.simulation {
        result = runSimulation(
            model: prepared, maxStates: maxStates,
            checkDeadlock: effectiveDeadlock, options: options,
            simulation: simulation
        )
    } else {
        result = try runCheckSearch(
            model: prepared, maxStates: maxStates,
            checkDeadlock: effectiveDeadlock, options: options
        )
    }
    return evaluatePostconditions(
        model: model, result: result,
        continueAfterViolation: options.continueAfterViolation)
}

/// `TLCGet("config")`: the run's configuration record, with TLC's
/// fields per mode. Breadth-first search (and -dfid, which shares
/// its record) has install/mode/deadlock/seed/fingerprint/worker;
/// simulation replaces fingerprint with traces/depth/aril/sched.
/// Seed and aril are strings, as in TLC. The install and
/// fingerprint values are this implementation's own.
func configRecord(options: CheckOptions, deadlock: Bool = true) -> Value {
    func field(_ name: String, _ value: Value) -> DictionaryEntry {
        DictionaryEntry(key: .string(name), value: value)
    }
    var fields: [DictionaryEntry] = [
        field("install", .string("tla-swift")),
        field(
            "mode",
            .string(
                options.simulation.map {
                    $0.generate ? "generate" : "simulate"
                } ?? "bfs"
            )
        ),
        field("deadlock", .bool(deadlock)),
        field("seed", .string("\(options.seed)")),
        field("worker", .int(1)),
    ]
    if let simulation = options.simulation {
        fields.append(field("traces", .int(simulation.traces)))
        fields.append(field("depth", .int(simulation.depth)))
        // TLC's config record is built before the aril is read, so
        // it always reports "0" there (a flagged TLC bug the corpus
        // records; the value is harmless either way).
        fields.append(field("aril", .string("0")))
        fields.append(field(
            "sched",
            .string(simulation.reinforcementLearning ? "rl" : "random")))
    } else {
        // Int64 arithmetic: the multiplier does not fit a
        // 32-bit Int (the wasm32 playground build), and the
        // reported string must not depend on Int's width.
        fields.append(field(
            "fingerprint",
            .string("\(Int64(options.seed) &* 2_654_435_761)")))
    }
    return .dictionary(fields)
}

/// `.cfg` POSTCONDITIONs run after the search, whatever its
/// outcome, with no state: reading a variable is an evaluation
/// failure (a crash result), a false postcondition is reported only
/// when the search itself found nothing worse, and `CounterExample`
/// / registers / statistics describe the finished run. Level is 0.
private func evaluatePostconditions(
    model: AnalyzedModel, result: CheckResult,
    continueAfterViolation: Bool = false
) -> CheckResult {
    let runtime = TLCRuntime.shared
    runtime.level = 0
    runtime.workerID = 0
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
    let operators = model.operatorTable
    for name in model.postconditions {
        do throws(TLAError) {
            let value: Value
            if name == "_JsonTrace", !operators.contains(name: name) {
                value = try evaluate(
                    Expr(.functionCall(name: "_JsonTrace", arguments: []), line: 0),
                    environment: Environment(model.constantValues),
                    operators: operators,
                    variables: model.variables.map(\.name)
                )
            } else if let predicate = operators[name] {
                value = try evaluate(
                    predicate.expression,
                    environment: Environment(model.constantValues),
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
                case .violated where continueAfterViolation,
                     .actionViolated where continueAfterViolation:
                    // Under -continue TLC records no violation, so
                    // a false postcondition alone sets the outcome.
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

/// Whether anything in the model can read the runtime behavior
/// trace: the `Trace` identifier, or `PickSuccessor` (whose
/// no-behavior signal is an empty trace). Building the trace is
/// O(depth) per state and per new successor, which dominated the
/// conformance benchmarks once `Trace` support landed; a model
/// that never mentions either name cannot observe it, so the
/// search skips building it. A user operator shadowing either
/// name only costs the building, never correctness.
func modelReadsRuntimeTrace(_ model: AnalyzedModel) -> Bool {
    func isTraceName(_ name: String) -> Bool {
        let plain = name.split(separator: "!").last.map(String.init) ?? name
        return plain == "Trace" || plain == "PickSuccessor"
    }
    func reads(_ expression: Expr) -> Bool {
        switch expression.kind {
        case .literal, .memberAccess, .nilLiteral, .trap:
            return false
        case .identifier(let name):
            return isTraceName(name)
        case .functionCall(let name, let arguments):
            return isTraceName(name)
                || arguments.contains { reads($0.value) }
        case .unary(_, let inner), .unwrap(let inner),
             .tail(let inner), .prime(let inner),
             .unchanged(let inner), .always(let inner),
             .eventually(let inner), .enabled(let inner):
            return reads(inner)
        case .binary(_, let left, let right),
             .coalesce(let left, let right),
             .leadsTo(let left, let right):
            return reads(left) || reads(right)
        case .dictionaryLiteral(let entries):
            return entries.contains { reads($0.key) || reads($0.value) }
        case .index(let base, let key), .tlaIndex(let base, let key):
            return reads(base) || reads(key)
        case .dictionaryUpdate(let base, let key, let value),
             .arrayUpdate(let base, let key, let value):
            return reads(base) || reads(key) || reads(value)
        case .arrayLiteral(let elements), .setLiteral(let elements):
            return elements.contains(where: reads)
        case .tupleLiteral(let elements):
            return elements.contains { reads($0.value) }
        case .member(let base, _):
            return reads(base)
        case .call(let base, _, let arguments):
            return reads(base) || arguments.contains(where: reads)
        case .allSatisfy(let base, let predicate):
            return reads(base) || reads(predicate)
        case .append(let base, let element),
             .setInsert(let base, let element),
             .setRemove(let base, let element):
            return reads(base) || reads(element)
        case .conditional(let condition, let then, let otherwise):
            return reads(condition) || reads(then) || reads(otherwise)
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            return binders.contains { reads($0.domain) } || reads(body)
        case .setBuilder(let element, let binders, let predicate):
            return reads(element)
                || binders.contains { reads($0.domain) }
                || predicate.map(reads) == true
        case .functionSet(let domain, let codomain):
            return reads(domain) || reads(codomain)
        case .recordSet(let fields):
            return fields.contains { reads($0.domain) }
        case .except(let base, let updates):
            return reads(base) || updates.contains { update in
                update.path.contains { component in
                    if case .key(let key) = component { return reads(key) }
                    return false
                } || reads(update.value)
            }
        case .choose(let binder, let body):
            return reads(binder.domain) || reads(body)
        case .letIn(let bindings, let body):
            return bindings.contains { reads($0.value) } || reads(body)
        case .actionBox(let body, let subscriptExpression, _),
             .actionDiamond(let body, let subscriptExpression):
            return reads(body) || reads(subscriptExpression)
        case .fairness(_, let subscriptExpression, let action):
            return reads(subscriptExpression) || reads(action)
        case .lambda(_, let body):
            return reads(body)
        case .label(_, let body):
            return reads(body)
        case .subexpression(let base, _):
            return reads(base)
        case .subexpressionApply(let base, let arguments):
            return reads(base) || arguments.contains { reads($0) }
        case .actionCompose(let left, let right):
            return reads(left) || reads(right)
        case .enumCase(_, _, let arguments):
            return arguments.contains { reads($0.value) }
        case .enumPayload(let base, _, _),
             .enumCaseMatch(let base, _, _):
            return reads(base)
        }
    }
    if model.allOperators.contains(where: { reads($0.expression) }) {
        return true
    }
    if model.invariants.contains(where: { reads($0.expression) }) {
        return true
    }
    if let alias = model.aliasExpression, reads(alias) { return true }
    return model.actions.contains { action in
        action.paths.contains { path in
            path.guards.contains(where: reads)
                || path.primeConstraints.contains(where: reads)
                || path.assignments.contains { reads($0.value) }
                || path.bindings.contains { reads($0.value) }
        }
    }
}

/// Names whose evaluation can observe or mutate the run-global
/// TLC runtime, print, or touch the file system. A model
/// mentioning any of them (in any operator, invariant, action,
/// or alias expression, reachable or not) is not pure: its
/// semantics are defined by the serial evaluation order, so the
/// parallel search refuses it and the serial search runs exactly
/// as before. The scan is deliberately conservative — a user
/// operator shadowing one of these names also falls back.
let impureNames: Set<String> = [
    "PrintT", "Print", "TLCGet", "TLCSet", "TLCGetOrDefault",
    "TLCGetAndSet", "TLCCache", "PickSuccessor", "Trace",
    "CounterExample", "ToTrace", "_Counts", "_PrintCounts",
    "_Track", "_CheckName", "_JsonTrace", "JsonSerialize",
    "ndJsonSerialize", "JsonDeserialize", "ndJsonDeserialize",
    "Serialize", "Deserialize",
]

/// Whether evaluating anything in the model can depend on more
/// than the state it is evaluated in. Pure models evaluate to
/// the same value on any thread in any order, which is what the
/// parallel level expansion relies on; everything else about
/// the search (dedup, insertion order, reporting) stays serial
/// in the commit phase either way.
func modelIsPureForParallelSearch(_ model: AnalyzedModel) -> Bool {
    func isImpureName(_ name: String) -> Bool {
        let plain = name.split(separator: "!").last.map(String.init) ?? name
        return impureNames.contains(plain)
    }
    func mentionsImpure(_ expression: Expr) -> Bool {
        switch expression.kind {
        case .identifier(let name):
            return isImpureName(name)
        case .functionCall(let name, _):
            if isImpureName(name) { return true }
        case .except(_, let updates):
            // EXCEPT path keys are not in expressionChildren.
            for update in updates {
                for component in update.path {
                    if case .key(let key) = component,
                       mentionsImpure(key) { return true }
                }
            }
        default:
            break
        }
        return expressionChildren(of: expression).contains {
            mentionsImpure($0)
        }
    }
    if model.allOperators.contains(where: { mentionsImpure($0.expression) }) {
        return false
    }
    if model.invariants.contains(where: { mentionsImpure($0.expression) }) {
        return false
    }
    if let alias = model.aliasExpression, mentionsImpure(alias) {
        return false
    }
    return !model.actions.contains { action in
        action.paths.contains { path in
            path.guards.contains(where: mentionsImpure)
                || path.primeConstraints.contains(where: mentionsImpure)
                || path.assignments.contains { mentionsImpure($0.value) }
                || path.bindings.contains { mentionsImpure($0.value) }
        }
    }
}

/// One generated successor with every pure evaluation the commit
/// phase needs, computed on a worker thread. Fields the serial
/// search would not evaluate for this successor (the invariant
/// of a merged successor, say) are either left unevaluated
/// (`invariantEvaluated` false, evaluated serially at commit if
/// the successor turns out new after all) or computed and
/// ignored at commit; purity makes the extra evaluation
/// unobservable.
private struct ParallelSuccessor {
    var combination: Int
    var state: [Value]?
    var crash: String?
    var identityFingerprint: StateFingerprint?
    /// The concrete state's fingerprint, for trace replay;
    /// only computed when bodies are dropped.
    var concreteFingerprint: StateFingerprint?
    var identityCrash: String?
    /// First occurrence of its identity in commit order and not
    /// already in the graph: the serial search evaluates the
    /// invariant, constraint, and state `_POSSIBLE` predicates
    /// for such a successor, so the workers do too.
    var candidateNew = false
    var invariantEvaluated = false
    var invariantViolation: (name: String, isProperty: Bool)?
    var invariantCrash: String?
    var constraintEvaluated = false
    var constraintHolds = true
    var constraintCrash: String?
    var actionConstraintPruned = false
    var actionConstraintCrash: String?
    var actionPropertyViolation: String?
    var actionPropertyCrash: (name: String, message: String)?
    var possibleWitnesses: [String] = []
    var possibleTransitionWitnesses: [String] = []
    var infiniteName: String?
}

/// One parallel map over `0..<count`: workers grab indices
/// dynamically for load balance and store results by index, so
/// the output order is the input order regardless of completion
/// order. `work` must be safe to run concurrently — the
/// parallel search only maps pure models, whose evaluation
/// touches no shared mutable state. Worker threads carry the
/// same large stack the public entry points run on, because
/// evaluation recursion depth is a property of the model, not
/// the thread.
private final class ParallelMapBox<Output>: @unchecked Sendable {
    let lock = CoreLock()
    var nextIndex = 0
    var results: [Output?]
    let chunkSize: Int
    let count: Int
    let work: (Int) -> Output
    init(count: Int, workers: Int, work: @escaping (Int) -> Output) {
        self.count = count
        results = Array(repeating: nil, count: count)
        // Grabbing one index at a time makes the lock the
        // bottleneck on wide levels; chunks keep dynamic load
        // balance with far fewer lock acquisitions.
        chunkSize = max(1, count / (workers * 16))
        self.work = work
    }
    func run() {
        while true {
            lock.lock()
            let start = nextIndex
            nextIndex += chunkSize
            lock.unlock()
            guard start < count else { return }
            let end = min(start + chunkSize, count)
            var outputs: [Output] = []
            outputs.reserveCapacity(end - start)
            for index in start..<end {
                outputs.append(work(index))
            }
            lock.lock()
            for (offset, output) in outputs.enumerated() {
                results[start + offset] = output
            }
            lock.unlock()
        }
    }
}

#if os(WASI)
/// The WASI pool: no worker threads exist there (see
/// `threadingAvailable`), and the search only reaches the
/// pool with one worker, so mapping is the serial run.
/// Keeping the shape lets the search code stay one path.
private final class ParallelWorkerPool: @unchecked Sendable {
    let workers: Int

    init(workers: Int) {
        self.workers = workers
    }

    func map<Output>(
        count: Int, work: @escaping (Int) -> Output
    ) -> [Output] {
        guard count > 0 else { return [] }
        let box = ParallelMapBox(count: count, workers: workers, work: work)
        box.run()
        return box.results.map { $0! }
    }

    func shutdown() {}
}
#else
/// A pool of worker threads reused across every level and phase
/// of one search, so thread creation (and its 512 MiB stack
/// mapping) is paid once, not per level. The calling thread
/// participates as one of the workers.
private final class ParallelWorkerPool: @unchecked Sendable {
    let workers: Int
    private let condition = NSCondition()
    private var job: (@Sendable () -> Void)?
    private var generation = 0
    private var finishedWorkers = 0
    private var isShutdown = false

    init(workers: Int) {
        self.workers = workers
        for worker in 1..<workers {
            let thread = Thread { [weak self] in
                self?.workerLoop()
            }
            thread.stackSize = 512 << 20
            thread.name = "tla-swift search worker \(worker)"
            thread.start()
        }
    }

    private func workerLoop() {
        var seenGeneration = 0
        while true {
            condition.lock()
            while !isShutdown, generation == seenGeneration {
                condition.wait()
            }
            if isShutdown {
                condition.unlock()
                return
            }
            seenGeneration = generation
            let current = job!
            condition.unlock()
            current()
            condition.lock()
            finishedWorkers += 1
            condition.broadcast()
            condition.unlock()
        }
    }

    func map<Output>(
        count: Int, work: @escaping (Int) -> Output
    ) -> [Output] {
        guard count > 0 else { return [] }
        let box = ParallelMapBox(count: count, workers: workers, work: work)
        guard min(workers, count) > 1 else {
            box.run()
            return box.results.map { $0! }
        }
        condition.lock()
        job = { box.run() }
        generation += 1
        finishedWorkers = 0
        condition.broadcast()
        condition.unlock()
        box.run()
        condition.lock()
        while finishedWorkers < workers - 1 {
            condition.wait()
        }
        condition.unlock()
        return box.results.map { $0! }
    }

    func shutdown() {
        condition.lock()
        isShutdown = true
        condition.broadcast()
        condition.unlock()
    }
}
#endif

private func runCheckSearch(
    model: AnalyzedModel, maxStates: Int, checkDeadlock: Bool,
    options: CheckOptions = CheckOptions()
) throws(TLAError) -> CheckResult {
    // Computed once: operatorTable builds a table, and the
    // argument combinations and variable indices are fixed for the
    // whole search. Rebuilding any of them per state or per successor
    // dominated the conformance benchmarks.
    var operators = model.operatorTable
    let variableNames = model.variables.map(\.name)
    // Permutation lookup tables, built once for the whole
    // search (canonicalisation runs per successor).
    let preparedPermutations = model.symmetryPermutations
        .map(PreparedPermutation.init)
    let refinements = refinementContexts(for: model)
    let hasTemporal = !model.temporalProperties.isEmpty
        || refinements.contains { $0.hasTemporalProperties }
    let trackTrace = modelReadsRuntimeTrace(model)
    let combinationsByAction = model.actions.map {
        argumentCombinations($0.parameters)
    }
    let variableIndexByName = Dictionary(
        uniqueKeysWithValues: model.variables.enumerated().map {
            ($0.element.name, $0.offset)
        }
    )
    func evaluatePredicate(
        named name: String, in state: borrowing [Value],
        environment providedEnvironment: Environment? = nil
    ) -> (holds: Bool?, crash: String?) {
        guard let predicate = operators[name] else {
            return (nil, "unknown predicate '\(name)'")
        }
        // Local copies: helpers run on parallel workers too,
        // and trail mutations must not touch the shared table.
        var operators = operators
        var environment = providedEnvironment
            ?? environment(for: state, model: model)
        do throws(TLAError) {
            let value = try evaluate(
                predicate.expression,
                environment: &environment,
                operators: &operators,
                variables: variableNames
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
    func violatedInvariant(
        in state: borrowing [Value], initial: Bool = false,
        environment providedEnvironment: Environment? = nil
    ) -> (invariant: AnalyzedInvariant?, crash: String?) {
        var environment = providedEnvironment
            ?? environment(for: state, model: model)
        var operators = operators
        for invariant in model.invariants
        where initial || !invariant.initialOnly {
            do throws(TLAError) {
                let value = try evaluate(
                    invariant.expression, environment: &environment,
                    operators: &operators,
                    variables: variableNames
                )
                guard case .bool(let holds) = value else {
                    return (nil, "invariant '\(invariant.name)' did not evaluate to Bool")
                }
                if !holds {
                    return (invariant, nil)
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
    func constraintHolds(
        in state: borrowing [Value],
        environment providedEnvironment: Environment? = nil
    ) -> (holds: Bool, crash: String?) {
        // One environment for every constraint, not one per name.
        let environment = model.constraints.isEmpty
            ? providedEnvironment
            : (providedEnvironment
                ?? environment(for: state, model: model))
        for name in model.constraints {
            let result = evaluatePredicate(
                named: name, in: state, environment: environment)
            if let crash = result.crash { return (false, crash) }
            if result.holds != true { return (false, nil) }
        }
        return (true, nil)
    }

    /// Whether a step predicate (`@always` / `@actionConstraint`)
    /// holds on a transition. Plain names read the after state;
    /// `before.<variable>` reads the before state.
    func stepPredicateHolds(
        named name: String, kind: String,
        before: borrowing [Value], after: borrowing [Value]
    ) -> (holds: Bool, crash: String?) {
        guard let predicate = operators[name] else {
            return (false, "unknown predicate '\(name)'")
        }
        var environment = environment(for: after, model: model)
        var operators = operators
        if let parameter = predicate.beforeParameterName {
            for (variable, value) in zip(model.variables, before) {
                environment["\(parameter).\(variable.name)"] = value
            }
        }
        do throws(TLAError) {
            let value = try evaluate(
                predicate.expression, environment: &environment,
                operators: &operators,
                variables: variableNames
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
    /// infinite set TLC cannot fingerprint, is a crash. The VIEW
    /// is evaluated at the state's own level (`level`, 1-based):
    /// EWD998ChanTrace's `<<vars, TLCGet("level")>>` view must
    /// see the successor's level, not its source state's, or a
    /// repeated state at a new trace position merges with the
    /// earlier one. The caller's runtime level is restored, so
    /// an action constraint still reads the source level. The
    /// parallel search passes no level: it runs only for pure
    /// models, whose VIEW cannot read the runtime.
    func identity(
        of state: borrowing [Value], level: Int? = nil
    ) -> (key: [Value]?, crash: String?) {
        // No transform: the key is the concrete state, reported
        // as nil so the caller fingerprints the body it already
        // holds instead of a copy of it.
        guard model.viewName != nil || !model.symmetryPermutations.isEmpty
        else { return (nil, nil) }
        var base = copiedState(state)
        if let viewName = model.viewName {
            guard let view = operators[viewName] else {
                return (nil, "unknown view '\(viewName)'")
            }
            let runtime = TLCRuntime.shared
            let savedLevel = runtime.level
            if let level { runtime.level = level }
            defer { runtime.level = savedLevel }
            do throws(TLAError) {
                let value = try evaluate(
                    view.expression,
                    environment: environment(for: state, model: model),
                    operators: operators,
                    variables: variableNames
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
            of: base, permutations: preparedPermutations
        ), nil)
    }

    // The fingerprint store (FingerprintStore.swift): identity
    // deduplication by 128-bit fingerprint, and — in a pure
    // model with no `@refines` — state bodies dropped once
    // expanded, traces reconstructed by replay. Impure models
    // and `@refines` retain every body, as before; see
    // StateGraph. `Trace` / `PickSuccessor` models are impure
    // by the same scan, so the runtime trace keeps its bodies.
    let dropBodies = refinements.isEmpty
        && modelIsPureForParallelSearch(model)
    let hasIdentityTransform = model.viewName != nil
        || !model.symmetryPermutations.isEmpty
    var graph = StateGraph()
    // Spec-assumption step results by before/after
    // fingerprint pair: duplicate edges to one successor
    // share the evaluation.
    struct AssumptionEdgeKey: Hashable {
        let before: StateFingerprint
        let after: StateFingerprint
    }
    var assumptionEdgeCache: [AssumptionEdgeKey: Bool] = [:]
    func assumptionSatisfied(
        before: [Value], after: [Value]
    ) -> (satisfies: Bool, crash: String?) {
        guard !model.specStepAssumptions.isEmpty else {
            return (true, nil)
        }
        let key = AssumptionEdgeKey(
            before: stateFingerprint(of: before),
            after: stateFingerprint(of: after))
        if let cached = assumptionEdgeCache[key] {
            return (cached, nil)
        }
        let result = specAssumptionsSatisfied(
            model: model, before: before, after: after,
            operators: operators)
        if result.crash == nil {
            assumptionEdgeCache[key] = result.satisfies
        }
        return result
    }
    graph.retainBodies = !dropBodies
    graph.combinationsByAction = combinationsByAction
    var identityTable = FingerprintTable()
    var expandable: [Bool] = []
    // Temporal predicates evaluated at insertion when bodies
    // are dropped, in property order (a leadsTo target after
    // its source), so liveness never needs the bodies back.
    var temporalPredicateNames: [String] = []
    if dropBodies {
        for property in model.temporalProperties {
            for name in [property.name, property.targetName]
                .compactMap({ $0 })
            where !temporalPredicateNames.contains(name) {
                temporalPredicateNames.append(name)
            }
        }
    }
    func recordTemporalValues(
        for state: borrowing [Value], index: Int
    ) {
        guard !temporalPredicateNames.isEmpty else { return }
        var environment = environment(for: state, model: model)
        var operators = operators
        for name in temporalPredicateNames {
            func recordCrash(_ message: String, at crashIndex: Int) {
                if graph.temporalCrashes[name] == nil {
                    graph.temporalCrashes[name] = (crashIndex, message)
                }
                graph.temporalValues[name, default: []].append(false)
            }
            guard let predicate = operators[name] else {
                recordCrash("unknown predicate '\(name)'", at: 0)
                continue
            }
            do throws(TLAError) {
                let value = try evaluate(
                    predicate.expression, environment: &environment,
                    operators: &operators, variables: variableNames)
                guard case .bool(let holds) = value else {
                    recordCrash(
                        "predicate '\(name)' did not evaluate to Bool",
                        at: index)
                    continue
                }
                graph.temporalValues[name, default: []].append(holds)
            } catch {
                recordCrash(
                    "predicate '\(name)' crashed: "
                        + crashMessage(error),
                    at: index)
            }
        }
    }
    /// Insert a distinct state: fingerprint-table entry, parent
    /// link, frontier body, and temporal predicate values. The
    /// body is dropped after expansion when `dropBodies`.
    func insertState(
        _ state: [Value], depth: Int, parent: Int,
        actionIndex: Int, combination: Int,
        identityFingerprint: StateFingerprint,
        concreteFingerprint: StateFingerprint
    ) -> Int {
        let index = graph.count
        identityTable.insert(identityFingerprint, index: index)
        graph.count += 1
        graph.bodies.append(state)
        graph.depths.append(depth)
        graph.parents.append(Int32(parent))
        graph.parentActions.append(Int32(actionIndex))
        graph.parentCombinations.append(Int32(combination))
        if dropBodies {
            graph.concreteFingerprints.append(concreteFingerprint)
        }
        graph.edges.append([])
        graph.enabledFairInstances.append(nil)
        graph.hasEnabledAction.append(false)
        expandable.append(mayExpand(depth: depth))
        recordTemporalValues(for: state, index: index)
        return index
    }
    var firstDeadlock: Int?
    // `-continue`: the first violation or crash is recorded and
    // the search goes on; it is the reported outcome at the end.
    var recorded: CheckResult?
    func record(_ result: CheckResult) {
        if recorded == nil { recorded = result }
    }
    /// The outcome to return now, or nil to keep searching under
    /// `-continue` (the outcome is recorded for the end).
    func report(_ result: CheckResult) -> CheckResult? {
        // -continue continues past violations, not evaluation
        // errors: a crash stops the search, as in TLC.
        if options.continueAfterViolation, !result.isCrash {
            record(result)
            return nil
        }
        return result
    }
    /// Whether a state at this depth may be expanded: `-dfid N`
    /// generates states up to level N (depth N - 1) and no deeper.
    func mayExpand(depth: Int) -> Bool {
        options.depthFirstDepth.map { depth < $0 - 1 } ?? true
    }
    // `_POSSIBLE` predicates witnessed so far.
    var witnessedPossible: Set<String> = []
    func trackPossible(
        in state: borrowing [Value],
        environment providedEnvironment: Environment? = nil
    ) {
        for name in model.possiblePredicates
        where !witnessedPossible.contains(name) {
            if evaluatePredicate(
                named: name, in: state, environment: providedEnvironment
            ).holds == true {
                witnessedPossible.insert(name)
            }
        }
    }
    /// An action-level _POSSIBLE predicate (mentions primed
    /// variables) is witnessed by a transition.
    func trackPossibleTransition(
        from state: borrowing [Value], to successor: borrowing [Value]
    ) {
        for name in model.possiblePredicates
        where !witnessedPossible.contains(name) {
            guard let predicate = operators[name] else { continue }
            var environment = environment(for: state, model: model)
            for (variable, value) in zip(
                model.variables.map(\.name), successor
            ) {
                environment[variable + "'"] = value
            }
            let value = try? evaluate(
                predicate.expression, environment: &environment,
                operators: &operators,
                variables: variableNames)
            if value == .bool(true) {
                witnessedPossible.insert(name)
            }
        }
    }

    func boundReached() -> CheckResult {
        if let recorded { return recorded }
        if checkDeadlock, let firstDeadlock {
            return .deadlocked(Deadlock(
                trace: graph.traceSteps(to: firstDeadlock, model: model),
                exploredStates: graph.count
            ))
        }
        if hasTemporal {
            return .temporalUndecidedWithinBound(
                exploredStates: graph.count,
                bound: maxStates,
                properties: model.temporalProperties.map(\.name)
                    + refinements.filter { $0.hasTemporalProperties }
                        .map { $0.refinement.name }
            )
        }
        return .noViolationWithinBound(
            exploredStates: graph.count, bound: maxStates
        )
    }

    /// Point the TLC runtime (level, Trace, statistics) at a state
    /// before evaluating anything that may read it.
    func setRuntimeContext(to index: Int) {
        let runtime = TLCRuntime.shared
        runtime.level = graph.depths[index] + 1
        // The behavior trace is O(depth) to build; only a model
        // that can read it pays for it (modelReadsRuntimeTrace).
        if trackTrace {
            runtime.trace = graph.traceSteps(to: index, model: model)
                .map(\.state)
        }
        runtime.distinctStates = graph.count
        runtime.diameter = max(runtime.diameter, graph.depths[index] + 1)
        runtime.queueStates = graph.count - index
    }

    /// An `@refines` violation as a temporal violation (the
    /// abstract specification is a property of the concrete
    /// model, as tla-ts reports it), with the concrete trace and
    /// a stuttering step in the offending state.
    func refinementViolation(
        _ context: RefinementContext, trace: [TraceStep],
        exploredStates: Int
    ) -> CheckResult {
        var trace = trace
        if let last = trace.last {
            trace.append(TraceStep(action: "Stuttering", state: last.state))
        }
        return .temporalViolated(TemporalViolation(
            property: context.refinement.name, kind: .refines,
            trace: trace, loopBackToState: nil, loopAction: nil,
            exploredStates: exploredStates))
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
        let initialIdentity = identity(of: initialState, level: 1)
        if let crash = initialIdentity.crash {
            if let outcome = report(.crashed(Crash(
                message: crash,
                trace: initialTrace,
                exploredStates: graph.count
            ))) { return outcome }
            continue
        }
        let initialFingerprint = stateFingerprint(
            of: initialIdentity.key ?? initialState)
        // A merged initial state counts as seen: like a merged
        // successor, its invariant is not checked.
        if identityTable.index(of: initialFingerprint) != nil {
            continue
        }
        let runtime = TLCRuntime.shared
        runtime.level = 1
        if trackTrace {
            runtime.trace = [zip(model.variables, initialState).map {
                VariableValue(name: $0.name, value: $1)
            }]
        }
        runtime.distinctStates = graph.count
        let initialCheck = violatedInvariant(in: initialState, initial: true)
        if let crash = initialCheck.crash,
           let outcome = report(.crashed(Crash(
               message: crash,
               trace: initialTrace,
               exploredStates: graph.count + 1
           ))) { return outcome }
        if let invariant = initialCheck.invariant,
           let outcome = report(.violated(Violation(
               invariant: invariant.name,
               trace: initialTrace,
               exploredStates: graph.count + 1,
               isProperty: invariant.isProperty
           ))) { return outcome }
        if options.invariantLevel == 1,
           let outcome = report(.violated(Violation(
               invariant: "-invlevel",
               trace: initialTrace,
               exploredStates: graph.count + 1,
               isProperty: false
           ))) { return outcome }
        for context in refinements {
            let mapped = context.mapped(initialState, model: model)
            if let crash = mapped.crash,
               let outcome = report(.crashed(Crash(
                   message: crash, trace: initialTrace,
                   exploredStates: graph.count + 1
               ))) { return outcome }
            guard let mappedState = mapped.state else { continue }
            let check = context.checkInitial(mappedState)
            if let crash = check.crash,
               let outcome = report(.crashed(Crash(
                   message: crash, trace: initialTrace,
                   exploredStates: graph.count + 1
               ))) { return outcome }
            if check.violation != nil,
               let outcome = report(refinementViolation(
                   context, trace: initialTrace,
                   exploredStates: graph.count + 1
               )) { return outcome }
        }
        let initialConstraint = constraintHolds(in: initialState)
        if let crash = initialConstraint.crash {
            if let outcome = report(.crashed(Crash(
                message: crash,
                trace: initialTrace,
                exploredStates: graph.count + 1
            ))) { return outcome }
            continue
        }
        guard initialConstraint.holds else { continue }
        if let infiniteName = infiniteSetName(in: initialState) {
            if let outcome = report(.crashed(Crash(
                message: "TLC has found a state in which the value of "
                    + "a variable contains \(infiniteName)",
                trace: initialTrace,
                exploredStates: graph.count
            ))) { return outcome }
            continue
        }
        trackPossible(in: initialState)
        if graph.count >= maxStates {
            return boundReached()
        }
        let index = insertState(
            initialState, depth: 0, parent: -1, actionIndex: -1,
            combination: -1,
            identityFingerprint: initialFingerprint,
            concreteFingerprint: hasIdentityTransform
                ? stateFingerprint(of: initialState)
                : initialFingerprint)
        TLCRuntime.shared.initialStates = graph.count
        setRuntimeContext(to: index)
    }

    /// Parallel level expansion for pure models: each BFS level's
    /// successor generation and pure per-successor evaluations run
    /// on worker threads, then the results are committed in
    /// exactly the serial order (state index, action, argument
    /// combination), replicating the serial loop's reporting,
    /// insertion, statistics, and bound behavior step for step.
    /// Determinism therefore does not depend on thread timing:
    /// the first violation or crash in serial order is the one
    /// reported, parents are the serial parents, and
    /// `exploredStates` counts match. Returns the outcome to
    /// stop with, or nil when the graph is exhausted.
    func runParallelLevels(workers: Int) -> CheckResult? {
        let pool = ParallelWorkerPool(workers: workers)
        defer { pool.shutdown() }
        var levelStart = 0
        while levelStart < graph.count,
              !TLCRuntime.shared.exitRequested {
            let depth = graph.depths[levelStart]
            var levelEnd = levelStart
            while levelEnd < graph.count,
                  graph.depths[levelEnd] == depth {
                levelEnd += 1
            }
            // Process the level in slices so the successor
            // bundles held between evaluation and commit stay
            // bounded on wide levels; slices commit in order,
            // and the candidate scan's seen-set spans the level.
            var levelSeen: Set<StateFingerprint> = []
            for sliceStart in stride(
                from: levelStart, to: levelEnd, by: 2048
            ) {
                let levelIndices = Array(
                    sliceStart..<min(sliceStart + 2048, levelEnd))
                // Phase A: generate successors and their identities.
                var bundlesByState: [[[ParallelSuccessor]]] = pool.map(
                    count: levelIndices.count
                ) { position in
                    let index = levelIndices[position]
                    guard expandable[index] else { return [] }
                    // The current level's bodies are the frontier:
                    // not yet dropped.
                    let state = graph.bodies[index]!
                    var expansionEnvironment = environment(
                        for: state, model: model)
                    var operators = operators
                    return model.actions.indices.map { actionIndex in
                        successors(
                            of: state,
                            action: model.actions[actionIndex],
                            model: model,
                            combinations: combinationsByAction[actionIndex],
                            environment: &expansionEnvironment,
                            operators: &operators,
                            variableIndexByName: variableIndexByName,
                            variableNames: variableNames,
                            deferPickSuccessor: false
                        ).map { step in
                            var bundle = ParallelSuccessor(
                                combination: step.combination,
                                state: step.state,
                                crash: step.crash)
                            if let successor = step.state {
                                let successorIdentity = identity(of: successor)
                                bundle.identityCrash = successorIdentity.crash
                                bundle.identityFingerprint =
                                    stateFingerprint(
                                        of: successorIdentity.key
                                            ?? successor)
                                if dropBodies {
                                    bundle.concreteFingerprint =
                                        hasIdentityTransform
                                        ? stateFingerprint(of: successor)
                                        : bundle.identityFingerprint
                                }
                            }
                            return bundle
                        }
                    }
                }
                // Mark candidate-new successors: first occurrence of an
                // identity in commit order, not already in the graph.
                // Only those get invariant/constraint evaluation on
                // the workers, as the serial search evaluates those
                // only for a successor that is new when reached; a
                // later occurrence that becomes new because the first
                // was pruned or excluded is evaluated serially at
                // commit instead.
                for position in bundlesByState.indices {
                    for actionIndex in bundlesByState[position].indices {
                        for bundleIndex
                        in bundlesByState[position][actionIndex].indices {
                            let bundle =
                                bundlesByState[position][actionIndex][bundleIndex]
                            guard bundle.state != nil,
                                  bundle.identityCrash == nil,
                                  let fingerprint =
                                    bundle.identityFingerprint
                            else { continue }
                            if identityTable.index(
                                of: fingerprint) != nil {
                                continue
                            }
                            if levelSeen.contains(fingerprint) {
                                continue
                            }
                            bundlesByState[position][actionIndex][bundleIndex]
                                .candidateNew = true
                            levelSeen.insert(fingerprint)
                        }
                    }
                }
                // Phase B: the pure per-successor evaluations.
                bundlesByState = pool.map(
                    count: levelIndices.count
                ) { position in
                    let index = levelIndices[position]
                    guard expandable[index] else {
                        return bundlesByState[position]
                    }
                    let state = graph.bodies[index]!
                    var operators = operators
                    var byAction = bundlesByState[position]
                    for actionIndex in byAction.indices {
                        for bundleIndex in byAction[actionIndex].indices {
                            var bundle = byAction[actionIndex][bundleIndex]
                            guard let successor = bundle.state,
                                  bundle.identityCrash == nil else { continue }
                            let successorEnvironment = bundle.candidateNew
                                && (!model.invariants.isEmpty
                                    || !model.constraints.isEmpty
                                    || !model.possiblePredicates.isEmpty)
                                ? environment(for: successor, model: model)
                                : nil
                            if bundle.candidateNew {
                                bundle.invariantEvaluated = true
                                let check = violatedInvariant(
                                    in: successor,
                                    environment: successorEnvironment)
                                bundle.invariantCrash = check.crash
                                if let invariant = check.invariant {
                                    bundle.invariantViolation = (
                                        invariant.name, invariant.isProperty)
                                }
                                bundle.constraintEvaluated = true
                                let constraint = constraintHolds(
                                    in: successor,
                                    environment: successorEnvironment)
                                bundle.constraintHolds = constraint.holds
                                bundle.constraintCrash = constraint.crash
                                for name in model.possiblePredicates
                                where evaluatePredicate(
                                    named: name, in: successor,
                                    environment: successorEnvironment
                                ).holds == true {
                                    bundle.possibleWitnesses.append(name)
                                }
                                bundle.infiniteName =
                                    infiniteSetName(in: successor)
                            }
                            for name in model.possiblePredicates {
                                guard let predicate = operators[name]
                                else { continue }
                                var transitionEnvironment = environment(
                                    for: state, model: model)
                                for (variable, value) in zip(
                                    variableNames, successor
                                ) {
                                    transitionEnvironment[variable + "'"] = value
                                }
                                let value = try? evaluate(
                                    predicate.expression,
                                    environment: &transitionEnvironment,
                                    operators: &operators,
                                    variables: variableNames)
                                if value == .bool(true) {
                                    bundle.possibleTransitionWitnesses
                                        .append(name)
                                }
                            }
                            for name in model.actionConstraints {
                                let result = stepPredicateHolds(
                                    named: name, kind: "action constraint",
                                    before: state, after: successor)
                                if let crash = result.crash {
                                    bundle.actionConstraintCrash = crash
                                    bundle.actionConstraintPruned = true
                                    break
                                }
                                if !result.holds {
                                    bundle.actionConstraintPruned = true
                                    break
                                }
                            }
                            if successor != state {
                                for name in model.actionProperties {
                                    let result = stepPredicateHolds(
                                        named: name, kind: "action property",
                                        before: state, after: successor)
                                    if let crash = result.crash {
                                        bundle.actionPropertyCrash =
                                            (name, crash)
                                        break
                                    }
                                    if !result.holds {
                                        bundle.actionPropertyViolation = name
                                        break
                                    }
                                }
                            }
                            byAction[actionIndex][bundleIndex] = bundle
                        }
                    }
                    return byAction
                }
                // Commit in serial order.
                for position in levelIndices.indices {
                    let frontier = levelIndices[position]
                    let state = graph.bodies[frontier]!
                    setRuntimeContext(to: frontier)
                    guard expandable[frontier] else { continue }
                    for (actionIndex, action) in model.actions.enumerated() {
                        for bundle in bundlesByState[position][actionIndex] {
                            // Arguments are derived from the
                            // combination index only here, where a
                            // trace or instance may need them; the
                            // bundle itself carries no copy.
                            let arguments =
                                combinationsByAction[actionIndex][
                                    bundle.combination]
                            func makeInstance() -> ActionInstance {
                                ActionInstance(
                                    actionIndex: actionIndex,
                                    arguments: arguments)
                            }
                            func traceToSuccessor() -> [TraceStep] {
                                var trace = graph.traceSteps(
                                    to: frontier, model: model)
                                trace.append(TraceStep(
                                    action: action.callDescription(
                                        arguments: arguments),
                                    state: displayState(
                                        bundle.state!, model: model)))
                                return trace
                            }
                            if let crash = bundle.crash {
                                var crashTrace = graph.traceSteps(
                                    to: frontier, model: model)
                                crashTrace.append(graph.traceStep(
                                    nodeIndex: frontier,
                                    action: action.callDescription(
                                        arguments: arguments),
                                    model: model))
                                if let outcome = report(.crashed(Crash(
                                    message: crash,
                                    trace: crashTrace,
                                    exploredStates: graph.count
                                ))) { return outcome }
                                continue
                            }
                            guard let successor = bundle.state else { continue }
                            TLCRuntime.shared.generatedStates += 1
                            graph.hasEnabledAction[frontier] = true
                            if let crash = bundle.identityCrash {
                                if let outcome = report(.crashed(Crash(
                                    message: crash,
                                    trace: traceToSuccessor(),
                                    exploredStates: graph.count
                                ))) { return outcome }
                                continue
                            }
                            let successorFingerprint =
                                bundle.identityFingerprint
                                ?? stateFingerprint(of: successor)
                            let existing = identityTable.index(
                                of: successorFingerprint)
                            let isNewIdentity = existing == nil
                            TLCRuntime.shared.successorSeen = !isNewIdentity
                            if isNewIdentity {
                                // Mirror the serial runtime context for
                                // the invariant evaluation, so search
                                // statistics a postcondition reads match.
                                let runtime = TLCRuntime.shared
                                runtime.level = graph.depths[frontier] + 2
                                runtime.distinctStates = graph.count
                                let invariantCrash: String?
                                let invariantViolation:
                                    (name: String, isProperty: Bool)?
                                if bundle.invariantEvaluated {
                                    invariantCrash = bundle.invariantCrash
                                    invariantViolation =
                                        bundle.invariantViolation
                                } else {
                                    let check = violatedInvariant(
                                        in: successor)
                                    invariantCrash = check.crash
                                    invariantViolation = check.invariant.map {
                                        ($0.name, $0.isProperty)
                                    }
                                }
                                setRuntimeContext(to: frontier)
                                if let crash = invariantCrash,
                                   let outcome = report(.crashed(Crash(
                                       message: crash,
                                       trace: traceToSuccessor(),
                                       exploredStates: graph.count + 1
                                   ))) { return outcome }
                                if let violation = invariantViolation,
                                   let outcome = report(.violated(Violation(
                                       invariant: violation.name,
                                       trace: traceToSuccessor(),
                                       exploredStates: graph.count + 1,
                                       isProperty: violation.isProperty
                                   ))) { return outcome }
                                if options.invariantLevel
                                    == graph.depths[frontier] + 2,
                                   let outcome = report(.violated(Violation(
                                       invariant: "-invlevel",
                                       trace: traceToSuccessor(),
                                       exploredStates: graph.count + 1,
                                       isProperty: false
                                   ))) { return outcome }
                                if bundle.candidateNew {
                                    witnessedPossible.formUnion(
                                        bundle.possibleWitnesses)
                                } else {
                                    trackPossible(in: successor)
                                }
                            }
                            witnessedPossible.formUnion(
                                bundle.possibleTransitionWitnesses)
                            if isNewIdentity {
                                let constraintCrash: String?
                                let holds: Bool
                                if bundle.constraintEvaluated {
                                    constraintCrash = bundle.constraintCrash
                                    holds = bundle.constraintHolds
                                } else {
                                    let constraint = constraintHolds(
                                        in: successor)
                                    constraintCrash = constraint.crash
                                    holds = constraint.holds
                                }
                                if let crash = constraintCrash {
                                    if let outcome = report(.crashed(Crash(
                                        message: crash,
                                        trace: traceToSuccessor(),
                                        exploredStates: graph.count
                                    ))) { return outcome }
                                    continue
                                }
                                guard holds else { continue }
                            }
                            if let crash = bundle.actionConstraintCrash {
                                if let outcome = report(.crashed(Crash(
                                    message: crash,
                                    trace: traceToSuccessor(),
                                    exploredStates: graph.count
                                ))) { return outcome }
                                continue
                            }
                            if bundle.actionConstraintPruned { continue }
                            if let fairness = action.fairness,
                               successor != state {
                                if graph.enabledFairInstances[frontier] == nil {
                                    graph.enabledFairInstances[frontier] =
                                        [makeInstance()]
                                } else {
                                    graph.enabledFairInstances[frontier]?
                                        .insert(makeInstance())
                                }
                                graph.fairnessByInstance[makeInstance()] =
                                    fairness
                            }
                            if successor != state {
                                if let propertyCrash =
                                    bundle.actionPropertyCrash {
                                    let outcome: CheckResult =
                                        options.depthFirstDepth != nil
                                        ? .actionViolated(ActionViolation(
                                            property: propertyCrash.name,
                                            trace: traceToSuccessor(),
                                            exploredStates: graph.count
                                                + (isNewIdentity ? 1 : 0)))
                                        : .crashed(Crash(
                                            message: propertyCrash.message,
                                            trace: traceToSuccessor(),
                                            exploredStates: graph.count))
                                    if let reported = report(outcome) {
                                        return reported
                                    }
                                } else if let name =
                                    bundle.actionPropertyViolation {
                                    if let outcome = report(
                                        .actionViolated(ActionViolation(
                                            property: name,
                                            trace: traceToSuccessor(),
                                            exploredStates: graph.count
                                                + (isNewIdentity ? 1 : 0)
                                        ))
                                    ) { return outcome }
                                }
                            }
                            if isNewIdentity {
                                let infiniteName = bundle.candidateNew
                                    ? bundle.infiniteName
                                    : infiniteSetName(in: successor)
                                if let infiniteName {
                                    if let outcome = report(.crashed(Crash(
                                        message: "TLC has found a state in "
                                            + "which the value of a variable "
                                            + "contains \(infiniteName)",
                                        trace: traceToSuccessor(),
                                        exploredStates: graph.count
                                    ))) { return outcome }
                                    continue
                                }
                            }
                            let successorIndex: Int
                            if let existing {
                                successorIndex = existing
                            } else {
                                if graph.count >= maxStates {
                                    return boundReached()
                                }
                                successorIndex = insertState(
                                    successor,
                                    depth: graph.depths[frontier] + 1,
                                    parent: frontier,
                                    actionIndex: actionIndex,
                                    combination: bundle.combination,
                                    identityFingerprint:
                                        successorFingerprint,
                                    concreteFingerprint:
                                        bundle.concreteFingerprint
                                        ?? successorFingerprint)
                            }
                            if hasTemporal {
                                let assumption = assumptionSatisfied(
                                    before: state, after: successor)
                                if let crash = assumption.crash,
                                   let outcome = report(.crashed(Crash(
                                       message: crash,
                                       trace: traceToSuccessor(),
                                       exploredStates: graph.count
                                   ))) { return outcome }
                                var edge = GraphEdge(
                                    to: successorIndex,
                                    instance: makeInstance(),
                                    call: action.callDescription(
                                        arguments: arguments),
                                    fairInstances: [makeInstance()])
                                edge.satisfiesSpecAssumptions =
                                    assumption.satisfies
                                if !graph.edges[frontier].contains(edge) {
                                    graph.edges[frontier].append(edge)
                                }
                            }
                        }
                    }
                    if checkDeadlock, firstDeadlock == nil,
                       !graph.hasEnabledAction[frontier],
                       model.hasNextRelation
                        || options.depthFirstDepth == nil {
                        firstDeadlock = frontier
                    }
                }
                // The slice is expanded and committed; its
                // bodies are no longer the frontier. Initial
                // bodies stay for trace replay.
                if dropBodies {
                    for index in levelIndices
                    where graph.parents[index] >= 0 {
                        graph.bodies[index] = nil
                    }
                }
            }
            levelStart = levelEnd
        }
        return nil
    }

    // On WASI the search stays serial whatever `workers`
    // asks for; see `threadingAvailable`.
    let parallelWorkers = threadingAvailable
        && options.workers > 1 && refinements.isEmpty
        && model.formulaFairness.isEmpty
        && modelIsPureForParallelSearch(model)
        ? min(options.workers, 64) : 1
    if parallelWorkers > 1 {
        if let outcome = runParallelLevels(workers: parallelWorkers) {
            return outcome
        }
    }

    // The parallel search above explored the whole graph when it
    // did not stop with an outcome, so the serial loop below is
    // only for the one-worker and fallback cases.
    var frontier = parallelWorkers > 1 ? graph.count : 0
    // Formula-fairness enabled cache, keyed by the
    // concrete values the enabled check reads.
    struct FairnessEnabledKey: Hashable {
        let fairnessIndex: Int
        let instanceIndex: Int
        let values: [Value]
    }
    let fairnessReadVariables: [[[String]?]] =
        model.formulaFairness.map { entry in
            entry.instances.map { instance in
                formulaFairnessReadVariables(
                    instance, model: model, operators: operators)
            }
        }
    var fairnessEnabledCache: [FairnessEnabledKey: Bool] = [:]
    // Generator-step derivation eligibility
    // (slice 162), decided once: the subscript
    // indices when the step is a generator over a
    // variable-tuple subscript. Identity transforms
    // (VIEW/SYMMETRY) fingerprint a different state
    // than the concrete successor, and refinements
    // read mapped states, so both keep the per-edge
    // evaluation; the parallel search above does
    // too (formula fairness already excludes it).
    let derivationAllowed = refinements.isEmpty
        && !hasIdentityTransform
    let fairnessStepSubscripts: [[[Int]?]] =
        model.formulaFairness.enumerated().map {
            fairnessIndex, entry in
            entry.instances.enumerated().map {
                instanceIndex, instance in
                let readNames = fairnessReadVariables[
                    fairnessIndex][instanceIndex]
                guard derivationAllowed,
                      instance.mappedNames.isEmpty,
                      instance.enabledAction == nil,
                      readNames != nil,
                      isGeneratorStep(
                          instance.step, model: model,
                          operators: operators)
                else { return nil }
                return subscriptVariableIndices(
                    instance.subscriptExpression,
                    model: model, operators: operators)
            }
        }
    let assumptionStepSubscripts: [[Int]?] =
        model.specStepAssumptions.map { assumption in
            guard derivationAllowed,
                  isGeneratorStep(
                      assumption.step, model: model,
                      operators: operators)
            else { return nil }
            return subscriptVariableIndices(
                assumption.subscriptExpression,
                model: model, operators: operators)
        }
    var fairnessDerivationOff: [[Bool]] =
        model.formulaFairness.map { entry in
            entry.instances.map { _ in false }
        }
    var assumptionDerivationOff: [Bool] =
        model.specStepAssumptions.map { _ in false }
    while frontier < graph.count,
          !TLCRuntime.shared.exitRequested {
        // The frontier body is retained until expanded below.
        let state = graph.bodies[frontier]!
        setRuntimeContext(to: frontier)
        // This state's derived step solutions
        // (slice 162), filled by the fairness-enabled
        // pass and the assumption pass below and read
        // per generated edge.
        var derivedFairness: [[DerivedStepSolutions?]] =
            hasTemporal && !model.formulaFairness.isEmpty
            ? model.formulaFairness.map { entry in
                entry.instances.map { _ in nil }
            }
            : []
        var derivedAssumptions: [DerivedStepSolutions?] =
            hasTemporal && !model.specStepAssumptions.isEmpty
            ? model.specStepAssumptions.map { _ in nil }
            : []
        if expandable[frontier] {
            // Abstract fair instances enabled in the mapped state
            // join the liveness graph's fairness.
            for context in refinements where context.hasTemporal {
                let mapped = context.mapped(state, model: model)
                if let crash = mapped.crash,
                   let outcome = report(.crashed(Crash(
                       message: crash,
                       trace: graph.traceSteps(to: frontier, model: model),
                       exploredStates: graph.count
                   ))) { return outcome }
                guard let mappedState = mapped.state else { continue }
                let enabled = context.enabledFairInstances(in: mappedState)
                if let crash = enabled.crash,
                   let outcome = report(.crashed(Crash(
                       message: crash,
                       trace: graph.traceSteps(to: frontier, model: model),
                       exploredStates: graph.count
                   ))) { return outcome }
                for (instance, fairness) in enabled.instances {
                    if graph.enabledFairInstances[frontier] == nil {
                        graph.enabledFairInstances[frontier] = [instance]
                    } else {
                        graph.enabledFairInstances[frontier]?.insert(instance)
                    }
                    graph.fairnessByInstance[instance] = fairness
                }
            }
            // Formula fairness enabled instances, decided by
            // the solver in this state. Only when a temporal
            // property reads them: a safety-only search does
            // not pay for, or crash on, fairness evaluation.
            if hasTemporal {
                for (fairnessIndex, entry)
                in model.formulaFairness.enumerated() {
                    for (instanceIndex, instance)
                    in entry.instances.enumerated() {
                        let readNames = fairnessReadVariables[
                            fairnessIndex][instanceIndex]
                        // Nil read names: the enabled check
                        // observes more than the state, so
                        // it is never cached.
                        let cacheKey = readNames.map { names in
                            FairnessEnabledKey(
                                fairnessIndex: fairnessIndex,
                                instanceIndex: instanceIndex,
                                values: names.map { name in
                                    state[variableIndexByName[name]!]
                                })
                        }
                        // A generator step solves once
                        // here; its solution set answers
                        // both enabled now and taken per
                        // edge below (slice 162). A
                        // fallback keeps the enabled
                        // solver and per-edge evaluation.
                        if let indices =
                            fairnessStepSubscripts[
                                fairnessIndex][instanceIndex],
                           !fairnessDerivationOff[
                               fairnessIndex][instanceIndex]
                        {
                            switch derivedStepSolutions(
                                step: instance.step,
                                subscriptIndices: indices,
                                model: model, before: state,
                                operators: operators)
                            {
                            case .derived(let derived):
                                derivedFairness[fairnessIndex][instanceIndex] = derived
                            case .fallback(let disable):
                                if disable {
                                    fairnessDerivationOff[fairnessIndex][instanceIndex] = true
                                }
                            }
                        }
                        let result: (enabled: Bool, crash: String?)
                        if let derived = derivedFairness[
                            fairnessIndex][instanceIndex]
                        {
                            result = (derived.enabled, nil)
                        } else if let cacheKey,
                           let cached =
                            fairnessEnabledCache[cacheKey] {
                            result = (cached, nil)
                        } else {
                            result = formulaFairnessEnabled(
                                instance, model: model,
                                state: state,
                                operators: operators)
                            if let cacheKey,
                               result.crash == nil {
                                fairnessEnabledCache[cacheKey] =
                                    result.enabled
                            }
                        }
                        if let crash = result.crash,
                           let outcome = report(.crashed(Crash(
                               message: crash,
                               trace: graph.traceSteps(
                                   to: frontier, model: model),
                               exploredStates: graph.count
                           ))) { return outcome }
                        guard result.enabled else { continue }
                        let identity = ActionInstance(
                            actionIndex: model.actions.count
                                + fairnessIndex,
                            arguments: instance.arguments)
                        if graph.enabledFairInstances[frontier] == nil {
                            graph.enabledFairInstances[frontier] = [identity]
                        } else {
                            graph.enabledFairInstances[frontier]?
                                .insert(identity)
                        }
                        graph.fairnessByInstance[identity] = entry.fairness
                    }
                }
            }
            // Spec assumptions likewise solve once
            // per state (slice 162); a fallback keeps
            // the per-edge evaluation and its crash.
            if hasTemporal {
                for (assumptionIndex, assumption)
                in model.specStepAssumptions.enumerated() {
                    guard let indices =
                        assumptionStepSubscripts[
                            assumptionIndex],
                        !assumptionDerivationOff[
                            assumptionIndex]
                    else { continue }
                    switch derivedStepSolutions(
                        step: assumption.step,
                        subscriptIndices: indices,
                        model: model, before: state,
                        operators: operators)
                    {
                    case .derived(let derived):
                        derivedAssumptions[assumptionIndex]
                            = derived
                    case .fallback(let disable):
                        if disable {
                            assumptionDerivationOff[
                                assumptionIndex] = true
                        }
                    }
                }
            }
            var expansionEnvironment = environment(
                for: state, model: model)
            for actionIndex in model.actions.indices {
                let action = model.actions[actionIndex]
                for step in successors(
                    of: state, action: action, model: model,
                    combinations: combinationsByAction[actionIndex],
                    environment: &expansionEnvironment,
                    operators: &operators,
                    variableIndexByName: variableIndexByName,
                    variableNames: variableNames
                ) {
                    let stepArguments =
                        combinationsByAction[actionIndex][step.combination]
                    if let crash = step.crash {
                        // The crashing call is the last trace step, in
                        // the state it crashed in (the action did not
                        // complete).
                        var crashTrace = graph.traceSteps(to: frontier, model: model)
                        crashTrace.append(graph.traceStep(
                            nodeIndex: frontier,
                            action: action.callDescription(
                                arguments: stepArguments),
                            model: model
                        ))
                        if let outcome = report(.crashed(Crash(
                            message: crash,
                            trace: crashTrace,
                            exploredStates: graph.count
                        ))) { return outcome }
                        continue
                    }
                    guard let successor = step.state else { continue }
                    TLCRuntime.shared.generatedStates += 1
                    func makeInstance() -> ActionInstance {
                        ActionInstance(
                            actionIndex: actionIndex,
                            arguments: stepArguments)
                    }
                    func traceToSuccessor() -> [TraceStep] {
                        var trace = graph.traceSteps(to: frontier, model: model)
                        trace.append(TraceStep(
                            action: action.callDescription(
                                arguments: stepArguments),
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
                    let successorIdentity = identity(
                        of: successor,
                        level: graph.depths[frontier] + 2)
                    if let crash = successorIdentity.crash {
                        if let outcome = report(.crashed(Crash(
                            message: crash,
                            trace: traceToSuccessor(),
                            exploredStates: graph.count
                        ))) { return outcome }
                        continue
                    }
                    let successorFingerprint = stateFingerprint(
                        of: successorIdentity.key ?? successor)
                    let existingIndex = identityTable.index(
                        of: successorFingerprint)
                    let isNewIdentity = existingIndex == nil
                    // One environment shared by the invariant,
                    // constraint, and _POSSIBLE evaluations of a
                    // new successor.
                    let successorEnvironment = isNewIdentity
                        && (!model.invariants.isEmpty
                            || !model.constraints.isEmpty
                            || !model.possiblePredicates.isEmpty)
                        ? environment(for: successor, model: model) : nil
                    TLCRuntime.shared.successorSeen = !isNewIdentity
                    // Deferred PickSuccessor guards: a seen
                    // successor skips them; a new one evaluates
                    // them against the finished successor.
                    if isNewIdentity, !step.pickGuards.isEmpty {
                        var pickEnvironment = environment(
                            for: state, model: model)
                        for (variable, value) in zip(
                            model.variables, successor) {
                            pickEnvironment[variable.name + "'"] = value
                        }
                        for (parameter, value) in zip(
                            action.parameters, stepArguments) {
                            pickEnvironment[parameter.name] = value
                        }
                        var pickCrash: String?
                        for guardExpression in step.pickGuards {
                            do throws(TLAError) {
                                let value = try evaluate(
                                    guardExpression,
                                    environment: &pickEnvironment,
                                    operators: &operators,
                                    variables: variableNames
                                )
                                if value != .bool(true) {
                                    pickCrash = "PickSuccessor asked "
                                        + "whether to extend the "
                                        + "behavior, but there is no "
                                        + "interactive input"
                                }
                            } catch {
                                pickCrash = crashMessage(error)
                            }
                            if pickCrash != nil { break }
                        }
                        if let pickCrash {
                            if let outcome = report(.crashed(Crash(
                                message: pickCrash,
                                trace: traceToSuccessor(),
                                exploredStates: graph.count
                            ))) { return outcome }
                            continue
                        }
                    }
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
                        if trackTrace {
                            runtime.trace = traceToSuccessor().map(\.state)
                        }
                        runtime.distinctStates = graph.count
                        let successorCheck = violatedInvariant(
                            in: successor,
                            environment: successorEnvironment)
                        setRuntimeContext(to: frontier)
                        if let crash = successorCheck.crash,
                           let outcome = report(.crashed(Crash(
                               message: crash,
                               trace: traceToSuccessor(),
                               exploredStates: graph.count + 1
                           ))) { return outcome }
                        if let invariant = successorCheck.invariant,
                           let outcome = report(.violated(Violation(
                               invariant: invariant.name,
                               trace: traceToSuccessor(),
                               exploredStates: graph.count + 1,
                               isProperty: invariant.isProperty
                           ))) { return outcome }
                        if options.invariantLevel
                            == graph.depths[frontier] + 2,
                           let outcome = report(.violated(Violation(
                               invariant: "-invlevel",
                               trace: traceToSuccessor(),
                               exploredStates: graph.count + 1,
                               isProperty: false
                           ))) { return outcome }
                        trackPossible(in: successor, environment: successorEnvironment)
                    }
                    trackPossibleTransition(
                        from: state, to: successor)
                    // State constraints evaluate before action
                    // constraints; a false state constraint means
                    // the action constraint is not reached. A
                    // merged successor is seen, so they are not
                    // evaluated on it at all.
                    if isNewIdentity {
                        let successorConstraint = constraintHolds(
                            in: successor,
                            environment: successorEnvironment)
                        if let crash = successorConstraint.crash {
                            if let outcome = report(.crashed(Crash(
                                message: crash,
                                trace: traceToSuccessor(),
                                exploredStates: graph.count
                            ))) { return outcome }
                            continue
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
                            if let outcome = report(.crashed(Crash(
                                message: crash,
                                trace: traceToSuccessor(),
                                exploredStates: graph.count
                            ))) { return outcome }
                            isPruned = true
                            break
                        }
                        if !result.holds {
                            isPruned = true
                            break
                        }
                    }
                    if isPruned { continue }
                    if let fairness = action.fairness, successor != state {
                        // Fairness is WF_vars / SF_vars: only a step
                        // that changes a variable counts as enabled
                        // or taken.
                        if graph.enabledFairInstances[frontier] == nil {
                            graph.enabledFairInstances[frontier] =
                                [makeInstance()]
                        } else {
                            graph.enabledFairInstances[frontier]?
                                .insert(makeInstance())
                        }
                        graph.fairnessByInstance[makeInstance()] = fairness
                    }
                    // `@always` is `[][P]_vars`: a step that changes
                    // no variable is exempt, stuttering included.
                    if !model.actionProperties.isEmpty,
                       successor != state {
                        for name in model.actionProperties {
                            let result = stepPredicateHolds(
                                named: name, kind: "action property",
                                before: state, after: successor
                            )
                            if let crash = result.crash {
                                // Under -dfid an implied-action
                                // error reports as the action
                                // property failure (TLC exit 13).
                                let outcome: CheckResult =
                                    options.depthFirstDepth != nil
                                    ? .actionViolated(ActionViolation(
                                        property: name,
                                        trace: traceToSuccessor(),
                                        exploredStates: graph.count
                                            + (isNewIdentity ? 1 : 0)))
                                    : .crashed(Crash(
                                        message: crash,
                                        trace: traceToSuccessor(),
                                        exploredStates: graph.count))
                                if let reported = report(outcome) {
                                    return reported
                                }
                            }
                            if result.crash != nil { break }
                            if !result.holds {
                                if let outcome = report(
                                    .actionViolated(ActionViolation(
                                        property: name,
                                        trace: traceToSuccessor(),
                                        exploredStates: graph.count
                                            + (isNewIdentity ? 1 : 0)
                                    ))
                                ) { return outcome }
                                break
                            }
                        }
                    }
                    // `@refines`: the mapped step must be an
                    // abstract step (or stuttering), checked on
                    // every generated successor, seen or not: the
                    // step relation depends on the before state.
                    for context in refinements {
                        let mappedBefore = context.mapped(
                            state, model: model)
                        let mappedAfter = context.mapped(
                            successor, model: model)
                        if let crash = mappedBefore.crash
                            ?? mappedAfter.crash,
                           let outcome = report(.crashed(Crash(
                               message: crash,
                               trace: traceToSuccessor(),
                               exploredStates: graph.count
                           ))) { return outcome }
                        guard let before = mappedBefore.state,
                              let after = mappedAfter.state
                        else { continue }
                        let check = context.checkStep(
                            before: before, after: after)
                        if let crash = check.crash,
                           let outcome = report(.crashed(Crash(
                               message: crash,
                               trace: traceToSuccessor(),
                               exploredStates: graph.count
                           ))) { return outcome }
                        if check.violation != nil,
                           let outcome = report(refinementViolation(
                               context, trace: traceToSuccessor(),
                               exploredStates: graph.count
                                   + (isNewIdentity ? 1 : 0)
                           )) { return outcome }
                    }
                    if isNewIdentity,
                       let infiniteName = infiniteSetName(in: successor) {
                        if let outcome = report(.crashed(Crash(
                            message: "TLC has found a state in which the "
                                + "value of a variable contains \(infiniteName)",
                            trace: traceToSuccessor(),
                            exploredStates: graph.count
                        ))) { return outcome }
                        continue
                    }
                    let successorIndex: Int
                    if let existing = existingIndex {
                        successorIndex = existing
                    } else {
                        if graph.count >= maxStates {
                            return boundReached()
                        }
                        successorIndex = insertState(
                            successor,
                            depth: graph.depths[frontier] + 1,
                            parent: frontier,
                            actionIndex: actionIndex,
                            combination: step.combination,
                            identityFingerprint: successorFingerprint,
                            concreteFingerprint: hasIdentityTransform
                                ? stateFingerprint(of: successor)
                                : successorFingerprint)
                    }
                    // Edges are only read by liveness checking; a
                    // safety-only search (the benchmark shape) does
                    // not store the graph.
                    if hasTemporal {
                        var fairInstances: Set<ActionInstance> =
                            [makeInstance()]
                        for context in refinements
                        where context.hasTemporal {
                            if let before = context.mapped(
                                state, model: model).state,
                               let after = context.mapped(
                                successor, model: model).state {
                                fairInstances.formUnion(
                                    context.takenFairInstances(
                                        before: before, after: after))
                            }
                        }
                        for (fairnessIndex, entry)
                        in model.formulaFairness.enumerated() {
                            for (instanceIndex, instance)
                            in entry.instances.enumerated() {
                                // Derived solutions answer
                                // taken by fingerprint: the
                                // successor fingerprint is
                                // the concrete state's here
                                // (derivation excludes
                                // identity transforms).
                                let result: (
                                    taken: Bool, crash: String?
                                )
                                if let derived = derivedFairness[
                                    fairnessIndex][instanceIndex],
                                   let indices =
                                    fairnessStepSubscripts[fairnessIndex][instanceIndex]
                                {
                                    result = (
                                        taken: subscriptChanged(
                                            indices,
                                            before: state,
                                            after: successor)
                                            && derived
                                                .afterFingerprints
                                                .contains(
                                                    successorFingerprint),
                                        crash: nil)
                                } else {
                                    result = formulaStepTaken(
                                        step: instance.step,
                                        subscriptExpression:
                                            instance
                                                .subscriptExpression,
                                        model: model,
                                        before: state,
                                        after: successor,
                                        operators: operators)
                                }
                                if let crash = result.crash,
                                   let outcome = report(.crashed(Crash(
                                       message: crash,
                                       trace: traceToSuccessor(),
                                       exploredStates: graph.count
                                   ))) { return outcome }
                                if result.taken {
                                    let identity = ActionInstance(
                                        actionIndex: model.actions.count
                                            + fairnessIndex,
                                        arguments: instance.arguments)
                                    fairInstances.insert(identity)
                                    graph.fairnessByInstance[identity] =
                                        entry.fairness
                                }
                            }
                        }
                        // Derived assumptions answer by
                        // fingerprint, as taken above;
                        // any underived assumption keeps
                        // the whole per-edge evaluation.
                        let assumption: (
                            satisfies: Bool, crash: String?
                        )
                        if !derivedAssumptions.isEmpty,
                           derivedAssumptions.allSatisfy({
                               $0 != nil
                           })
                        {
                            assumption = (
                                satisfies:
                                    zip(
                                        derivedAssumptions,
                                        assumptionStepSubscripts
                                    ).allSatisfy {
                                        derived, indices in
                                        guard let derived,
                                              let indices
                                        else { return false }
                                        return !subscriptChanged(
                                            indices,
                                            before: state,
                                            after: successor)
                                            || derived
                                                .afterFingerprints
                                                .contains(
                                                    successorFingerprint)
                                    },
                                crash: nil)
                        } else {
                            assumption = assumptionSatisfied(
                                before: state, after: successor)
                        }
                        if let crash = assumption.crash,
                           let outcome = report(.crashed(Crash(
                               message: crash,
                               trace: traceToSuccessor(),
                               exploredStates: graph.count
                           ))) { return outcome }
                        var edge = GraphEdge(
                            to: successorIndex, instance: makeInstance(),
                            call: action.callDescription(
                                arguments: stepArguments),
                            fairInstances: fairInstances
                        )
                        edge.satisfiesSpecAssumptions =
                            assumption.satisfies
                        if !graph.edges[frontier].contains(edge) {
                            graph.edges[frontier].append(edge)
                        }
                    }
                }
            }
            if checkDeadlock, firstDeadlock == nil,
               expandable[frontier], !graph.hasEnabledAction[frontier],
               model.hasNextRelation || options.depthFirstDepth == nil {
                firstDeadlock = frontier
            }
        }
        // Expanded (or passed): the body leaves the frontier.
        // Initial bodies stay for trace replay.
        if dropBodies, graph.parents[frontier] >= 0 {
            graph.bodies[frontier] = nil
        }
        frontier += 1
    }

    if checkDeadlock, let firstDeadlock {
        return .deadlocked(Deadlock(
            trace: graph.traceSteps(to: firstDeadlock, model: model),
            exploredStates: graph.count
        ))
    }
    if let unwitnessed = model.possiblePredicates.first(
        where: { !witnessedPossible.contains($0) }
    ) {
        return .postconditionViolated(PostconditionViolation(
            name: "_POSSIBLE \(unwitnessed) was never witnessed",
            exploredStates: graph.count
        ))
    }
    // -dfid reaching its level limit is a successful run in TLC
    // (exit 0, with or without levels remaining), not a bound
    // report; liveness properties were refused up front.
    if let temporal = checkTemporalProperties(
        model: model, graph: graph, refinements: refinements) {
        return temporal
    }
    // Under -continue the recorded violation is only a fallback:
    // TLC records none, so a deadlock, unwitnessed _POSSIBLE, or
    // liveness failure above sets the outcome instead. (The
    // deviation kept: with nothing else failing, the recorded
    // violation is reported where TLC exits 0.)
    if let recorded {
        return withExploredStates(recorded, graph.count)
    }
    return .noViolationExhausted(exploredStates: graph.count)
}


/// A temporal property violated by a simulated behavior read
/// with a stuttering suffix (the final state repeats forever),
/// as TLC's simulator live-checks the trace. If a fair action
/// instance can still change the final state, the stuttering
/// extension is unfair and no violation is reported on this
/// trace.
private func simulationTemporalViolation(
    model: AnalyzedModel, traceStates: [[Value]], trace: [TraceStep],
    explored: Int, operators: OperatorTable,
    combinationsByAction: [[[Value]]],
    variableIndexByName: [String: Int]
) -> CheckResult? {
    guard let finalState = traceStates.last else { return nil }
    var operators = operators
    var expansionEnvironment = environment(
        for: finalState, model: model)
    for (actionIndex, action) in model.actions.enumerated()
    where action.fairness != nil {
        let steps = successors(
            of: finalState, action: action, model: model,
            combinations: combinationsByAction[actionIndex],
            environment: &expansionEnvironment,
            operators: &operators,
            variableIndexByName: variableIndexByName,
            variableNames: model.variables.map(\.name))
        if steps.contains(where: {
            $0.state != nil && $0.state != finalState
        }) {
            return nil
        }
    }
    for entry in model.formulaFairness {
        for instance in entry.instances
        where formulaFairnessEnabled(
            instance, model: model, state: finalState,
            operators: operators).enabled {
            return nil
        }
    }
    func values(named name: String) -> [Bool]? {
        guard let predicate = operators[name] else { return nil }
        var result: [Bool] = []
        for state in traceStates {
            guard let value = try? evaluate(
                predicate.expression,
                environment: environment(for: state, model: model),
                operators: operators,
                variables: model.variables.map(\.name)
            ), case .bool(let holds) = value else { return nil }
            result.append(holds)
        }
        return result
    }
    for property in model.temporalProperties {
        guard let predicate = values(named: property.name),
              let final = predicate.last else { continue }
        if let initialName = property.initialPredicateName,
           values(named: initialName)?.first != true {
            continue
        }
        let violated: Bool
        if let step = property.stepExpression,
           let subscriptExpression = property.stepSubscriptExpression {
            // The stuttering suffix takes no A-step, so
            // recurrence always fails here (fairness that
            // could force a step returned above); occurrence
            // fails when the trace itself took none.
            let tookStep = zip(traceStates, traceStates.dropFirst())
                .contains { before, after in
                    formulaStepTaken(
                        step: step,
                        subscriptExpression: subscriptExpression,
                        model: model, before: before, after: after,
                        operators: operators).taken
                }
            violated = property.kind == .eventually ? !tookStep : true
        } else {
            switch property.kind {
            case .eventually:
                violated = !predicate.contains(true)
            case .alwaysEventually, .eventuallyAlways:
                violated = !final
            case .leadsTo:
                guard let targetName = property.targetName,
                      let target = values(named: targetName) else {
                    continue
                }
                violated = predicate.indices.contains { index in
                    predicate[index]
                        && !target[index...].contains(true)
                }
            case .alwaysImpliesAlways:
                guard let targetName = property.targetName,
                      let target = values(named: targetName) else {
                    continue
                }
                var seenPredicate = false
                violated = predicate.indices.contains { index in
                    seenPredicate = seenPredicate || predicate[index]
                    return seenPredicate && !target[index]
                }
            }
        }
        if violated {
            let kind: TemporalPropertyKind = switch property.kind {
            case .eventually: .eventually
            case .alwaysEventually: .alwaysEventually
            case .eventuallyAlways: .eventuallyAlways
            case .leadsTo: .leadsTo(target: property.targetName ?? "")
            case .alwaysImpliesAlways: .always
            }
            return .temporalViolated(TemporalViolation(
                property: property.name, kind: kind,
                trace: trace, loopBackToState: trace.count - 1,
                loopAction: nil, exploredStates: explored))
        }
    }
    return nil
}

/// `-simulate` / `-generate`: random traces from a random initial
/// state, checking invariants, action properties, constraints, and
/// deadlock along the way, as TLC's simulator does. The choice of
/// successor is a seeded LCG over the enabled successors, so a run
/// reproduces for a given `-seed`. Temporal properties are not
/// decided by finite traces and are ignored here (a state-level
/// PROPERTY is an initial-state invariant by then, and is
/// checked). Explored states count every state visited.
private func runSimulation(
    model: AnalyzedModel, maxStates: Int, checkDeadlock: Bool,
    options: CheckOptions, simulation: CheckOptions.Simulation
) -> CheckResult {
    var operators = model.operatorTable
    let combinationsByAction = model.actions.map {
        argumentCombinations($0.parameters)
    }
    let variableIndexByName = Dictionary(
        uniqueKeysWithValues: model.variables.enumerated().map {
            ($0.element.name, $0.offset)
        }
    )
    let variableNames = model.variables.map(\.name)
    let refinements = refinementContexts(for: model)
    var rngState = UInt64(bitPattern: Int64(options.seed)) &* 2_654_435_761 + 1
    func nextRandom(_ bound: Int) -> Int {
        rngState = rngState &* 6_364_136_223_846_793_005
            &+ 1_442_695_040_888_963_407
        return Int((rngState >> 33) % UInt64(max(bound, 1)))
    }
    func evaluateBool(
        _ expression: Expr, in state: [Value],
        before: [Value]? = nil, parameter: String? = nil
    ) -> (holds: Bool?, crash: String?) {
        var environment = environment(for: state, model: model)
        if let before, let parameter {
            for (variable, value) in zip(model.variables, before) {
                environment["\(parameter).\(variable.name)"] = value
            }
        }
        do throws(TLAError) {
            let value = try evaluate(
                expression, environment: &environment,
                operators: &operators,
                variables: model.variables.map(\.name)
            )
            guard case .bool(let holds) = value else {
                return (nil, "predicate did not evaluate to Bool")
            }
            return (holds, nil)
        } catch {
            return (nil, crashMessage(error))
        }
    }
    func violatedInvariant(
        in state: [Value], initial: Bool
    ) -> (invariant: AnalyzedInvariant?, crash: String?) {
        for invariant in model.invariants
        where initial || !invariant.initialOnly {
            let result = evaluateBool(invariant.expression, in: state)
            if let crash = result.crash {
                return (nil, "invariant '\(invariant.name)' crashed: \(crash)")
            }
            if result.holds != true { return (invariant, nil) }
        }
        return (nil, nil)
    }
    func constraintHolds(in state: [Value]) -> (holds: Bool, crash: String?) {
        for name in model.constraints {
            guard let predicate = operators[name] else {
                return (false, "unknown predicate '\(name)'")
            }
            let result = evaluateBool(predicate.expression, in: state)
            if let crash = result.crash { return (false, crash) }
            if result.holds != true { return (false, nil) }
        }
        return (true, nil)
    }

    guard !model.initialStates.isEmpty else {
        return .crashed(Crash(
            message: "There is no state satisfying the initial "
                + "state predicate.",
            trace: [], exploredStates: 0
        ))
    }
    var explored = 0
    var recorded: CheckResult?
    var witnessedPossible: Set<String> = []
    let traceCount = max(simulation.traces, 0)
    for traceIndex in 0..<traceCount {
        TLCRuntime.shared.diameter = traceIndex + 1
        TLCRuntime.shared.traceID = traceIndex + 1
        TLCRuntime.shared.traceActionCounts = [:]
        TLCRuntime.shared.currentAction = model.specInitName ?? "Init"
        TLCRuntime.shared.currentActionLine = 0
        // The simulator filters the initial pool by the state
        // constraint (after invariant checking, so a constraint
        // does not shield an invariant); an empty pool is TLC's
        // own error.
        var initialPool = model.initialStates
        var outcome: CheckResult?
        if !model.constraints.isEmpty {
            var kept: [[Value]] = []
            for candidate in initialPool {
                TLCRuntime.shared.level = 1
                TLCRuntime.shared.trace = [zip(
                    model.variables, candidate).map {
                        VariableValue(name: $0.name, value: $1)
                    }]
                let check = violatedInvariant(
                    in: candidate, initial: true)
                if let crash = check.crash {
                    outcome = .crashed(Crash(
                        message: crash,
                        trace: [TraceStep(
                            action: nil,
                            state: displayState(candidate, model: model))],
                        exploredStates: explored + 1))
                    break
                }
                if let invariant = check.invariant {
                    outcome = .violated(Violation(
                        invariant: invariant.name,
                        trace: [TraceStep(
                            action: nil,
                            state: displayState(candidate, model: model))],
                        exploredStates: explored + 1,
                        isProperty: invariant.isProperty))
                    break
                }
                let constraint = constraintHolds(in: candidate)
                if let crash = constraint.crash {
                    outcome = .crashed(Crash(
                        message: crash,
                        trace: [TraceStep(
                            action: nil,
                            state: displayState(candidate, model: model))],
                        exploredStates: explored + 1))
                    break
                }
                if constraint.holds { kept.append(candidate) }
            }
            if outcome == nil {
                if kept.isEmpty {
                    outcome = .crashed(Crash(
                        message: "There is no state satisfying the "
                            + "initial state predicate and the "
                            + "state-constraint(s).",
                        trace: [], exploredStates: explored))
                } else {
                    initialPool = kept
                }
            }
        }
        var state = initialPool[nextRandom(initialPool.count)]
        var trace = [TraceStep(
            action: nil, state: displayState(state, model: model))]
        var traceStates: [[Value]] = [state]
        explored += 1
        TLCRuntime.shared.initialStates += 1
        func setRuntime(level: Int) {
            let runtime = TLCRuntime.shared
            runtime.level = level
            runtime.trace = trace.map(\.state)
            runtime.distinctStates = explored
            runtime.generatedStates = explored
        }
        setRuntime(level: 1)
        let initialCheck = outcome == nil
            ? violatedInvariant(in: state, initial: true)
            : (invariant: nil, crash: nil)
        if let crash = initialCheck.crash {
            outcome = .crashed(Crash(
                message: crash, trace: trace, exploredStates: explored))
        } else if let invariant = initialCheck.invariant {
            outcome = .violated(Violation(
                invariant: invariant.name, trace: trace,
                exploredStates: explored,
                isProperty: invariant.isProperty))
        }
        if outcome == nil {
            for context in refinements {
                let mapped = context.mapped(state, model: model)
                if let crash = mapped.crash {
                    outcome = .crashed(Crash(
                        message: crash, trace: trace,
                        exploredStates: explored))
                    break
                }
                guard let mappedState = mapped.state else { continue }
                let check = context.checkInitial(mappedState)
                if let crash = check.crash {
                    outcome = .crashed(Crash(
                        message: crash, trace: trace,
                        exploredStates: explored))
                    break
                }
                if check.violation != nil {
                    outcome = .temporalViolated(TemporalViolation(
                        property: context.refinement.name,
                        kind: .refines, trace: trace,
                        loopBackToState: nil, loopAction: nil,
                        exploredStates: explored))
                    break
                }
            }
        }
        for name in model.possiblePredicates
        where !witnessedPossible.contains(name) {
            if let predicate = operators[name],
               evaluateBool(predicate.expression, in: state).holds == true {
                witnessedPossible.insert(name)
            }
        }
        var step = 0
        while outcome == nil,
              simulation.depth < 0 || step < simulation.depth {
            if explored >= maxStates {
                outcome = .noViolationWithinBound(
                    exploredStates: explored, bound: maxStates)
                break
            }
            setRuntime(level: step + 1)
            var expansionEnvironment = environment(
                for: state, model: model)
            var entries: [(
                call: String, actionName: String,
                state: [Value]?, crash: String?, pickGuards: [Expr],
                arguments: [Value]
            )] = []
            for (actionIndex, action) in model.actions.enumerated() {
                for successor in successors(
                    of: state, action: action, model: model,
                    combinations: combinationsByAction[actionIndex],
                    environment: &expansionEnvironment,
                    operators: &operators,
                    variableIndexByName: variableIndexByName,
                    variableNames: variableNames
                ) {
                    entries.append((
                        call: action.callDescription(
                            arguments: combinationsByAction[actionIndex][
                                successor.combination]),
                        actionName: action.name,
                        state: successor.state, crash: successor.crash,
                        pickGuards: successor.pickGuards,
                        arguments: combinationsByAction[actionIndex][
                            successor.combination]))
                }
            }
            // Random order, then the first entry that survives:
            // invariants are checked before a constraint can
            // remove a successor, as in TLC's simulator.
            for index in entries.indices.reversed() where index > 0 {
                entries.swapAt(index, nextRandom(index + 1))
            }
            var advanced = false
            var generatedAny = false
            // sched=rl scores each candidate transition: plain
            // names read the current state, primed names the
            // candidate successor.
            if simulation.reinforcementLearning,
               let rewardName = model.rewardName,
               let reward = operators[rewardName] {
                for entry in entries {
                    guard let successor = entry.state else { continue }
                    var rewardEnvironment = environment(
                        for: state, model: model)
                    for (variable, value) in zip(
                        model.variables, successor) {
                        rewardEnvironment[variable.name + "'"] = value
                    }
                    do throws(TLAError) {
                        let value = try evaluate(
                            reward.expression,
                            environment: &rewardEnvironment,
                            operators: &operators,
                            variables: model.variables.map(\.name))
                        guard case .int = value else {
                            outcome = .crashed(Crash(
                                message: "TLC expected a integer "
                                    + "value, but did not find one.",
                                trace: trace, exploredStates: explored))
                            break
                        }
                    } catch {
                        outcome = .crashed(Crash(
                            message: crashMessage(error),
                            trace: trace, exploredStates: explored))
                        break
                    }
                }
                if outcome != nil { break }
            }
            for entry in entries {
                if let crash = entry.crash {
                    var crashTrace = trace
                    crashTrace.append(TraceStep(
                        action: entry.call,
                        state: displayState(state, model: model)))
                    outcome = .crashed(Crash(
                        message: crash, trace: crashTrace,
                        exploredStates: explored))
                    break
                }
                guard let successor = entry.state else { continue }
                generatedAny = true
                TLCRuntime.shared.currentAction = entry.actionName
                var successorTrace = trace
                successorTrace.append(TraceStep(
                    action: entry.call,
                    state: displayState(successor, model: model)))
                setRuntime(level: step + 2)
                let check = violatedInvariant(
                    in: successor, initial: false)
                if let crash = check.crash {
                    outcome = .crashed(Crash(
                        message: crash, trace: successorTrace,
                        exploredStates: explored + 1))
                    break
                }
                if let invariant = check.invariant {
                    outcome = .violated(Violation(
                        invariant: invariant.name, trace: successorTrace,
                        exploredStates: explored + 1,
                        isProperty: invariant.isProperty))
                    break
                }
                let constraint = constraintHolds(in: successor)
                if let crash = constraint.crash {
                    outcome = .crashed(Crash(
                        message: crash, trace: successorTrace,
                        exploredStates: explored + 1))
                    break
                }
                guard constraint.holds else { continue }
                // Deferred PickSuccessor guards evaluate against
                // the finished successor in simulation too.
                var pickEnvironment = environment(for: state, model: model)
                for (variable, value) in zip(model.variables, successor) {
                    pickEnvironment[variable.name + "'"] = value
                }
                for guardExpression in entry.pickGuards {
                    let picked = (try? evaluate(
                        guardExpression, environment: &pickEnvironment,
                        operators: &operators,
                        variables: model.variables.map(\.name)
                    )) == .bool(true)
                    if !picked {
                        outcome = .crashed(Crash(
                            message: "PickSuccessor asked whether to "
                                + "extend the behavior, but there is "
                                + "no interactive input",
                            trace: successorTrace,
                            exploredStates: explored + 1))
                        break
                    }
                }
                if outcome != nil { break }
                var pruned = false
                for name in model.actionConstraints {
                    guard let predicate = operators[name] else { continue }
                    let result = evaluateBool(
                        predicate.expression, in: successor,
                        before: state,
                        parameter: predicate.beforeParameterName)
                    if let crash = result.crash {
                        outcome = .crashed(Crash(
                            message: "action constraint '\(name)' "
                                + "crashed: \(crash)",
                            trace: successorTrace,
                            exploredStates: explored + 1))
                        pruned = true
                        break
                    }
                    if result.holds != true {
                        pruned = true
                        break
                    }
                }
                if outcome != nil { break }
                guard !pruned else { continue }
                if successor != state {
                    for name in model.actionProperties {
                        guard let predicate = operators[name] else {
                            continue
                        }
                        let result = evaluateBool(
                            predicate.expression, in: successor,
                            before: state,
                            parameter: predicate.beforeParameterName)
                        // An implied action failing in simulation
                        // is a temporal property violation (TLC
                        // exit 13), crash included.
                        if result.crash != nil || result.holds != true {
                            outcome = .temporalViolated(TemporalViolation(
                                property: name, kind: .always,
                                trace: successorTrace,
                                loopBackToState: nil, loopAction: nil,
                                exploredStates: explored + 1))
                            break
                        }
                    }
                    if outcome != nil { break }
                }
                // `@refines` safety along the simulated trace, as
                // in the exhaustive search.
                for context in refinements {
                    let mappedBefore = context.mapped(state, model: model)
                    let mappedAfter = context.mapped(
                        successor, model: model)
                    if let crash = mappedBefore.crash
                        ?? mappedAfter.crash {
                        outcome = .crashed(Crash(
                            message: crash, trace: successorTrace,
                            exploredStates: explored + 1))
                        break
                    }
                    guard let before = mappedBefore.state,
                          let after = mappedAfter.state
                    else { continue }
                    let check = context.checkStep(
                        before: before, after: after)
                    if let crash = check.crash {
                        outcome = .crashed(Crash(
                            message: crash, trace: successorTrace,
                            exploredStates: explored + 1))
                        break
                    }
                    if check.violation != nil {
                        outcome = .temporalViolated(TemporalViolation(
                            property: context.refinement.name,
                            kind: .refines, trace: successorTrace,
                            loopBackToState: nil, loopAction: nil,
                            exploredStates: explored + 1))
                        break
                    }
                }
                if outcome != nil { break }
                for name in model.possiblePredicates
                where !witnessedPossible.contains(name) {
                    if let predicate = operators[name],
                       evaluateBool(
                           predicate.expression, in: successor
                       ).holds == true {
                        witnessedPossible.insert(name)
                    }
                }
                TLCRuntime.shared.actionCounts[entry.actionName, default: 0] += 1
                TLCRuntime.shared.traceActionCounts[
                    entry.actionName, default: 0] += 1
                state = successor
                trace = successorTrace
                traceStates.append(successor)
                explored += 1
                step += 1
                advanced = true
                break
            }
            if outcome == nil, !advanced {
                // In simulation a constraint that removes every
                // successor is deadlock, unlike BFS where the
                // generated successor counts as enabled.
                _ = generatedAny
                if checkDeadlock {
                    outcome = .deadlocked(Deadlock(
                        trace: trace, exploredStates: explored))
                }
                break
            }
        }
        // Temporal properties over the simulated behavior plus a
        // stuttering suffix, unless a fair action can still move
        // (then the stuttering extension is unfair).
        if outcome == nil, !model.temporalProperties.isEmpty {
            outcome = simulationTemporalViolation(
                model: model, traceStates: traceStates, trace: trace,
                explored: explored, operators: operators,
                combinationsByAction: combinationsByAction,
                variableIndexByName: variableIndexByName)
        }
        TLCRuntime.shared.finishedTraceLevels.append(step)
        TLCRuntime.shared.simulatedTraces.append(trace)
        if let outcome {
            if options.continueAfterViolation {
                if recorded == nil { recorded = outcome }
            } else {
                return outcome
            }
        }
    }
    if let recorded { return recorded }
    if let unwitnessed = model.possiblePredicates.first(
        where: { !witnessedPossible.contains($0) }
    ) {
        return .postconditionViolated(PostconditionViolation(
            name: "_POSSIBLE \(unwitnessed) was never witnessed",
            exploredStates: explored
        ))
    }
    return .noViolationExhausted(exploredStates: explored)
}

/// A recorded `-continue` outcome with the final explored count.
private func withExploredStates(
    _ result: CheckResult, _ exploredStates: Int
) -> CheckResult {
    switch result {
    case .violated(let violation):
        return .violated(Violation(
            invariant: violation.invariant, trace: violation.trace,
            exploredStates: exploredStates,
            isProperty: violation.isProperty))
    case .actionViolated(let violation):
        return .actionViolated(ActionViolation(
            property: violation.property, trace: violation.trace,
            exploredStates: exploredStates))
    case .crashed(let crash):
        return .crashed(Crash(
            message: crash.message, trace: crash.trace,
            exploredStates: exploredStates))
    default:
        return result
    }
}

/// The name of an infinite set contained in a value, if any. TLC
/// cannot fingerprint Nat / Int / STRING / Seq(S), so a state
/// variable holding one (nested included) is an evaluation failure.
func infiniteSetName(in value: borrowing Value) -> String? {
    switch value {
    case .infiniteSet(.interval):
        // A long interval is held by its bounds and fingerprints
        // fine in TLC, unlike Nat / Seq(S).
        return nil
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
    case .enumeration(_, _, let payloads):
        for payload in payloads {
            if let name = infiniteSetName(in: payload.value) {
                return name
            }
        }
        return nil
    case .int, .bool, .string, .modelValue:
        return nil
    }
}

func infiniteSetName(
    in state: borrowing [Value]
) -> String? {
    for index in state.indices {
        if let name = infiniteSetName(in: state[index]) {
            return name
        }
    }
    return nil
}

func crashMessage(_ error: TLAError) -> String {
    if case .evaluation(let message) = error {
        return message
    }
    return error.description
}

func environment(
    for state: borrowing [Value], model: borrowing AnalyzedModel
) -> Environment {
    model.constantEnvironment.withState(
        state,
        variableIDs: model.variableIDs.count == state.count
            ? model.variableIDs
            : model.variables.map(\.nameID))
}

/// A materialised copy of a borrowed state body: the one
/// copy successor generation cannot avoid, since the
/// successor is a new body sharing the unchanged variables'
/// payloads.
func copiedState(_ state: borrowing [Value]) -> [Value] {
    var copy: [Value] = []
    copy.reserveCapacity(state.count)
    for index in state.indices {
        copy.append(state[index])
    }
    return copy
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
///
/// Borrowing (forty-second slice): the state body, action,
/// model, and combinations are borrowed, and the caller's
/// environment is threaded `inout` with the parameter bindings
/// restored by trail on exit, so one environment serves every
/// action of a state expansion. Results carry the combination
/// index, not a copy of its argument array; callers derive the
/// arguments from their combinations table only when a trace,
/// instance, or parent link actually needs them. The loops
/// below index into parameters, paths, guards, and assignments
/// in place: iterating them by value copied each
/// `AnalyzedParameter` / `ActionPath` (and retained their
/// strings and arrays) per combination, which the philosophers
/// profile put at roughly a third of all `swift_retain` calls.
func successors(
    of state: borrowing [Value],
    action: borrowing AnalyzedAction,
    model: borrowing AnalyzedModel,
    combinations: borrowing [[Value]],
    environment: inout Environment,
    operators: inout OperatorTable,
    variableIndexByName: borrowing [String: Int],
    variableNames: borrowing [String],
    deferPickSuccessor: Bool = true
) -> [(combination: Int, state: [Value]?,
        crash: String?, pickGuards: [Expr])] {
    // PickSuccessor guards defer until the finished successor is
    // known to be new or seen (see TLCRuntime.deferPickSuccessor).
    // The parallel search passes false: a model mentioning
    // PickSuccessor is not pure and never reaches it, and the
    // run-global flag must not be mutated from worker threads.
    if deferPickSuccessor {
        TLCRuntime.shared.deferPickSuccessor = true
    }
    // Parameter bindings are trail-scoped: whatever the
    // environment held for those names (a shadowed constant, or
    // nothing) is back in place when the next action expands.
    let savedParameters = environment.savedValues(
        forIDs: action.parameters.indices.map {
            action.parameters[$0].nameID
        })
    defer {
        environment.restore(savedParameters)
        if deferPickSuccessor {
            TLCRuntime.shared.deferPickSuccessor = false
        }
    }
    // The call description is not built here: most generated
    // successors are already seen and never display it. Callers
    // build it from the action and arguments when a trace, a
    // parent link, or an edge actually needs it.
    var results: [(combination: Int, state: [Value]?,
                   crash: String?, pickGuards: [Expr])] = []
    results.reserveCapacity(combinations.count)
    // PickSuccessor guards per path, once: recomputing them per
    // generated successor allocated an array for every step.
    // Most actions have none; the scan for one is cheaper than
    // building the per-path arrays on every expansion (the
    // queue benchmark expands 44k states through here).
    var hasPickSuccessor = false
    for pathIndex in action.paths.indices where !hasPickSuccessor {
        for guardIndex in action.paths[pathIndex].guards.indices {
            if case .functionCall(let name, _) =
                action.paths[pathIndex].guards[guardIndex].kind,
               name == "PickSuccessor" {
                hasPickSuccessor = true
                break
            }
        }
    }
    let pickGuardsByPath: [[Expr]] = hasPickSuccessor
        ? action.paths.indices.map { pathIndex in
            action.paths[pathIndex].guards.compactMap { guardExpression in
                if case .functionCall(let name, let arguments)
                    = guardExpression.kind, name == "PickSuccessor" {
                    return arguments.first?.value
                }
                return nil
            }
        }
        : []
    for combinationIndex in combinations.indices {
        for parameterIndex in action.parameters.indices {
            environment.set(
                combinations[combinationIndex][parameterIndex],
                forID: action.parameters[parameterIndex].nameID)
        }
        for pathIndex in action.paths.indices {
            do throws(TLAError) {
                var enabled = true
                for guardIndex in action.paths[pathIndex].guards.indices {
                    let value = try evaluate(
                        action.paths[pathIndex].guards[guardIndex],
                        environment: &environment,
                        operators: &operators,
                        variables: variableNames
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
                if !action.paths[pathIndex].primeConstraints.isEmpty {
                    // Relational path: successors are the solver's
                    // solutions for the constraints plus the
                    // assignments and UNCHANGED variables, read as
                    // primed equalities.
                    var conjuncts = action.paths[pathIndex].primeConstraints
                    for assignmentIndex
                    in action.paths[pathIndex].assignments.indices {
                        let name =
                            action.paths[pathIndex]
                                .assignments[assignmentIndex].name
                        let value =
                            action.paths[pathIndex]
                                .assignments[assignmentIndex].value
                        conjuncts.append(Expr(
                            .binary(
                                .equal,
                                Expr(
                                    .prime(Expr(
                                        .identifier(name),
                                        line: value.line
                                    )),
                                    line: value.line
                                ),
                                value
                            ),
                            line: value.line
                        ))
                    }
                    for name in action.paths[pathIndex].unchangedNames {
                        conjuncts.append(Expr(
                            .unchanged(Expr(.identifier(name), line: action.paths[pathIndex].guards.first?.line ?? 0)),
                            line: action.paths[pathIndex].guards.first?.line ?? 0
                        ))
                    }
                    let predicate = conjuncts.dropFirst().reduce(conjuncts[0]) {
                        Expr(.binary(.and, $0, $1), line: $1.line)
                    }
                    var solver = PredicateSolver(
                        variables: variableNames.map { $0 },
                        operators: operators, primed: true
                    )
                    let solutions = try solver.solve(
                        predicate, environment: environment, bound: [],
                        assignment: [:], domains: [:], depth: 0
                    )
                    var seen: Set<[Value]> = []
                    for solution in solutions {
                        var next = copiedState(state)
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
                            results.append((combination: combinationIndex, state: next, crash: nil, pickGuards: hasPickSuccessor ? pickGuardsByPath[pathIndex] : []))
                        }
                    }
                    continue
                }
                var next = copiedState(state)
                for assignmentIndex
                in action.paths[pathIndex].assignments.indices {
                    let name =
                        action.paths[pathIndex]
                            .assignments[assignmentIndex].name
                    guard let index = variableIndexByName[name] else {
                        throw TLAError.evaluation(
                            message: "unknown variable '\(name)'"
                        )
                    }
                    let assigned = try evaluate(
                        action.paths[pathIndex]
                            .assignments[assignmentIndex].value,
                        environment: &environment,
                        operators: &operators,
                        variables: variableNames
                    )
                    if let type = model.variableTypes[name] {
                        next[index] = normalized(assigned, as: type)
                    } else {
                        next[index] = assigned
                    }
                }
                results.append((combination: combinationIndex, state: next, crash: nil, pickGuards: hasPickSuccessor ? pickGuardsByPath[pathIndex] : []))
            } catch {
                results.append((combination: combinationIndex, state: nil, crash: crashMessage(error), pickGuards: []))
            }
        }
    }
    return results
}

/// Every combination of parameter values, in domain order (Int -3 first),
/// so traces are deterministic.
func argumentCombinations(_ parameters: [AnalyzedParameter]) -> [[Value]] {
    parameters.reduce([[]]) { combinations, parameter in
        combinations.flatMap { combination in
            parameter.domain.map { combination + [$0] }
        }
    }
}
