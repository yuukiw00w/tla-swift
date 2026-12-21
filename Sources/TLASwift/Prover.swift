/// Inductive invariant proving: the minimal TLAPM analogue.
///
/// The model checker explores reachable states; the prover
/// discharges the two induction obligations
///
///     Init => Inv        Inv /\ Next => Inv'
///
/// by searching for a counterexample *step* over every state
/// satisfying the invariant, reachable or not. A refutation is
/// therefore not necessarily a reachable violation -- it may
/// only show the invariant is not inductive and needs
/// strengthening -- and a proof needs no state bound.
///
/// The step search is exact for the linear integer fragment:
/// each action path, parameter combination, and disjunctive
/// branch of `Inv /\ guards /\ ~Inv'` becomes a system of
/// linear integer constraints, decided by Fourier-Motzkin
/// elimination. Infeasible means that branch has no
/// counterexample step. Feasible gives a witness state, which
/// is verified by exact evaluation (the invariant holds before,
/// the action really steps to a state breaking it) before it
/// is reported as a refutation. Anything the fragment cannot
/// decide -- a nonlinear conjunct the witness does not satisfy,
/// a relevant variable of a non-linear type, an evaluation
/// trap, a branch or constraint explosion -- is `undecided`
/// with a reason, never a guessed proof. Conjuncts outside the
/// fragment are dropped from the constraint system, which only
/// enlarges it: infeasibility of the enlarged system is still
/// a proof, and a witness still has to verify exactly.
///
/// This is deliberately far from TLAPM: no proof syntax
/// (`THEOREM` / `PROOF` steps), no temporal reasoning, no
/// backends (SMT, Isabelle, Zenon), no library lemmas. It
/// proves safety invariants of the analysed model only, and
/// without the checker's search pruning: `@constraint` /
/// `@actionConstraint` / VIEW / SYMMETRY assumptions are not
/// used, so a proof here implies the invariant in the checker,
/// while a refuting step might be one the checker prunes.

/// A counterexample to an induction obligation: a state
/// satisfying the invariant (the initial state, for the
/// initial obligation) from which one step breaks it. The
/// before state need not be reachable.
public struct ProofCounterexample: Equatable, Sendable {
    public enum Obligation: Equatable, Sendable {
        /// `Init => Inv` fails in this initial state.
        case initial
        /// `Inv /\ Next => Inv'` fails through this action call,
        /// printed as in a counterexample trace
        /// (`transfer(from: .alice, to: .bob, amount: -3)`).
        case step(action: String)
    }

    public let obligation: Obligation
    /// The invariant (or strengthening lemma) that fails.
    public let invariant: String
    public let before: [VariableValue]
    /// The state the step reaches; nil for the initial
    /// obligation.
    public let after: [VariableValue]?

    public init(
        obligation: Obligation, invariant: String,
        before: [VariableValue], after: [VariableValue]?
    ) {
        self.obligation = obligation
        self.invariant = invariant
        self.before = before
        self.after = after
    }
}

/// The outcome of an inductive proof attempt.
public enum ProofResult: Equatable, Sendable {
    /// Every obligation was discharged: the named invariants
    /// (and lemmas) hold in every reachable state, with no
    /// state bound. `obligations` counts the initial
    /// obligation plus one step obligation per action.
    case proved(invariants: [String], obligations: Int)
    /// A verified counterexample step (or initial state).
    case refuted(ProofCounterexample)
    /// The linear fragment could not decide; `obligation`
    /// names where (`Init`, or an action name) when known.
    case undecided(reason: String, obligation: String?)

    public var isProved: Bool {
        if case .proved = self { return true }
        return false
    }
}

/// Proves the invariants of a Swift model by induction.
///
/// By default every invariant is proved together: the
/// induction hypothesis is their conjunction, which is how an
/// invariant that is not inductive alone is strengthened --
/// add the strengthening fact as another invariant, or name a
/// Bool computed property in `lemmas` to conjoin it without
/// making it a checked invariant. `invariants` selects a
/// subset to prove (the hypothesis is then that subset plus
/// the lemmas). Unknown names throw a semantic error.
public func prove(
    source: String,
    moduleName: String,
    invariants: [String]? = nil,
    lemmas: [String] = [],
    files: [String: String] = [:]
) throws(TLAError) -> ProofResult {
    try runWithLargeStack { () throws(TLAError) -> ProofResult in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        let model = try parseAndAnalyze(
            source: source, moduleName: moduleName, files: files,
            checkAbstract: false, maxStates: 100_000)
        return try proveModel(
            model, invariants: invariants, lemmas: lemmas)
    }
}

/// Proves the invariants of a TLA+ module (its `.cfg`
/// INVARIANTs, or the inferred ones without a `.cfg`) by
/// induction, with the same result shape as `prove`.
public func proveTLA(
    source: String,
    config: String? = nil,
    invariants: [String]? = nil,
    lemmas: [String] = [],
    modules: [String: String] = [:]
) throws(TLAError) -> ProofResult {
    try runWithLargeStack { () throws(TLAError) -> ProofResult in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        let parsedConfig: TLAConfig?
        if let config {
            parsedConfig = try parseTLAConfig(source: config)
        } else {
            parsedConfig = nil
        }
        TLCRuntime.shared.reset()
        let (_, model) = try lowerTLAModule(
            source: source, config: parsedConfig, modules: modules)
        return try proveModel(
            model, invariants: invariants, lemmas: lemmas)
    }
}

// MARK: - Obligation driver

private struct ProofPredicate {
    let name: String
    /// The predicate with operator calls inlined, so state
    /// variables appear directly for substitution and linear
    /// extraction. Exact evaluation uses the same expression;
    /// inlining is semantics-preserving for pure operators.
    let expanded: Expr
}

func proveModel(
    _ model: AnalyzedModel,
    invariants selected: [String]?,
    lemmas: [String]
) throws(TLAError) -> ProofResult {
    let operatorsByName = model.operatorsByName
    var predicates: [ProofPredicate] = []
    let chosen = selected ?? model.invariants.map(\.name)
    for name in chosen {
        guard let invariant = model.invariants.first(
            where: { $0.name == name }
        ) else {
            throw TLAError.semantic(
                line: nil, message: "unknown invariant '\(name)'")
        }
        predicates.append(ProofPredicate(
            name: name,
            expanded: expandOperators(
                invariant.expression, operators: operatorsByName)))
    }
    for name in lemmas {
        guard let lemma = operatorsByName[name],
              lemma.parameters.isEmpty,
              lemma.returnType == .bool
        else {
            throw TLAError.semantic(
                line: nil,
                message: "unknown lemma '\(name)' (a lemma is a Bool "
                    + "computed property or invariant)")
        }
        if predicates.contains(where: { $0.name == name }) { continue }
        predicates.append(ProofPredicate(
            name: name,
            expanded: expandOperators(
                lemma.expression, operators: operatorsByName)))
    }
    guard !predicates.isEmpty else {
        return .undecided(
            reason: "the model has no invariant to prove",
            obligation: nil)
    }
    if model.assumeOnly {
        return .undecided(
            reason: "an ASSUME-only module has no state graph",
            obligation: nil)
    }

    var prover = Prover(model: model, predicates: predicates)
    return prover.run()
}

private struct Prover {
    let model: AnalyzedModel
    let predicates: [ProofPredicate]
    var operators: OperatorTable
    let variableNames: [String]
    let variableIndexByName: [String: Int]
    var undecided: (reason: String, obligation: String?)?

    init(model: AnalyzedModel, predicates: [ProofPredicate]) {
        self.model = model
        self.predicates = predicates
        operators = model.operatorTable
        variableNames = model.variables.map(\.name)
        variableIndexByName = Dictionary(
            uniqueKeysWithValues: model.variables.enumerated().map {
                ($0.element.name, $0.offset)
            })
    }

    mutating func run() -> ProofResult {
        if let impure = impureNameInRelevantExpressions() {
            return .undecided(
                reason: "the model reads the TLC runtime ('\(impure)'), "
                    + "whose value depends on the search, not the state",
                obligation: nil)
        }
        // Init => Inv, over every initial state.
        for initial in model.initialStates {
            switch evaluatePredicates(in: initial) {
            case .holds:
                continue
            case .fails(let name):
                return .refuted(ProofCounterexample(
                    obligation: .initial, invariant: name,
                    before: variableValues(initial), after: nil))
            case .crashed(let message):
                recordUndecided(
                    "invariant evaluation traps in an initial state: "
                        + message,
                    obligation: "Init")
            }
        }
        // Inv /\ Next => Inv', one action at a time. A verified
        // refutation wins over an undecided branch elsewhere.
        for action in model.actions {
            if let counterexample = stepCounterexample(for: action) {
                return .refuted(counterexample)
            }
        }
        if let undecided {
            return .undecided(
                reason: undecided.reason,
                obligation: undecided.obligation)
        }
        return .proved(
            invariants: predicates.map(\.name),
            obligations: 1 + model.actions.count)
    }

    mutating func recordUndecided(_ reason: String, obligation: String?) {
        if undecided == nil {
            undecided = (reason, obligation)
        }
    }

    func variableValues(_ state: [Value]) -> [VariableValue] {
        zip(model.variables, state).map {
            VariableValue(name: $0.name, value: $1)
        }
    }

    enum PredicateOutcome {
        case holds
        case fails(String)
        case crashed(String)
    }

    mutating func evaluatePredicates(
        in state: [Value]
    ) -> PredicateOutcome {
        var environment = environment(for: state, model: model)
        for predicate in predicates {
            do throws(TLAError) {
                let value = try evaluate(
                    predicate.expanded, environment: &environment,
                    operators: &operators, variables: variableNames)
                guard case .bool(let holds) = value else {
                    return .crashed(
                        "predicate '\(predicate.name)' did not "
                            + "evaluate to Bool")
                }
                if !holds { return .fails(predicate.name) }
            } catch {
                return .crashed(
                    "predicate '\(predicate.name)' crashed: "
                        + crashMessage(error))
            }
        }
        return .holds
    }

    func impureNameInRelevantExpressions() -> String? {
        var expressions = predicates.map(\.expanded)
        for action in model.actions {
            for path in action.paths {
                expressions += path.guards
                expressions += path.primeConstraints
                expressions += path.assignments.map(\.value)
            }
        }
        for expression in expressions {
            if let name = firstImpureName(in: expression) {
                return name
            }
        }
        return nil
    }
}

private func firstImpureName(in expression: Expr) -> String? {
    switch expression.kind {
    case .identifier(let name), .functionCall(let name, _):
        let plain = name.split(separator: "!").last.map(String.init)
            ?? name
        if impureNames.contains(plain) { return plain }
    default:
        break
    }
    for child in expressionChildren(of: expression) {
        if let name = firstImpureName(in: child) { return name }
    }
    return nil
}

// MARK: - Expression rewriting

/// Free identifier names in an expression (binder names are
/// not free in their bodies; domains are read outside).
private func freeIdentifiers(
    _ expression: Expr, bound: Set<String> = []
) -> Set<String> {
    switch expression.kind {
    case .identifier(let name):
        return bound.contains(name) ? [] : [name]
    case .quantified(_, let binders, let body),
         .functionConstructor(let binders, let body):
        var names = Set<String>()
        for binder in binders {
            names.formUnion(freeIdentifiers(binder.domain, bound: bound))
        }
        names.formUnion(freeIdentifiers(
            body, bound: bound.union(binders.flatMap(\.boundNames))))
        return names
    case .setBuilder(let element, let binders, let predicate):
        var names = Set<String>()
        for binder in binders {
            names.formUnion(freeIdentifiers(binder.domain, bound: bound))
        }
        let inner = bound.union(binders.flatMap(\.boundNames))
        names.formUnion(freeIdentifiers(element, bound: inner))
        if let predicate {
            names.formUnion(freeIdentifiers(predicate, bound: inner))
        }
        return names
    case .choose(let binder, let body):
        return freeIdentifiers(binder.domain, bound: bound)
            .union(freeIdentifiers(
                body, bound: bound.union(binder.boundNames)))
    case .lambda(let parameters, let body):
        return freeIdentifiers(
            body, bound: bound.union(parameters))
    case .letIn(let bindings, let body):
        var names = Set<String>()
        for binding in bindings {
            names.formUnion(freeIdentifiers(
                binding.value, bound: bound.union(binding.parameters)))
        }
        names.formUnion(freeIdentifiers(
            body, bound: bound.union(bindings.map(\.name))))
        return names
    default:
        var names = Set<String>()
        for child in expressionChildren(of: expression) {
            names.formUnion(freeIdentifiers(child, bound: bound))
        }
        return names
    }
}

/// Rebuilds an expression, replacing free identifiers through
/// `replace`. Returns nil when a binder would capture a name
/// a replacement mentions (the caller treats that as
/// undecided rather than renaming).
private func substituting(
    _ expression: Expr,
    bound: Set<String> = [],
    replacementFreeNames: Set<String>,
    replace: (String) -> Expr?
) -> Expr? {
    func rebuild(_ expr: Expr, _ bound: Set<String>) -> Expr? {
        switch expr.kind {
        case .identifier(let name):
            if bound.contains(name) { return expr }
            return replace(name) ?? expr
        case .literal, .memberAccess, .nilLiteral, .trap:
            return expr
        case .unary(let op, let inner):
            return rebuild(inner, bound).map {
                Expr(.unary(op, $0), line: expr.line)
            }
        case .unwrap(let inner):
            return rebuild(inner, bound).map {
                Expr(.unwrap($0), line: expr.line)
            }
        case .tail(let inner):
            return rebuild(inner, bound).map {
                Expr(.tail(base: $0), line: expr.line)
            }
        case .prime(let inner):
            return rebuild(inner, bound).map {
                Expr(.prime($0), line: expr.line)
            }
        case .unchanged(let inner):
            return rebuild(inner, bound).map {
                Expr(.unchanged($0), line: expr.line)
            }
        case .always(let inner):
            return rebuild(inner, bound).map {
                Expr(.always($0), line: expr.line)
            }
        case .eventually(let inner):
            return rebuild(inner, bound).map {
                Expr(.eventually($0), line: expr.line)
            }
        case .enabled(let inner):
            return rebuild(inner, bound).map {
                Expr(.enabled($0), line: expr.line)
            }
        case .binary(let op, let left, let right):
            guard let newLeft = rebuild(left, bound),
                  let newRight = rebuild(right, bound)
            else { return nil }
            return Expr(.binary(op, newLeft, newRight), line: expr.line)
        case .coalesce(let left, let right):
            guard let newLeft = rebuild(left, bound),
                  let newRight = rebuild(right, bound)
            else { return nil }
            return Expr(.coalesce(newLeft, newRight), line: expr.line)
        case .leadsTo(let left, let right):
            guard let newLeft = rebuild(left, bound),
                  let newRight = rebuild(right, bound)
            else { return nil }
            return Expr(.leadsTo(newLeft, newRight), line: expr.line)
        case .conditional(let condition, let thenExpr, let elseExpr):
            guard let newCondition = rebuild(condition, bound),
                  let newThen = rebuild(thenExpr, bound),
                  let newElse = rebuild(elseExpr, bound)
            else { return nil }
            return Expr(
                .conditional(
                    condition: newCondition, then: newThen,
                    else: newElse),
                line: expr.line)
        case .dictionaryLiteral(let entries):
            var newEntries: [DictionaryLiteralEntry] = []
            for entry in entries {
                guard let key = rebuild(entry.key, bound),
                      let value = rebuild(entry.value, bound)
                else { return nil }
                newEntries.append(DictionaryLiteralEntry(
                    key: key, value: value))
            }
            return Expr(.dictionaryLiteral(newEntries), line: expr.line)
        case .arrayLiteral(let elements):
            guard let new = rebuildAll(elements, bound) else {
                return nil
            }
            return Expr(.arrayLiteral(new), line: expr.line)
        case .setLiteral(let elements):
            guard let new = rebuildAll(elements, bound) else {
                return nil
            }
            return Expr(.setLiteral(new), line: expr.line)
        case .index(let base, let key):
            guard let newBase = rebuild(base, bound),
                  let newKey = rebuild(key, bound)
            else { return nil }
            return Expr(
                .index(base: newBase, key: newKey), line: expr.line)
        case .tlaIndex(let base, let key):
            guard let newBase = rebuild(base, bound),
                  let newKey = rebuild(key, bound)
            else { return nil }
            return Expr(
                .tlaIndex(base: newBase, key: newKey), line: expr.line)
        case .dictionaryUpdate(let base, let key, let value):
            guard let newBase = rebuild(base, bound),
                  let newKey = rebuild(key, bound),
                  let newValue = rebuild(value, bound)
            else { return nil }
            return Expr(
                .dictionaryUpdate(
                    base: newBase, key: newKey, value: newValue),
                line: expr.line)
        case .arrayUpdate(let base, let key, let value):
            guard let newBase = rebuild(base, bound),
                  let newKey = rebuild(key, bound),
                  let newValue = rebuild(value, bound)
            else { return nil }
            return Expr(
                .arrayUpdate(
                    base: newBase, index: newKey, value: newValue),
                line: expr.line)
        case .append(let base, let element):
            guard let newBase = rebuild(base, bound),
                  let newElement = rebuild(element, bound)
            else { return nil }
            return Expr(
                .append(base: newBase, element: newElement),
                line: expr.line)
        case .setInsert(let base, let element):
            guard let newBase = rebuild(base, bound),
                  let newElement = rebuild(element, bound)
            else { return nil }
            return Expr(
                .setInsert(base: newBase, element: newElement),
                line: expr.line)
        case .setRemove(let base, let element):
            guard let newBase = rebuild(base, bound),
                  let newElement = rebuild(element, bound)
            else { return nil }
            return Expr(
                .setRemove(base: newBase, element: newElement),
                line: expr.line)
        case .member(let base, let name):
            return rebuild(base, bound).map {
                Expr(.member(base: $0, name: name), line: expr.line)
            }
        case .call(let base, let method, let arguments):
            guard let newBase = rebuild(base, bound),
                  let newArguments = rebuildAll(arguments, bound)
            else { return nil }
            return Expr(
                .call(base: newBase, method: method,
                      arguments: newArguments),
                line: expr.line)
        case .functionCall(let name, let arguments):
            var newArguments: [CallArgument] = []
            for argument in arguments {
                guard let value = rebuild(argument.value, bound)
                else { return nil }
                newArguments.append(CallArgument(
                    label: argument.label, value: value))
            }
            return Expr(
                .functionCall(name: name, arguments: newArguments),
                line: expr.line)
        case .quantified(let isUniversal, let binders, let body):
            guard let newBinders = rebuildBinders(binders, bound),
                  let newBody = rebuildBound(
                      body, bound,
                      adding: binders.flatMap(\.boundNames))
            else { return nil }
            return Expr(
                .quantified(
                    isUniversal: isUniversal, binders: newBinders,
                    body: newBody),
                line: expr.line)
        case .functionConstructor(let binders, let body):
            guard let newBinders = rebuildBinders(binders, bound),
                  let newBody = rebuildBound(
                      body, bound,
                      adding: binders.flatMap(\.boundNames))
            else { return nil }
            return Expr(
                .functionConstructor(binders: newBinders, body: newBody),
                line: expr.line)
        case .setBuilder(let element, let binders, let predicate):
            guard let newBinders = rebuildBinders(binders, bound),
                  let newElement = rebuildBound(
                      element, bound,
                      adding: binders.flatMap(\.boundNames))
            else { return nil }
            var newPredicate: Expr?
            if let predicate {
                guard let rebuilt = rebuildBound(
                    predicate, bound,
                    adding: binders.flatMap(\.boundNames))
                else { return nil }
                newPredicate = rebuilt
            }
            return Expr(
                .setBuilder(
                    element: newElement, binders: newBinders,
                    predicate: newPredicate),
                line: expr.line)
        case .functionSet(let domain, let codomain):
            guard let newDomain = rebuild(domain, bound),
                  let newCodomain = rebuild(codomain, bound)
            else { return nil }
            return Expr(
                .functionSet(domain: newDomain, codomain: newCodomain),
                line: expr.line)
        case .recordSet(let fields):
            var newFields: [TLARecordField] = []
            for field in fields {
                guard let domain = rebuild(field.domain, bound)
                else { return nil }
                newFields.append(TLARecordField(
                    name: field.name, domain: domain))
            }
            return Expr(.recordSet(fields: newFields), line: expr.line)
        case .except(let base, let updates):
            guard let newBase = rebuild(base, bound) else { return nil }
            var newUpdates: [TLAExceptUpdate] = []
            for update in updates {
                var path: [TLAExceptUpdate.Component] = []
                for component in update.path {
                    switch component {
                    case .key(let key):
                        guard let newKey = rebuild(key, bound)
                        else { return nil }
                        path.append(.key(newKey))
                    case .field(let field):
                        path.append(.field(field))
                    }
                }
                guard let value = rebuild(update.value, bound)
                else { return nil }
                newUpdates.append(TLAExceptUpdate(
                    path: path, value: value))
            }
            return Expr(
                .except(base: newBase, updates: newUpdates),
                line: expr.line)
        case .choose(let binder, let body):
            guard let newBinders = rebuildBinders([binder], bound),
                  let newBody = rebuildBound(
                      body, bound, adding: binder.boundNames)
            else { return nil }
            return Expr(
                .choose(binder: newBinders[0], body: newBody),
                line: expr.line)
        case .letIn(let bindings, let body):
            var newBindings: [TLALetBinding] = []
            for binding in bindings {
                guard let value = rebuildBound(
                    binding.value, bound, adding: binding.parameters)
                else { return nil }
                var copy = TLALetBinding(
                    name: binding.name,
                    parameters: binding.parameters, value: value)
                copy.operatorParameters = binding.operatorParameters
                newBindings.append(copy)
            }
            guard let newBody = rebuildBound(
                body, bound, adding: bindings.map(\.name))
            else { return nil }
            return Expr(
                .letIn(bindings: newBindings, body: newBody),
                line: expr.line)
        case .actionBox(let body, let subscriptExpression, let isAlways):
            guard let newBody = rebuild(body, bound),
                  let newSubscript = rebuild(subscriptExpression, bound)
            else { return nil }
            return Expr(
                .actionBox(
                    body: newBody, subscript: newSubscript,
                    isAlways: isAlways),
                line: expr.line)
        case .actionDiamond(let body, let subscriptExpression):
            guard let newBody = rebuild(body, bound),
                  let newSubscript = rebuild(subscriptExpression, bound)
            else { return nil }
            return Expr(
                .actionDiamond(body: newBody, subscript: newSubscript),
                line: expr.line)
        case .fairness(let isStrong, let subscriptExpression, let action):
            guard let newSubscript = rebuild(subscriptExpression, bound),
                  let newAction = rebuild(action, bound)
            else { return nil }
            return Expr(
                .fairness(
                    isStrong: isStrong, subscript: newSubscript,
                    action: newAction),
                line: expr.line)
        case .lambda(let parameters, let body):
            guard let newBody = rebuildBound(
                body, bound, adding: parameters)
            else { return nil }
            return Expr(
                .lambda(parameters: parameters, body: newBody),
                line: expr.line)
        case .label(let name, let body):
            return rebuild(body, bound).map {
                Expr(.label(name: name, body: $0), line: expr.line)
            }
        case .subexpression(let base, let selector):
            return rebuild(base, bound).map {
                Expr(
                    .subexpression(base: $0, selector: selector),
                    line: expr.line)
            }
        }
    }
    func rebuildAll(_ exprs: [Expr], _ bound: Set<String>) -> [Expr]? {
        var result: [Expr] = []
        for expr in exprs {
            guard let rebuilt = rebuild(expr, bound) else { return nil }
            result.append(rebuilt)
        }
        return result
    }
    func rebuildBinders(
        _ binders: [TLABinder], _ bound: Set<String>
    ) -> [TLABinder]? {
        var result: [TLABinder] = []
        for binder in binders {
            guard let domain = rebuild(binder.domain, bound)
            else { return nil }
            var copy = TLABinder(
                name: binder.name, domain: domain)
            copy.tupleNames = binder.tupleNames
            result.append(copy)
        }
        return result
    }
    func rebuildBound(
        _ expr: Expr, _ bound: Set<String>, adding names: [String]
    ) -> Expr? {
        // Capture: a binder shadowing a name a replacement
        // mentions would change the replacement's meaning.
        if !Set(names).isDisjoint(with: replacementFreeNames),
           !freeIdentifiers(expr, bound: bound).isDisjoint(
               with: Set(names)) {
            // Only a problem when a substitution actually
            // happens under the binder; the conservative
            // answer is to give up on this expression.
            return nil
        }
        return rebuild(expr, bound.union(names))
    }
    return rebuild(expression, bound)
}

/// Inlines pure operator calls (helpers, computed properties,
/// referenced invariants) so state variables appear directly.
/// Recursion and operator parameters stop the inlining; what
/// remains unexpanded is simply outside the linear fragment.
private func expandOperators(
    _ expression: Expr,
    operators: [String: AnalyzedOperator],
    depth: Int = 0
) -> Expr {
    guard depth < 16 else { return expression }
    switch expression.kind {
    case .functionCall(let name, let arguments):
        let expandedArguments = arguments.map {
            CallArgument(
                label: $0.label,
                value: expandOperators(
                    $0.value, operators: operators, depth: depth + 1))
        }
        guard let op = operators[name],
              op.operatorParameters.isEmpty,
              op.parameters.count == arguments.count
        else {
            return Expr(
                .functionCall(name: name, arguments: expandedArguments),
                line: expression.line)
        }
        let replacements = Dictionary(
            uniqueKeysWithValues: zip(
                op.parameters.map(\.name),
                expandedArguments.map(\.value)))
        let freeNames = replacements.values.reduce(into: Set<String>()) {
            $0.formUnion(freeIdentifiers($1))
        }
        guard let body = substituting(
            op.expression, replacementFreeNames: freeNames,
            replace: { replacements[$0] })
        else {
            return Expr(
                .functionCall(name: name, arguments: expandedArguments),
                line: expression.line)
        }
        return expandOperators(
            body, operators: operators, depth: depth + 1)
    case .identifier(let name):
        if let op = operators[name], op.parameters.isEmpty,
           op.operatorParameters.isEmpty {
            return expandOperators(
                op.expression, operators: operators, depth: depth + 1)
        }
        return expression
    default:
        // Rebuild through the substitution machinery with an
        // identity replacement, expanding children first via
        // a structural walk.
        return expandChildren(
            expression, operators: operators, depth: depth)
    }
}

private func expandChildren(
    _ expression: Expr,
    operators: [String: AnalyzedOperator],
    depth: Int
) -> Expr {
    // A one-off structural rebuild: substitute nothing, but
    // expand every child. The substitution helper cannot
    // express this, so walk the kinds that can contain a call
    // in the supported subset and leave the rest as written
    // (their subexpressions stay outside the fragment).
    func expand(_ expr: Expr) -> Expr {
        expandOperators(expr, operators: operators, depth: depth + 1)
    }
    switch expression.kind {
    case .unary(let op, let inner):
        return Expr(.unary(op, expand(inner)), line: expression.line)
    case .binary(let op, let left, let right):
        return Expr(
            .binary(op, expand(left), expand(right)),
            line: expression.line)
    case .conditional(let condition, let thenExpr, let elseExpr):
        return Expr(
            .conditional(
                condition: expand(condition), then: expand(thenExpr),
                else: expand(elseExpr)),
            line: expression.line)
    case .index(let base, let key):
        return Expr(
            .index(base: expand(base), key: expand(key)),
            line: expression.line)
    case .tlaIndex(let base, let key):
        return Expr(
            .tlaIndex(base: expand(base), key: expand(key)),
            line: expression.line)
    case .dictionaryUpdate(let base, let key, let value):
        return Expr(
            .dictionaryUpdate(
                base: expand(base), key: expand(key),
                value: expand(value)),
            line: expression.line)
    case .member(let base, let name):
        return Expr(
            .member(base: expand(base), name: name),
            line: expression.line)
    case .call(let base, let method, let arguments):
        return Expr(
            .call(
                base: expand(base), method: method,
                arguments: arguments.map(expand)),
            line: expression.line)
    case .coalesce(let left, let right):
        return Expr(
            .coalesce(expand(left), expand(right)),
            line: expression.line)
    case .unwrap(let inner):
        return Expr(.unwrap(expand(inner)), line: expression.line)
    case .prime(let inner):
        return Expr(.prime(expand(inner)), line: expression.line)
    case .label(let name, let body):
        return Expr(
            .label(name: name, body: expand(body)),
            line: expression.line)
    case .quantified(let isUniversal, let binders, let body):
        return Expr(
            .quantified(
                isUniversal: isUniversal, binders: binders,
                body: expand(body)),
            line: expression.line)
    default:
        return expression
    }
}

/// Disjunctive normal form: branches of conjuncts, with
/// negation pushed to the leaves. Nil when the branch cap is
/// exceeded.
private func dnf(_ expression: Expr, negated: Bool) -> [[Expr]]? {
    let branchCap = 256
    func cross(_ left: [[Expr]], _ right: [[Expr]]) -> [[Expr]]? {
        guard left.count * right.count <= branchCap else { return nil }
        return left.flatMap { l in right.map { l + $0 } }
    }
    switch expression.kind {
    case .label(_, let body):
        return dnf(body, negated: negated)
    case .unary(.not, let inner):
        return dnf(inner, negated: !negated)
    case .binary(.and, let left, let right):
        if negated {
            guard let l = dnf(left, negated: true),
                  let r = dnf(right, negated: true),
                  l.count + r.count <= branchCap
            else { return nil }
            return l + r
        }
        guard let l = dnf(left, negated: false),
              let r = dnf(right, negated: false)
        else { return nil }
        return cross(l, r)
    case .binary(.or, let left, let right):
        if negated {
            guard let l = dnf(left, negated: true),
                  let r = dnf(right, negated: true)
            else { return nil }
            return cross(l, r)
        }
        guard let l = dnf(left, negated: false),
              let r = dnf(right, negated: false),
              l.count + r.count <= branchCap
        else { return nil }
        return l + r
    case .binary(.implies, let left, let right):
        if negated {
            guard let l = dnf(left, negated: false),
                  let r = dnf(right, negated: true)
            else { return nil }
            return cross(l, r)
        }
        guard let l = dnf(left, negated: true),
              let r = dnf(right, negated: false),
              l.count + r.count <= branchCap
        else { return nil }
        return l + r
    case .binary(.iff, let left, let right):
        let first = negated
            ? (dnf(left, negated: false), dnf(right, negated: true))
            : (dnf(left, negated: false), dnf(right, negated: false))
        let second = negated
            ? (dnf(left, negated: true), dnf(right, negated: false))
            : (dnf(left, negated: true), dnf(right, negated: true))
        guard let a = first.0, let b = first.1,
              let c = second.0, let d = second.1,
              let ab = cross(a, b), let cd = cross(c, d),
              ab.count + cd.count <= branchCap
        else { return nil }
        return ab + cd
    case .conditional(let condition, let thenExpr, let elseExpr):
        guard let c = dnf(condition, negated: false),
              let notC = dnf(condition, negated: true),
              let thenBranches = dnf(thenExpr, negated: negated),
              let elseBranches = dnf(elseExpr, negated: negated),
              let first = cross(c, thenBranches),
              let second = cross(notC, elseBranches),
              first.count + second.count <= branchCap
        else { return nil }
        return first + second
    default:
        let leaf = negated
            ? Expr(.unary(.not, expression), line: expression.line)
            : expression
        return [[leaf]]
    }
}

// MARK: - Linear integer fragment

/// A linear form over proof variables: `sum(coeff * var) +
/// constant`. Proof variables are state variables, dictionary
/// entries (`balances[.alice]`), and -- for a relational
/// action path -- after-state variables.
private struct LinearForm {
    var coefficients: [String: Int] = [:]
    var constant = 0

    var isConstant: Bool { coefficients.isEmpty }

    func adding(_ other: LinearForm, sign: Int) -> LinearForm? {
        var result = self
        let (constant, overflow) = result.constant.addingReportingOverflow(
            sign * other.constant)
        guard !overflow else { return nil }
        result.constant = constant
        for (name, coefficient) in other.coefficients {
            let (sum, overflow) = (result.coefficients[name] ?? 0)
                .addingReportingOverflow(sign * coefficient)
            guard !overflow else { return nil }
            if sum == 0 {
                result.coefficients[name] = nil
            } else {
                result.coefficients[name] = sum
            }
        }
        return result
    }

    func scaled(by factor: Int) -> LinearForm? {
        var result = LinearForm()
        let (constant, overflow) = constant.multipliedReportingOverflow(
            by: factor)
        guard !overflow else { return nil }
        result.constant = constant
        for (name, coefficient) in coefficients {
            let (product, overflow) = coefficient
                .multipliedReportingOverflow(by: factor)
            guard !overflow else { return nil }
            if product != 0 { result.coefficients[name] = product }
        }
        return result
    }
}

/// `sum(coeff * var) <= rhs`.
private struct LinearConstraint {
    var coefficients: [String: Int]
    var rhs: Int

    /// Divides through by the gcd, keeping coefficients small
    /// across elimination rounds.
    mutating func normalize() {
        coefficients = coefficients.filter { $0.value != 0 }
        var divisor = abs(rhs)
        for coefficient in coefficients.values {
            divisor = gcd(divisor, abs(coefficient))
        }
        if divisor > 1 {
            // Only divide when it is exact for every term;
            // rhs may not share the coefficients' gcd.
            let coefficientGCD = coefficients.values.reduce(0) {
                gcd($0, abs($1))
            }
            if coefficientGCD > 1, rhs % coefficientGCD == 0 {
                coefficients = coefficients.mapValues {
                    $0 / coefficientGCD
                }
                rhs /= coefficientGCD
            }
        }
    }
}

private func gcd(_ a: Int, _ b: Int) -> Int {
    var a = a
    var b = b
    while b != 0 {
        (a, b) = (b, a % b)
    }
    return a
}

private func floorDiv(_ numerator: Int, _ denominator: Int) -> Int {
    let quotient = numerator / denominator
    if numerator % denominator != 0,
       (numerator < 0) != (denominator < 0) {
        return quotient - 1
    }
    return quotient
}

private func ceilDiv(_ numerator: Int, _ denominator: Int) -> Int {
    -floorDiv(-numerator, denominator)
}

private enum LinearSolution {
    case infeasible
    case witness([String: Int])
    /// Rationally feasible but no integer witness was found,
    /// or elimination blew past its caps.
    case undecided(String)
}

/// Fourier-Motzkin elimination over the integers. Rational
/// infeasibility is integer infeasibility, so `.infeasible`
/// is a proof; a witness is extracted by back-substitution
/// and still verified exactly by the caller.
private func solveLinear(
    _ constraints: [LinearConstraint], variables: [String]
) -> LinearSolution {
    let constraintCap = 4096
    let magnitudeCap = 1_000_000_000_000
    var system = constraints
    for index in system.indices { system[index].normalize() }
    // One stage per eliminated variable, for back-substitution:
    // the system as it was before eliminating that variable.
    var stages: [(variable: String, system: [LinearConstraint])] = []
    // Eliminate sparsely-occurring variables first.
    var remaining = variables
    while !remaining.isEmpty {
        let variable = remaining.min { left, right in
            system.count { $0.coefficients[left] != nil }
                < system.count { $0.coefficients[right] != nil }
        }!
        remaining.removeAll { $0 == variable }
        stages.append((variable, system))
        var positive: [LinearConstraint] = []
        var negative: [LinearConstraint] = []
        var rest: [LinearConstraint] = []
        for constraint in system {
            let coefficient = constraint.coefficients[variable] ?? 0
            if coefficient > 0 {
                positive.append(constraint)
            } else if coefficient < 0 {
                negative.append(constraint)
            } else {
                rest.append(constraint)
            }
        }
        var next = rest
        for pos in positive {
            for neg in negative {
                // (-cNeg) * pos + cPos * neg eliminates the
                // variable (both multipliers positive).
                let posCoefficient = pos.coefficients[variable]!
                let negCoefficient = neg.coefficients[variable]!
                var combined = LinearConstraint(
                    coefficients: [:], rhs: 0)
                var overflowed = false
                func accumulate(
                    _ constraint: LinearConstraint, _ factor: Int
                ) {
                    let (rhs, rhsOverflow) = combined.rhs
                        .addingReportingOverflow(
                            factor * constraint.rhs)
                    if rhsOverflow { overflowed = true }
                    combined.rhs = rhs
                    for (name, coefficient) in constraint.coefficients
                    where name != variable {
                        let (product, productOverflow) = coefficient
                            .multipliedReportingOverflow(by: factor)
                        let (sum, sumOverflow) = (combined
                            .coefficients[name] ?? 0)
                            .addingReportingOverflow(product)
                        if productOverflow || sumOverflow {
                            overflowed = true
                        }
                        combined.coefficients[name] = sum
                    }
                }
                accumulate(pos, -negCoefficient)
                accumulate(neg, posCoefficient)
                if overflowed
                    || abs(combined.rhs) > magnitudeCap
                    || combined.coefficients.values.contains(
                        where: { abs($0) > magnitudeCap }) {
                    return .undecided(
                        "linear elimination coefficients grew too large")
                }
                combined.normalize()
                next.append(combined)
                if next.count > constraintCap {
                    return .undecided(
                        "linear elimination produced too many "
                            + "constraints")
                }
            }
        }
        system = next
    }
    for constraint in system where constraint.rhs < 0 {
        return .infeasible
    }
    // Back-substitute in reverse elimination order. At a
    // variable's stage, its constraints mention only it and
    // variables eliminated later (already chosen).
    var witness: [String: Int] = [:]
    for stage in stages.reversed() {
        var lower: Int?
        var upper: Int?
        for constraint in stage.system {
            guard let coefficient = constraint
                .coefficients[stage.variable]
            else { continue }
            var rest = constraint.rhs
            for (name, other) in constraint.coefficients
            where name != stage.variable {
                rest -= other * (witness[name] ?? 0)
            }
            // coefficient * x <= rest
            if coefficient > 0 {
                let bound = floorDiv(rest, coefficient)
                upper = upper.map { min($0, bound) } ?? bound
            } else {
                let bound = ceilDiv(rest, coefficient)
                lower = lower.map { max($0, bound) } ?? bound
            }
        }
        let value: Int
        if let lower, let upper {
            guard lower <= upper else {
                return .undecided(
                    "the step constraints are rationally feasible "
                        + "but no integer witness was found")
            }
            value = lower
        } else if let lower {
            value = lower
        } else if let upper {
            value = min(upper, 0)
        } else {
            value = 0
        }
        witness[stage.variable] = value
    }
    return .witness(witness)
}

// MARK: - Constraint extraction

/// Where a proof variable lives in a concrete state, for
/// witness reconstruction.
private struct ProofVariable {
    let stateName: String
    /// The dictionary key, for an entry variable.
    let dictionaryKey: Value?
    let after: Bool
}

extension Prover {
    /// The proof-variable key for a state variable or one of
    /// its dictionary entries.
    func proofKey(
        stateName: String, dictionaryKey: Value? = nil,
        after: Bool = false
    ) -> String {
        var key = stateName
        if let dictionaryKey {
            key += "\u{1}\(dictionaryKey)"
        }
        if after { key += "\u{2}" }
        return key
    }

    func isIntegerVariable(_ name: String) -> Bool {
        switch model.variableTypes[name] {
        case .int, nil:
            // A TLA+ variable has no declared type; treat it
            // as an integer when the fragment mentions it
            // linearly. Exact witness verification keeps a
            // wrong guess from becoming a refutation, and
            // infeasibility over the integers implies
            // infeasibility over any subset of values the
            // variable could actually hold... only when the
            // extracted constraints really constrain it as an
            // integer, which is what mentioning it linearly
            // means.
            return true
        default:
            return false
        }
    }

    func isDictionaryVariable(_ name: String) -> Bool {
        if case .dictionary(_, .int, _) = model.variableTypes[name] {
            return true
        }
        return false
    }

    /// The linear form of an expression, when it is in the
    /// fragment. `after` reads primed (after-state) variables.
    func linearForm(
        _ expression: Expr, after: Bool = false
    ) -> (form: LinearForm, variables: [String: ProofVariable])? {
        switch expression.kind {
        case .literal(.int(let value)):
            return (LinearForm(constant: value), [:])
        case .identifier(let name):
            if let constant = model.constantValues[name],
               case .int(let value) = constant {
                return (LinearForm(constant: value), [:])
            }
            guard variableIndexByName[name] != nil,
                  isIntegerVariable(name)
            else { return nil }
            let key = proofKey(stateName: name, after: after)
            return (
                LinearForm(coefficients: [key: 1]),
                [key: ProofVariable(
                    stateName: name, dictionaryKey: nil, after: after)]
            )
        case .unary(.negate, let inner):
            guard let inner = linearForm(inner, after: after),
                  let scaled = inner.form.scaled(by: -1)
            else { return nil }
            return (scaled, inner.variables)
        case .binary(.add, let left, let right),
             .binary(.subtract, let left, let right):
            let sign: Int
            if case .binary(.add, _, _) = expression.kind {
                sign = 1
            } else {
                sign = -1
            }
            guard let leftForm = linearForm(left, after: after),
                  let rightForm = linearForm(right, after: after),
                  let sum = leftForm.form.adding(
                      rightForm.form, sign: sign)
            else { return nil }
            return (
                sum,
                leftForm.variables.merging(rightForm.variables) {
                    first, _ in first
                }
            )
        case .binary(.multiply, let left, let right):
            guard let leftForm = linearForm(left, after: after),
                  let rightForm = linearForm(right, after: after)
            else { return nil }
            if leftForm.form.isConstant {
                guard let scaled = rightForm.form.scaled(
                    by: leftForm.form.constant)
                else { return nil }
                return (scaled, rightForm.variables)
            }
            if rightForm.form.isConstant {
                guard let scaled = leftForm.form.scaled(
                    by: rightForm.form.constant)
                else { return nil }
                return (scaled, leftForm.variables)
            }
            return nil
        case .prime(let inner):
            return linearForm(inner, after: true)
        case .label(_, let body):
            return linearForm(body, after: after)
        case .index(let base, let key), .tlaIndex(let base, let key):
            return dictionaryEntryForm(
                base: base, key: key, after: after)
        default:
            return nil
        }
    }

    /// `balances[.alice]` as a proof variable, through
    /// dictionary updates and literals (the shape an invariant
    /// takes after an assignment is substituted into it).
    func dictionaryEntryForm(
        base: Expr, key: Expr, after: Bool
    ) -> (form: LinearForm, variables: [String: ProofVariable])? {
        guard case .literal(let keyValue) = key.kind else {
            return nil
        }
        switch base.kind {
        case .identifier(let name):
            guard isDictionaryVariable(name) else { return nil }
            let proofKey = proofKey(
                stateName: name, dictionaryKey: keyValue, after: after)
            return (
                LinearForm(coefficients: [proofKey: 1]),
                [proofKey: ProofVariable(
                    stateName: name, dictionaryKey: keyValue,
                    after: after)]
            )
        case .prime(let inner):
            return dictionaryEntryForm(
                base: inner, key: key, after: true)
        case .dictionaryUpdate(let innerBase, let updateKey, let value):
            guard case .literal(let updateKeyValue) = updateKey.kind
            else { return nil }
            if updateKeyValue == keyValue {
                return linearForm(value, after: after)
            }
            return dictionaryEntryForm(
                base: innerBase, key: key, after: after)
        case .except(let innerBase, let updates):
            // Apply updates in order, last matching key wins.
            for update in updates.reversed() {
                guard update.path.count == 1,
                      case .key(let updateKey) = update.path[0],
                      case .literal(let updateKeyValue) = updateKey.kind
                else { return nil }
                if updateKeyValue == keyValue {
                    return linearForm(update.value, after: after)
                }
            }
            return dictionaryEntryForm(
                base: innerBase, key: key, after: after)
        case .dictionaryLiteral(let entries):
            for entry in entries {
                if case .literal(let entryKey) = entry.key.kind,
                   entryKey == keyValue {
                    return linearForm(entry.value, after: after)
                }
            }
            return nil
        default:
            return nil
        }
    }

    /// Constraints from one leaf conjunct. Alternatives are
    /// disjunctive splits (`x \in {1, 2}`); a leaf outside the
    /// fragment contributes no constraint (see the file
    /// header for why that stays sound).
    func extractConstraints(
        _ leaf: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        switch leaf.kind {
        case .label(_, let body):
            return extractConstraints(body)
        case .unary(.not, let inner):
            return extractNegated(inner)
        case .binary(let op, let left, let right):
            switch op {
            case .less, .lessOrEqual, .greater, .greaterOrEqual,
                 .equal, .notEqual:
                return comparisonConstraints(
                    op: op, left: left, right: right)
            case .membership, .notMembership:
                return membershipConstraints(
                    negated: op == .notMembership,
                    left: left, right: right)
            default:
                return [([], [:])]
            }
        default:
            return [([], [:])]
        }
    }

    func extractNegated(
        _ inner: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        switch inner.kind {
        case .binary(let op, let left, let right):
            let flipped: BinaryOperator?
            switch op {
            case .less: flipped = .greaterOrEqual
            case .lessOrEqual: flipped = .greater
            case .greater: flipped = .lessOrEqual
            case .greaterOrEqual: flipped = .less
            case .equal: flipped = .notEqual
            case .notEqual: flipped = .equal
            case .membership:
                return membershipConstraints(
                    negated: true, left: left, right: right)
            case .notMembership:
                return membershipConstraints(
                    negated: false, left: left, right: right)
            default: flipped = nil
            }
            guard let flipped else { return [([], [:])] }
            return comparisonConstraints(
                op: flipped, left: left, right: right)
        case .label(_, let body):
            return extractNegated(body)
        default:
            return [([], [:])]
        }
    }

    func comparisonConstraints(
        op: BinaryOperator, left: Expr, right: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        guard let leftForm = linearForm(left),
              let rightForm = linearForm(right),
              let difference = leftForm.form.adding(
                  rightForm.form, sign: -1)
        else { return [([], [:])] }
        let variables = leftForm.variables.merging(
            rightForm.variables) { first, _ in first }
        // difference <op> 0  becomes  coefficients <= rhs.
        func constraint(_ adjustment: Int) -> LinearConstraint {
            LinearConstraint(
                coefficients: difference.coefficients,
                rhs: -difference.constant + adjustment)
        }
        switch op {
        case .less:
            return [([constraint(-1)], variables)]
        case .lessOrEqual:
            return [([constraint(0)], variables)]
        case .greater:
            guard let negated = difference.scaled(by: -1) else {
                return [([], [:])]
            }
            return [(
                [LinearConstraint(
                    coefficients: negated.coefficients,
                    rhs: -negated.constant - 1)],
                variables)]
        case .greaterOrEqual:
            guard let negated = difference.scaled(by: -1) else {
                return [([], [:])]
            }
            return [(
                [LinearConstraint(
                    coefficients: negated.coefficients,
                    rhs: -negated.constant)],
                variables)]
        case .equal:
            guard let negated = difference.scaled(by: -1) else {
                return [([], [:])]
            }
            return [(
                [
                    constraint(0),
                    LinearConstraint(
                        coefficients: negated.coefficients,
                        rhs: -negated.constant),
                ],
                variables)]
        case .notEqual:
            // difference < 0  or  difference > 0
            let less = comparisonConstraints(
                op: .less, left: left, right: right)
            let greater = comparisonConstraints(
                op: .greater, left: left, right: right)
            return less + greater
        default:
            return [([], [:])]
        }
    }

    func membershipConstraints(
        negated: Bool, left: Expr, right: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        guard let form = linearForm(left) else { return [([], [:])] }
        switch right.kind {
        case .binary(.range, let low, let high):
            guard let lowForm = linearForm(low),
                  lowForm.form.isConstant,
                  let highForm = linearForm(high),
                  highForm.form.isConstant
            else { return [([], [:])] }
            let lowValue = lowForm.form.constant
            let highValue = highForm.form.constant
            if negated {
                // form < low  or  form > high
                return [
                    ([
                        LinearConstraint(
                            coefficients: form.form.coefficients,
                            rhs: lowValue - 1 - form.form.constant),
                    ], form.variables),
                    ([
                        LinearConstraint(
                            coefficients: form.form.coefficients
                                .mapValues { -$0 },
                            rhs: form.form.constant - highValue - 1),
                    ], form.variables),
                ]
            }
            return [(
                [
                    LinearConstraint(
                        coefficients: form.form.coefficients,
                        rhs: highValue - form.form.constant),
                    LinearConstraint(
                        coefficients: form.form.coefficients
                            .mapValues { -$0 },
                        rhs: form.form.constant - lowValue),
                ],
                form.variables)]
        case .setLiteral(let elements):
            var values: [Int] = []
            for element in elements {
                guard case .literal(.int(let value)) = element.kind
                else { return [([], [:])] }
                values.append(value)
            }
            if negated {
                // form != each value: split per value would
                // explode; use the two-sided split only for a
                // singleton, else drop the constraint.
                guard values.count == 1 else { return [([], [:])] }
                let value = values[0]
                return [
                    ([
                        LinearConstraint(
                            coefficients: form.form.coefficients,
                            rhs: value - 1 - form.form.constant),
                    ], form.variables),
                    ([
                        LinearConstraint(
                            coefficients: form.form.coefficients
                                .mapValues { -$0 },
                            rhs: form.form.constant - value - 1),
                    ], form.variables),
                ]
            }
            return values.map { value in
                (
                    [
                        LinearConstraint(
                            coefficients: form.form.coefficients,
                            rhs: value - form.form.constant),
                        LinearConstraint(
                            coefficients: form.form.coefficients
                                .mapValues { -$0 },
                            rhs: form.form.constant - value),
                    ],
                    form.variables)
            }
        case .identifier(let name)
            where ["Nat", "Int"].contains(name) && !negated:
            // An integer variable is in Int; Nat adds form >= 0.
            if name == "Nat" {
                return [(
                    [LinearConstraint(
                        coefficients: form.form.coefficients
                            .mapValues { -$0 },
                        rhs: form.form.constant)],
                    form.variables)]
            }
            return [([], [:])]
        default:
            return [([], [:])]
        }
    }
}

// MARK: - Step obligations

extension Prover {
    /// Searches one action for a counterexample step. Returns
    /// a verified refutation, or nil when every branch is
    /// proved or undecided (recorded on the prover).
    mutating func stepCounterexample(
        for action: AnalyzedAction
    ) -> ProofCounterexample? {
        let operatorsByName = model.operatorsByName
        // Invariant branches are shared across paths and
        // parameter combinations.
        var invariantBranches: [[Expr]] = [[]]
        for predicate in predicates {
            guard let branches = dnf(predicate.expanded, negated: false)
            else {
                recordUndecided(
                    "invariant '\(predicate.name)' has too many "
                        + "disjunctive branches",
                    obligation: action.name)
                return nil
            }
            invariantBranches = invariantBranches.flatMap { existing in
                branches.map { existing + $0 }
            }
            if invariantBranches.count > 256 {
                recordUndecided(
                    "the invariant conjunction has too many "
                        + "disjunctive branches",
                    obligation: action.name)
                return nil
            }
        }
        for arguments in argumentCombinations(action.parameters) {
            let parameterValues = Dictionary(
                uniqueKeysWithValues: zip(
                    action.parameters.map(\.name), arguments))
            for path in action.paths {
                if let counterexample = branchCounterexample(
                    action: action, path: path, arguments: arguments,
                    parameterValues: parameterValues,
                    invariantBranches: invariantBranches,
                    operatorsByName: operatorsByName)
                {
                    return counterexample
                }
            }
        }
        return nil
    }

    mutating func branchCounterexample(
        action: AnalyzedAction,
        path: ActionPath,
        arguments: [Value],
        parameterValues: [String: Value],
        invariantBranches: [[Expr]],
        operatorsByName: [String: AnalyzedOperator]
    ) -> ProofCounterexample? {
        // Substitute the parameter values everywhere they are
        // read, and inline operators in guards and assignments.
        func prepared(_ expression: Expr) -> Expr? {
            let expanded = expandOperators(
                expression, operators: operatorsByName)
            return substituting(
                expanded, replacementFreeNames: [],
                replace: { name in
                    parameterValues[name].map {
                        Expr(.literal($0), line: expression.line)
                    }
                })
        }
        var guards: [Expr] = []
        for guardExpression in path.guards {
            guard let preparedGuard = prepared(guardExpression) else {
                recordUndecided(
                    "a guard of '\(action.name)' could not be "
                        + "prepared for proof (binder capture)",
                    obligation: action.name)
                return nil
            }
            guards.append(preparedGuard)
        }
        var assignments: [(name: String, value: Expr)] = []
        for assignment in path.assignments {
            guard let value = prepared(assignment.value) else {
                recordUndecided(
                    "an assignment of '\(action.name)' could not be "
                        + "prepared for proof (binder capture)",
                    obligation: action.name)
                return nil
            }
            assignments.append((assignment.name, value))
        }
        var primeConstraints: [Expr] = []
        for constraint in path.primeConstraints {
            guard let preparedConstraint = prepared(constraint) else {
                recordUndecided(
                    "a relational constraint of '\(action.name)' "
                        + "could not be prepared for proof",
                    obligation: action.name)
                return nil
            }
            primeConstraints.append(preparedConstraint)
        }
        let relational = !primeConstraints.isEmpty

        // The after-state reading of each predicate: substitute
        // assignments (non-relational) or prime the variables
        // (relational, with assignment equalities added below).
        var afterPredicates: [Expr] = []
        for predicate in predicates {
            let after: Expr?
            if relational {
                let variableNames = Set(self.variableNames)
                after = substituting(
                    predicate.expanded,
                    replacementFreeNames: variableNames,
                    replace: { name in
                        variableNames.contains(name)
                            ? Expr(
                                .prime(Expr(
                                    .identifier(name),
                                    line: predicate.expanded.line)),
                                line: predicate.expanded.line)
                            : nil
                    })
            } else {
                let assignmentMap = Dictionary(
                    assignments.map { ($0.name, $0.value) },
                    uniquingKeysWith: { _, last in last })
                let freeNames = assignmentMap.values.reduce(
                    into: Set<String>()
                ) { $0.formUnion(freeIdentifiers($1)) }
                after = substituting(
                    predicate.expanded,
                    replacementFreeNames: freeNames,
                    replace: { assignmentMap[$0] })
            }
            guard let after else {
                recordUndecided(
                    "invariant '\(predicate.name)' could not be "
                        + "prepared for proof (binder capture)",
                    obligation: action.name)
                return nil
            }
            afterPredicates.append(after)
        }

        // Guard branches.
        var guardBranches: [[Expr]] = [[]]
        for guardExpression in guards {
            guard let branches = dnf(guardExpression, negated: false)
            else {
                recordUndecided(
                    "a guard of '\(action.name)' has too many "
                        + "disjunctive branches",
                    obligation: action.name)
                return nil
            }
            guardBranches = guardBranches.flatMap { existing in
                branches.map { existing + $0 }
            }
            if guardBranches.count > 256 {
                recordUndecided(
                    "the guards of '\(action.name)' have too many "
                        + "disjunctive branches",
                    obligation: action.name)
                return nil
            }
        }

        // Relational step constraints, as extra conjuncts:
        // the prime constraints, assignment equalities, and
        // UNCHANGED variables.
        var relationalConjuncts: [Expr] = primeConstraints
        if relational {
            for assignment in assignments {
                relationalConjuncts.append(Expr(
                    .binary(
                        .equal,
                        Expr(
                            .prime(Expr(
                                .identifier(assignment.name),
                                line: assignment.value.line)),
                            line: assignment.value.line),
                        assignment.value),
                    line: assignment.value.line))
            }
            for name in path.unchangedNames {
                relationalConjuncts.append(Expr(
                    .binary(
                        .equal,
                        Expr(
                            .prime(Expr(
                                .identifier(name), line: 0)),
                            line: 0),
                        Expr(.identifier(name), line: 0)),
                    line: 0))
            }
        }

        for invariantBranch in invariantBranches {
            for guardBranch in guardBranches {
                for afterPredicate in afterPredicates {
                    guard let negatedBranches = dnf(
                        afterPredicate, negated: true)
                    else {
                        recordUndecided(
                            "the negated invariant has too many "
                                + "disjunctive branches",
                            obligation: action.name)
                        return nil
                    }
                    for negatedBranch in negatedBranches {
                        let conjuncts = invariantBranch + guardBranch
                            + relationalConjuncts + negatedBranch
                        if let counterexample = solveBranch(
                            conjuncts: conjuncts, action: action,
                            arguments: arguments)
                        {
                            return counterexample
                        }
                    }
                }
            }
        }
        return nil
    }

    /// One disjunctive branch of `Inv /\ guards /\ ~Inv'`:
    /// extract constraints, eliminate, and verify any witness
    /// exactly.
    mutating func solveBranch(
        conjuncts: [Expr],
        action: AnalyzedAction,
        arguments: [Value]
    ) -> ProofCounterexample? {
        // Extraction alternatives multiply branches
        // (disequalities, set membership); cap the product.
        var alternatives: [(
            constraints: [LinearConstraint],
            variables: [String: ProofVariable]
        )] = [([], [:])]
        for conjunct in conjuncts {
            let extracted = extractConstraints(conjunct)
            var next: [(
                constraints: [LinearConstraint],
                variables: [String: ProofVariable]
            )] = []
            for existing in alternatives {
                for option in extracted {
                    next.append((
                        existing.constraints + option.constraints,
                        existing.variables.merging(option.variables) {
                            first, _ in first
                        }))
                }
            }
            alternatives = next
            if alternatives.count > 256 {
                recordUndecided(
                    "the step constraints of '\(action.name)' split "
                        + "into too many alternatives",
                    obligation: action.name)
                return nil
            }
        }
        for alternative in alternatives {
            let variables = alternative.variables.keys.sorted()
            switch solveLinear(alternative.constraints, variables: variables) {
            case .infeasible:
                continue
            case .undecided(let reason):
                recordUndecided(reason, obligation: action.name)
            case .witness(let witness):
                if let counterexample = verifyWitness(
                    witness: witness,
                    proofVariables: alternative.variables,
                    conjuncts: conjuncts,
                    action: action, arguments: arguments)
                {
                    return counterexample
                }
            }
        }
        return nil
    }

    /// Builds concrete before states from a linear witness
    /// (enumerating relevant finite-type variables) and checks
    /// each exactly: invariant before, a real step, invariant
    /// broken after. Only a verified step is a refutation.
    mutating func verifyWitness(
        witness: [String: Int],
        proofVariables: [String: ProofVariable],
        conjuncts: [Expr],
        action: AnalyzedAction,
        arguments: [Value]
    ) -> ProofCounterexample? {
        let finiteVariables = relevantFiniteVariables(in: conjuncts)
        var combinations: [[String: Value]] = [[:]]
        for (name, domain) in finiteVariables {
            combinations = combinations.flatMap { existing in
                domain.map { value in
                    var copy = existing
                    copy[name] = value
                    return copy
                }
            }
            if combinations.count > 1024 {
                recordUndecided(
                    "too many finite-type variable combinations "
                        + "to verify a witness for '\(action.name)'",
                    obligation: action.name)
                return nil
            }
        }
        var sawCrash: String?
        for combination in combinations {
            let before = concreteState(
                witness: witness, proofVariables: proofVariables,
                finiteValues: combination, after: false)
            switch evaluatePredicates(in: before) {
            case .holds:
                break
            case .fails:
                continue
            case .crashed(let message):
                sawCrash = message
                continue
            }
            let baseEnvironment = environment(for: before, model: model)
            var operators = self.operators
            let results = successors(
                of: before, action: action, model: model,
                combinations: [arguments],
                baseEnvironment: baseEnvironment,
                operators: &operators,
                variableIndexByName: variableIndexByName,
                variableNames: variableNames)
            for result in results {
                if let crash = result.crash {
                    sawCrash = crash
                    continue
                }
                guard let after = result.state else { continue }
                switch evaluatePredicates(in: after) {
                case .holds:
                    continue
                case .fails(let name):
                    return ProofCounterexample(
                        obligation: .step(
                            action: action.callDescription(
                                arguments: arguments)),
                        invariant: name,
                        before: variableValues(before),
                        after: variableValues(after))
                case .crashed(let message):
                    sawCrash = message
                }
            }
        }
        recordUndecided(
            sawCrash.map {
                "a candidate step of '\(action.name)' traps during "
                    + "evaluation (\($0)); crash-freedom is not "
                    + "part of the induction obligation"
            } ?? "the linear fragment found a candidate step of "
                + "'\(action.name)' that exact evaluation does not "
                + "confirm (a conjunct outside the fragment "
                + "decides it)",
            obligation: action.name)
        return nil
    }

    /// Finite-type state variables read by the branch, with
    /// their exact domains. Bool and enum variables (and
    /// optionals of them) cannot hold anything else; arrays,
    /// sets, strings, and dictionaries of non-integers can
    /// grow past their parameter bounds, so they are not
    /// enumerated -- a witness fixes them at their initial
    /// value and exact verification decides.
    func relevantFiniteVariables(
        in conjuncts: [Expr]
    ) -> [(name: String, domain: [Value])] {
        var read: Set<String> = []
        for conjunct in conjuncts {
            read.formUnion(freeIdentifiers(conjunct))
        }
        var result: [(String, [Value])] = []
        for variable in model.variables where read.contains(variable.name) {
            guard let type = model.variableTypes[variable.name]
            else { continue }
            switch type {
            case .bool, .enumeration:
                result.append((variable.name, type.domain))
            case .optional(.bool), .optional(.enumeration):
                result.append((variable.name, type.domain))
            default:
                continue
            }
        }
        return result
    }

    /// A concrete state from a witness: integer variables and
    /// dictionary entries from the witness, finite variables
    /// from the combination, everything else at its initial
    /// value.
    func concreteState(
        witness: [String: Int],
        proofVariables: [String: ProofVariable],
        finiteValues: [String: Value],
        after: Bool
    ) -> [Value] {
        var state = model.initialValues
        if state.count != model.variables.count {
            state = model.variables.map { _ in .int(0) }
        }
        for (key, value) in witness {
            guard let proofVariable = proofVariables[key],
                  proofVariable.after == after,
                  let index = variableIndexByName[
                      proofVariable.stateName]
            else { continue }
            if let dictionaryKey = proofVariable.dictionaryKey {
                var entries: [DictionaryEntry] = []
                if case .dictionary(let existing) = state[index] {
                    entries = existing
                }
                if let entryIndex = entries.firstIndex(
                    where: { $0.key == dictionaryKey }) {
                    entries[entryIndex] = DictionaryEntry(
                        key: dictionaryKey, value: .int(value))
                } else {
                    entries.append(DictionaryEntry(
                        key: dictionaryKey, value: .int(value)))
                }
                state[index] = .dictionary(entries)
            } else {
                state[index] = .int(value)
            }
        }
        for (name, value) in finiteValues {
            if let index = variableIndexByName[name] {
                state[index] = value
            }
        }
        return state
    }
}
