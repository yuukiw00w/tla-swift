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
/// The step search is exact for the linear integer fragment,
/// widened with abstract length/cardinality variables for
/// arrays and sets (append/tail shift them exactly, insert/
/// remove bound them), element-sum variables for integer
/// collections (`queue.reduce(0, +)`: append adds, tail
/// subtracts the head, insert/remove split on membership,
/// an update swaps the old element for the value),
/// dictionary-entry sums, division and remainder (one
/// shared quotient/remainder pair per division, exact by
/// a constant and sign-split by a variable divisor, with
/// a quotient product linearised through the identity),
/// a tangent-bundle lower bound
/// for squares (nonlinear upper bounds stay undecided),
/// and abstract `Seq(S)` membership propositions whose
/// negated closure shapes (append/tail/concat/SubSeq/
/// update) split over the premises that close them,
/// with element readings (`Head(s)`, `s[i]`) bounded
/// from a holding membership split on the index being
/// in range, so the bound needs its range premise:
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
/// Branches the linear fragment cannot decide can fall back
/// to an external SMT solver (SMTBackend.swift) when one is
/// configured: the branch conjunction is translated to
/// SMT-LIB, `unsat` proves, and a `sat` model refutes only
/// after the same exact verification.
///
/// This is deliberately far from TLAPM: THEOREM/PROOF syntax
/// is parsed and decomposed into obligations for this prover
/// (ProofSyntax.swift), temporal properties discharge by
/// WF1/variant obligations (TemporalProver.swift), and
/// the standard modules carry library lemmas
/// (LibraryLemmas.swift) and Isabelle/Zenon backend
/// invocation (ProofBackends.swift), but no general PTL
/// backend. It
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

/// A proof attempt plus, when the induction was refuted by a
/// step, strengthening lemmas found by search: Bool computed
/// properties (or unselected invariants) whose conjunction
/// with the hypothesis proves. Empty when nothing was found
/// or the attempt was not refuted by a step. When no named
/// lemma proves, `synthesizedLemmas` may instead carry
/// predicates generated from the counterexample -- linear
/// forms over integer variables, dictionary entries, and
/// collection sizes, Bool guards, coefficient forms, and
/// quantified aggregates over a dictionary's entries (the
/// total, all-entries bounds) -- rendered in the model's
/// syntax (e.g. `x == y` or, for a TLA+ module, `x = y`),
/// whose conjunction was verified to prove the same way.
public struct ProofAttempt: Equatable, Sendable {
    public let result: ProofResult
    public let suggestedLemmas: [String]
    public let synthesizedLemmas: [String]

    public init(
        result: ProofResult, suggestedLemmas: [String],
        synthesizedLemmas: [String] = []
    ) {
        self.result = result
        self.suggestedLemmas = suggestedLemmas
        self.synthesizedLemmas = synthesizedLemmas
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
    files: [String: String] = [:],
    smt: SMTBackendOptions? = nil
) throws(TLAError) -> ProofResult {
    try runWithLargeStack { () throws(TLAError) -> ProofResult in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        let model = try parseAndAnalyze(
            source: source, moduleName: moduleName, files: files,
            checkAbstract: false, maxStates: 100_000)
        return try proveModel(
            model, invariants: invariants, lemmas: lemmas,
            smt: smt)
    }
}

/// `prove`, plus a search for strengthening lemmas when the
/// induction is refuted by a step: each Bool computed
/// property (and unselected invariant) is tried conjoined
/// with the hypothesis, then pairs when no single candidate
/// proves. A suggestion is only reported when the conjoined
/// proof actually succeeds, lemma included in the initial
/// obligation. When no named lemma proves, predicates
/// synthesised from the counterexample are tried the same
/// way -- singles, pairs, then a counterexample-guided
/// iteration for conjunctions of three or more -- and
/// reported in `synthesizedLemmas`.
public func proveWithSuggestions(
    source: String,
    moduleName: String,
    invariants: [String]? = nil,
    lemmas: [String] = [],
    files: [String: String] = [:],
    smt: SMTBackendOptions? = nil
) throws(TLAError) -> ProofAttempt {
    try runWithLargeStack { () throws(TLAError) -> ProofAttempt in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        let model = try parseAndAnalyze(
            source: source, moduleName: moduleName, files: files,
            checkAbstract: false, maxStates: 100_000)
        return try proveModelWithSuggestions(
            model, invariants: invariants, lemmas: lemmas,
            smt: smt)
    }
}

/// Proves the invariants of a model split over several
/// Swift files, merged as
/// `compile(sources:moduleName:files:)` merges them.
public func prove(
    sources: [SourceFile],
    moduleName: String,
    invariants: [String]? = nil,
    lemmas: [String] = [],
    files: [String: String] = [:],
    smt: SMTBackendOptions? = nil
) throws(TLAError) -> ProofResult {
    try runWithLargeStack { () throws(TLAError) -> ProofResult in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        let (model, _) = try parseAndAnalyze(
            sources: sources, moduleName: moduleName, files: files,
            checkAbstract: false, maxStates: 100_000)
        return try proveModel(
            model, invariants: invariants, lemmas: lemmas,
            smt: smt)
    }
}

/// `prove(sources:...)`, plus the strengthening search of
/// `proveWithSuggestions`.
public func proveWithSuggestions(
    sources: [SourceFile],
    moduleName: String,
    invariants: [String]? = nil,
    lemmas: [String] = [],
    files: [String: String] = [:],
    smt: SMTBackendOptions? = nil
) throws(TLAError) -> ProofAttempt {
    try runWithLargeStack { () throws(TLAError) -> ProofAttempt in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        let (model, _) = try parseAndAnalyze(
            sources: sources, moduleName: moduleName, files: files,
            checkAbstract: false, maxStates: 100_000)
        return try proveModelWithSuggestions(
            model, invariants: invariants, lemmas: lemmas,
            smt: smt)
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
    modules: [String: String] = [:],
    smt: SMTBackendOptions? = nil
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
            model, invariants: invariants, lemmas: lemmas,
            smt: smt)
    }
}

/// `proveTLA`, plus the strengthening search of
/// `proveWithSuggestions`.
public func proveTLAWithSuggestions(
    source: String,
    config: String? = nil,
    invariants: [String]? = nil,
    lemmas: [String] = [],
    modules: [String: String] = [:],
    smt: SMTBackendOptions? = nil
) throws(TLAError) -> ProofAttempt {
    try runWithLargeStack { () throws(TLAError) -> ProofAttempt in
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
        return try proveModelWithSuggestions(
            model, invariants: invariants, lemmas: lemmas,
            smt: smt, equalitySpelling: "=")
    }
}

/// Runs the proof, and on a step refutation searches Bool
/// computed properties and unselected invariants for a
/// strengthening conjunction that proves. Singles first,
/// then pairs; the search is capped so a model with many
/// computed properties stays responsive. When no named
/// lemma proves, predicates synthesised from the
/// counterexample are searched the same way, with a
/// counterexample-guided iteration past pairs (see
/// `synthesizedLemmas`); `equalitySpelling` renders
/// them in the frontend's syntax (`==` for Swift, `=` for
/// TLA+).
func proveModelWithSuggestions(
    _ model: AnalyzedModel,
    invariants selected: [String]?,
    lemmas: [String],
    smt: SMTBackendOptions? = nil,
    equalitySpelling: String = "=="
) throws(TLAError) -> ProofAttempt {
    let result = try proveModel(
        model, invariants: selected, lemmas: lemmas, smt: smt)
    guard case .refuted(let counterexample) = result,
          case .step = counterexample.obligation
    else {
        return ProofAttempt(result: result, suggestedLemmas: [])
    }
    let alreadyUsed = Set(
        (selected ?? model.invariants.map(\.name)) + lemmas)
    let candidates = model.operators.filter { op in
        op.parameters.isEmpty
            && op.returnType == .bool
            && (op.kind == .computed || op.kind == .invariant)
            && !alreadyUsed.contains(op.name)
    }.map(\.name)
    let capped = Array(candidates.prefix(12))
    func proves(_ extra: [String]) -> Bool {
        // Only provedness is read, so the search may stop
        // at the first undecided branch instead of looking
        // for a refutation it would discard.
        (try? proveModel(
            model, invariants: selected, lemmas: lemmas + extra,
            smt: smt, provedOnly: true))?
            .isProved == true
    }
    for candidate in capped where proves([candidate]) {
        return ProofAttempt(
            result: result, suggestedLemmas: [candidate])
    }
    for first in capped.indices {
        for second in capped.indices where second > first {
            let pair = [capped[first], capped[second]]
            if proves(pair) {
                return ProofAttempt(
                    result: result, suggestedLemmas: pair)
            }
        }
    }
    let synthesized = synthesizedLemmas(
        model: model, selected: selected, lemmas: lemmas,
        counterexample: counterexample, smt: smt,
        equalitySpelling: equalitySpelling)
    return ProofAttempt(
        result: result, suggestedLemmas: [],
        synthesizedLemmas: synthesized)
}

// MARK: - Synthesised strengthening lemmas

/// An integer-valued reading of the state a candidate lemma
/// can mention: an integer variable, a dictionary entry
/// (`balances[.alice]`), a collection size (`queue.count`,
/// `pending.count`), or an element sum
/// (`queue.reduce(0, +)`). Values are taken from
/// every initial state and from the counterexample
/// before-state; an atom missing or non-integer in any of
/// them is not generated.
private struct LemmaAtom {
    let expression: Expr
    let swiftName: String
    let tlaName: String
    let initialValues: [Int]
    let beforeValue: Int
    /// Whether this atom is a collection element sum,
    /// whose candidates widen the search budgets (the sum
    /// atom sits behind the count atom, so its weakest
    /// bound lands past the usual singles cap).
    var isElementSum: Bool = false
}

/// A Bool variable a candidate can guard on or pin.
private struct LemmaBoolVariable {
    let name: String
    let initialValues: [Bool]
    let beforeValue: Bool
}

/// A dictionary with three or more integer entries, for
/// quantified candidates over all of its entries: the
/// total and all-entries bounds. Internally those are the
/// expanded sum / conjunction over the entry atoms, which
/// is exactly what the linear fragment decides. The
/// quantified Swift rendering (`balances.values.reduce`,
/// `allSatisfy`) is used only when the dictionary type
/// fixes the key domain to exactly these entries, so the
/// rendered predicate is the expanded one in every state;
/// otherwise (an untyped TLA+ variable, whose domain could
/// grow) the rendering is the expanded form itself.
private struct LemmaAggregate {
    let name: String
    let entries: [LemmaAtom]
    let quantifiedRendering: Bool
}

/// An integer array or set variable, for all-elements
/// bound candidates (`queue.allSatisfy { $0 >= 0 }`):
/// the elements of every initial state and of the
/// counterexample before-state. Typed integer
/// collections only, like the element-sum atom.
private struct LemmaCollection {
    let name: String
    let isSet: Bool
    let initialElements: [[Int]]
    let beforeElements: [Int]
}

/// A candidate lemma: a predicate expression plus its
/// rendering in each frontend's syntax. Whether it is
/// preserved and strong enough is decided by running the
/// proof with it conjoined, never assumed; generation only
/// guarantees it holds in every initial state.
private struct LemmaCandidate {
    let expression: Expr
    let swiftRendered: String
    let tlaRendered: String
    /// Whether the candidate fails in the counterexample
    /// before-state. A single lemma that holds there cannot
    /// prove (the refuting step still breaks the invariant
    /// under it), so singles are drawn from those that fail;
    /// a pair needs only one of the two to fail, since the
    /// other may guard a different action.
    let excludesCounterexample: Bool
    /// Whether the search budgets widen for this candidate:
    /// a quantified aggregate (a dictionary total or
    /// all-entries bound) or a form over an element-sum
    /// atom, both of which sit behind enough cheaper
    /// shapes to fall past the usual caps.
    var widensSearchBudget: Bool = false

    func rendered(equalitySpelling: String) -> String {
        equalitySpelling == "=" ? tlaRendered : swiftRendered
    }
}

/// Checked arithmetic for candidate generation: initial and
/// counterexample values can be extreme, and an overflowing
/// form simply generates no candidate.
private func checkedSum(_ terms: [(Int, Int)]) -> Int? {
    var sum = 0
    for (coefficient, value) in terms {
        let (product, productOverflow) = coefficient
            .multipliedReportingOverflow(by: value)
        guard !productOverflow else { return nil }
        let (next, overflow) = sum
            .addingReportingOverflow(product)
        guard !overflow else { return nil }
        sum = next
    }
    return sum
}

private func comparisonHolds(
    _ comparison: BinaryOperator, _ lhs: Int, _ bound: Int
) -> Bool {
    switch comparison {
    case .equal: return lhs == bound
    case .lessOrEqual: return lhs <= bound
    case .greaterOrEqual: return lhs >= bound
    case .less: return lhs < bound
    case .greater: return lhs > bound
    default: return false
    }
}

/// The atoms and Bool variables candidates are generated
/// over, in declaration order (dictionary entries in entry
/// order), capped so pair generation stays bounded on wide
/// models.
private func lemmaAtoms(
    model: AnalyzedModel,
    counterexample: ProofCounterexample
) -> (
    atoms: [LemmaAtom], bools: [LemmaBoolVariable],
    aggregates: [LemmaAggregate],
    collections: [LemmaCollection]
) {
    guard !model.initialStates.isEmpty,
          model.initialStates.allSatisfy({
              $0.count == model.variables.count
          })
    else { return ([], [], [], []) }
    let beforeByName = Dictionary(
        counterexample.before.map { ($0.name, $0.value) },
        uniquingKeysWith: { first, _ in first })
    func keyRendered(_ key: Value, tla: Bool) -> String? {
        switch key {
        case .enumeration(_, let caseName, let payloads)
        where payloads.isEmpty:
            return tla ? "\"\(caseName)\"" : ".\(caseName)"
        case .string(let string):
            let escaped = replacingOccurrences(
                in: replacingOccurrences(
                    in: string, of: "\\", with: "\\\\"),
                of: "\"", with: "\\\"")
            return "\"\(escaped)\""
        case .int(let value):
            return String(value)
        case .bool(let value):
            return tla
                ? (value ? "TRUE" : "FALSE")
                : (value ? "true" : "false")
        case .modelValue(let name):
            return name
        default:
            return nil
        }
    }
    var atoms: [LemmaAtom] = []
    var bools: [LemmaBoolVariable] = []
    var aggregates: [LemmaAggregate] = []
    var collections: [LemmaCollection] = []
    for (index, variable) in model.variables.enumerated() {
        let name = variable.name
        guard let before = beforeByName[name] else { continue }
        let initials = model.initialStates.map { $0[index] }
        let type = model.variableTypes[name]
        // Bool variables, for guarded and pinned candidates.
        let boolInitials = initials.compactMap { value -> Bool? in
            if case .bool(let bool) = value { return bool }
            return nil
        }
        if boolInitials.count == initials.count,
           case .bool(let beforeBool) = before,
           type == .bool || type == .int || type == nil {
            bools.append(LemmaBoolVariable(
                name: name, initialValues: boolInitials,
                beforeValue: beforeBool))
            continue
        }
        // Dictionary entries with integer values.
        if initials.allSatisfy({
            if case .dictionary = $0 { return true }
            return false
        }), case .dictionary(let beforeEntries) = before {
            if case .dictionary(_, let valueType, _) = type,
               valueType != .int {
                continue
            }
            switch type {
            case .dictionary, .int, nil:
                break
            default:
                continue
            }
            guard case .dictionary(let firstEntries) = initials[0]
            else { continue }
            let entryAtomStart = atoms.count
            for entry in firstEntries {
                guard case .int = entry.value,
                      let swiftKey = keyRendered(
                        entry.key, tla: false),
                      let tlaKey = keyRendered(entry.key, tla: true)
                else { continue }
                var values: [Int] = []
                var valid = true
                for initial in initials {
                    guard case .dictionary(let entries) = initial,
                          let found = entries.first(where: {
                              $0.key == entry.key
                          }),
                          case .int(let value) = found.value
                    else {
                        valid = false
                        break
                    }
                    values.append(value)
                }
                guard valid,
                      let found = beforeEntries.first(where: {
                          $0.key == entry.key
                      }),
                      case .int(let beforeValue) = found.value
                else { continue }
                atoms.append(LemmaAtom(
                    expression: Expr(
                        .index(
                            base: Expr(
                                .identifier(name), line: 0),
                            key: Expr(
                                .literal(entry.key), line: 0)),
                        line: 0),
                    swiftName: "\(name)[\(swiftKey)]",
                    tlaName: "\(name)[\(tlaKey)]",
                    initialValues: values,
                    beforeValue: beforeValue))
            }
            // A quantified aggregate needs every entry, so
            // it is generated only when all of them became
            // atoms (integer in every initial state and in
            // the counterexample, with renderable keys),
            // the keys are distinct, and there are at
            // least three -- a pair sum already covers two
            // -- and at most sixteen, so the expanded
            // conjunction stays within the fragment's
            // branch budget.
            let entryAtoms = Array(atoms[entryAtomStart...])
            if entryAtoms.count == firstEntries.count,
               (3...16).contains(entryAtoms.count),
               Set(entryAtoms.map(\.tlaName)).count
                   == entryAtoms.count {
                var quantifiedRendering = false
                if case .dictionary(_, .int, let keys) = type,
                   keys.count == firstEntries.count,
                   keys.allSatisfy({ key in
                       firstEntries.contains { $0.key == key }
                   }) {
                    quantifiedRendering = true
                }
                aggregates.append(LemmaAggregate(
                    name: name, entries: entryAtoms,
                    quantifiedRendering: quantifiedRendering))
            }
            continue
        }
        // Array lengths and set cardinalities.
        func collectionCount(_ value: Value) -> (Int, Bool)? {
            switch value {
            case .array(let elements):
                return (elements.count, false)
            case .set(let elements):
                return (elements.count, true)
            default:
                return nil
            }
        }
        if let first = collectionCount(initials[0]),
           let beforeCount = collectionCount(before),
           beforeCount.1 == first.1,
           initials.allSatisfy({
               collectionCount($0)?.1 == first.1
           }) {
            switch type {
            case .array, .set, .int, nil:
                break
            default:
                continue
            }
            atoms.append(LemmaAtom(
                expression: Expr(
                    .member(
                        base: Expr(.identifier(name), line: 0),
                        name: "count"),
                    line: 0),
                swiftName: "\(name).count",
                tlaName: first.1
                    ? "Cardinality(\(name))" : "Len(\(name))",
                initialValues: initials.map {
                    collectionCount($0)!.0
                },
                beforeValue: beforeCount.0))
            // The element sum of an integer collection, as
            // its own atom: a missing total over a queue or
            // a set is a fact no count atom can express.
            // Typed integer collections only -- a TLA+
            // module has no element-sum spelling to render.
            if type == .array(element: .int)
                || type == .set(element: .int) {
                func elementSum(_ value: Value) -> Int? {
                    let elements: [Value]
                    switch value {
                    case .array(let values), .set(let values):
                        elements = values
                    default:
                        return nil
                    }
                    var terms: [(Int, Int)] = []
                    for element in elements {
                        guard case .int(let amount) = element
                        else { return nil }
                        terms.append((1, amount))
                    }
                    return checkedSum(terms)
                }
                func elements(of value: Value) -> [Int]? {
                    let values: [Value]
                    switch value {
                    case .array(let elements),
                         .set(let elements):
                        values = elements
                    default:
                        return nil
                    }
                    var result: [Int] = []
                    for element in values {
                        guard case .int(let amount) = element
                        else { return nil }
                        result.append(amount)
                    }
                    return result
                }
                let initialElements = initials.map(elements)
                if initialElements.allSatisfy({ $0 != nil }),
                   let beforeElements = elements(of: before) {
                    collections.append(LemmaCollection(
                        name: name, isSet: first.1,
                        initialElements: initialElements
                            .map { $0! },
                        beforeElements: beforeElements))
                }
                let initialSums = initials.map(elementSum)
                if initialSums.allSatisfy({ $0 != nil }),
                   let beforeSum = elementSum(before) {
                    atoms.append(LemmaAtom(
                        expression: Expr(
                            .call(
                                base: Expr(
                                    .identifier(name), line: 0),
                                method: "reduce",
                                arguments: [Expr(
                                    .literal(.int(0)), line: 0)]),
                            line: 0),
                        swiftName: "\(name).reduce(0, +)",
                        tlaName: "\(name).reduce(0, +)",
                        initialValues: initialSums.map { $0! },
                        beforeValue: beforeSum,
                        isElementSum: true))
                }
            }
            continue
        }
        // Plain integer variables.
        let intInitials = initials.compactMap { value -> Int? in
            if case .int(let int) = value { return int }
            return nil
        }
        if intInitials.count == initials.count,
           case .int(let beforeValue) = before,
           type == .int || type == nil {
            atoms.append(LemmaAtom(
                expression: Expr(.identifier(name), line: 0),
                swiftName: name, tlaName: name,
                initialValues: intInitials,
                beforeValue: beforeValue))
        }
    }
    return (
        Array(atoms.prefix(10)), Array(bools.prefix(6)),
        Array(aggregates.prefix(4)),
        Array(collections.prefix(4)))
}

/// Quantified candidates over a dictionary's entries: the
/// total pinned to its initial value, the weakest total
/// bound excluding the counterexample, one-sided total
/// bounds, and all-entries bounds (`allSatisfy`) at the
/// initial extremes, a few steps toward the
/// counterexample extreme, and the weakest bound that
/// still excludes it -- plus the sign facts
/// `allSatisfy { $0 >= 0 }` / `{ $0 <= 0 }` when the
/// initial entries have that sign, which pair well with a
/// total. Array and set element sums are ordinary atoms
/// (see `lemmaAtoms`), decided by the element-sum proof
/// variables; all-elements bounds over a varying domain
/// are generated separately, as real `allSatisfy`
/// predicates.
private func aggregateLemmaCandidates(
    aggregates: [LemmaAggregate]
) -> [LemmaCandidate] {
    var candidates: [LemmaCandidate] = []
    var seen: Set<String> = []
    func add(
        _ expression: Expr, swift: String, tla: String,
        initialHolds: [Bool], beforeHolds: Bool
    ) {
        guard initialHolds.allSatisfy({ $0 }),
              seen.insert(swift).inserted
        else { return }
        candidates.append(LemmaCandidate(
            expression: expression, swiftRendered: swift,
            tlaRendered: tla,
            excludesCounterexample: !beforeHolds,
            widensSearchBudget: true))
    }
    func opString(
        _ comparison: BinaryOperator, tla: Bool
    ) -> String {
        switch comparison {
        case .equal: return tla ? "=" : "=="
        case .lessOrEqual: return "<="
        case .greaterOrEqual: return ">="
        default: return "?"
        }
    }
    for aggregate in aggregates {
        let entries = aggregate.entries
        let initialCount = entries[0].initialValues.count
        // The total, as the expanded sum of entry atoms.
        var totalExpression = entries[0].expression
        for entry in entries.dropFirst() {
            totalExpression = Expr(
                .binary(.add, totalExpression, entry.expression),
                line: 0)
        }
        var initialTotals: [Int] = []
        var totalsValid = true
        for state in 0..<initialCount {
            guard let total = checkedSum(entries.map {
                (1, $0.initialValues[state])
            }) else {
                totalsValid = false
                break
            }
            initialTotals.append(total)
        }
        let beforeTotal = checkedSum(
            entries.map { (1, $0.beforeValue) })
        if beforeTotal == nil { totalsValid = false }
        func addTotal(
            _ comparison: BinaryOperator, _ bound: Int
        ) {
            guard totalsValid, let beforeTotal else { return }
            let op = opString(comparison, tla: false)
            let tlaOp = opString(comparison, tla: true)
            let swift = aggregate.quantifiedRendering
                ? "\(aggregate.name).values.reduce(0, +)"
                    + " \(op) \(bound)"
                : entries.map(\.swiftName)
                    .joined(separator: " + ")
                    + " \(op) \(bound)"
            add(
                Expr(
                    .binary(
                        comparison, totalExpression,
                        Expr(
                            .literal(.int(bound)), line: 0)),
                    line: 0),
                swift: swift,
                tla: entries.map(\.tlaName)
                    .joined(separator: " + ")
                    + " \(tlaOp) \(bound)",
                initialHolds: initialTotals.map {
                    comparisonHolds(comparison, $0, bound)
                },
                beforeHolds: comparisonHolds(
                    comparison, beforeTotal, bound))
        }
        // All-entries bounds, as the expanded conjunction.
        let initialValues = entries.flatMap(\.initialValues)
        let beforeValues = entries.map(\.beforeValue)
        func addAll(
            _ comparison: BinaryOperator, _ bound: Int
        ) {
            var expression = Expr(
                .binary(
                    comparison, entries[0].expression,
                    Expr(.literal(.int(bound)), line: 0)),
                line: 0)
            for entry in entries.dropFirst() {
                expression = Expr(
                    .binary(
                        .and, expression,
                        Expr(
                            .binary(
                                comparison, entry.expression,
                                Expr(
                                    .literal(.int(bound)),
                                    line: 0)),
                            line: 0)),
                    line: 0)
            }
            let op = opString(comparison, tla: false)
            let swift = aggregate.quantifiedRendering
                ? "\(aggregate.name).values.allSatisfy"
                    + " { $0 \(op) \(bound) }"
                : entries.map {
                    "\($0.swiftName) \(op) \(bound)"
                }.joined(separator: " && ")
            add(
                expression,
                swift: swift,
                tla: entries.map {
                    "\($0.tlaName) \(op) \(bound)"
                }.joined(separator: " /\\ "),
                initialHolds: (0..<initialCount).map { state in
                    entries.allSatisfy {
                        comparisonHolds(
                            comparison,
                            $0.initialValues[state], bound)
                    }
                },
                beforeHolds: beforeValues.allSatisfy {
                    comparisonHolds(comparison, $0, bound)
                })
        }
        // Strongest first: the pinned total, the sign
        // facts (the usual pair partner of a total), the
        // all-entries bounds excluding the counterexample,
        // then the weakest total bound excluding it and
        // the one-sided and stepped totals.
        if totalsValid,
           let first = initialTotals.first,
           initialTotals.allSatisfy({ $0 == first }) {
            addTotal(.equal, first)
        }
        if let initialMin = initialValues.min(),
           initialMin >= 0 {
            addAll(.greaterOrEqual, 0)
        }
        if let initialMax = initialValues.max(),
           initialMax <= 0 {
            addAll(.lessOrEqual, 0)
        }
        if let initialMax = initialValues.max(),
           let beforeMax = beforeValues.max(),
           beforeMax > initialMax {
            var bounds: [Int] = []
            let stepped = [1, 2].compactMap { offset -> Int? in
                let (bound, overflow) = initialMax
                    .addingReportingOverflow(offset)
                return overflow ? nil : bound
            }
            for bound in [initialMax] + stepped
                + [beforeMax - 1]
            where bound >= initialMax && bound < beforeMax
                && !bounds.contains(bound) {
                bounds.append(bound)
            }
            for bound in bounds.sorted() {
                addAll(.lessOrEqual, bound)
            }
        }
        if let initialMin = initialValues.min(),
           let beforeMin = beforeValues.min(),
           beforeMin < initialMin {
            var bounds: [Int] = []
            let stepped = [1, 2].compactMap { offset -> Int? in
                let (bound, overflow) = initialMin
                    .subtractingReportingOverflow(offset)
                return overflow ? nil : bound
            }
            for bound in [initialMin] + stepped
                + [beforeMin + 1]
            where bound <= initialMin && bound > beforeMin
                && !bounds.contains(bound) {
                bounds.append(bound)
            }
            for bound in bounds.sorted(by: >) {
                addAll(.greaterOrEqual, bound)
            }
        }
        if totalsValid, let beforeTotal,
           let maxInitial = initialTotals.max(),
           let minInitial = initialTotals.min() {
            if beforeTotal > maxInitial,
               beforeTotal != Int.min {
                addTotal(.lessOrEqual, beforeTotal - 1)
            }
            if beforeTotal < minInitial,
               beforeTotal != Int.max {
                addTotal(.greaterOrEqual, beforeTotal + 1)
            }
            addTotal(.lessOrEqual, maxInitial)
            addTotal(.greaterOrEqual, minInitial)
            // Stepped total bounds, and the bound one past
            // the counterexample total: a mint guarded by
            // the total itself is bounded by a threshold
            // above both the initial and counterexample
            // totals, which only the last of these reaches.
            for offset in [1, 2] {
                let (upper, upperOverflow) = maxInitial
                    .addingReportingOverflow(offset)
                if !upperOverflow {
                    addTotal(.lessOrEqual, upper)
                }
                let (lower, lowerOverflow) = minInitial
                    .subtractingReportingOverflow(offset)
                if !lowerOverflow {
                    addTotal(.greaterOrEqual, lower)
                }
            }
            if beforeTotal != Int.max {
                addTotal(.lessOrEqual, beforeTotal + 1)
            }
            if beforeTotal != Int.min {
                addTotal(.greaterOrEqual, beforeTotal - 1)
            }
        }
    }
    return candidates
}

/// All-elements bound candidates over an integer array
/// or set (`queue.allSatisfy { $0 >= 0 }`), mirroring
/// the dictionary all-entries shapes: the sign facts
/// first, then bounds at the initial extreme, a few
/// steps toward the counterexample extreme, and the
/// weakest bound that still excludes it. The candidate
/// expression is the `allSatisfy` predicate itself, so
/// the proof decides it through the generic-element
/// fragment; whether it is preserved is decided by
/// running the proof, never assumed.
private func allSatisfyLemmaCandidates(
    collections: [LemmaCollection]
) -> [LemmaCandidate] {
    var candidates: [LemmaCandidate] = []
    var seen: Set<String> = []
    for collection in collections {
        let initialValues = collection.initialElements
            .flatMap { $0 }
        func add(
            _ comparison: BinaryOperator, _ bound: Int
        ) {
            let op = comparison == .greaterOrEqual
                ? ">=" : "<="
            let swift = "\(collection.name).allSatisfy"
                + " { $0 \(op) \(bound) }"
            let tla = collection.isSet
                ? "\\A element \\in \(collection.name):"
                    + " element \(op) \(bound)"
                : "\\A index \\in DOMAIN \(collection.name):"
                    + " \(collection.name)[index]"
                    + " \(op) \(bound)"
            guard collection.initialElements.allSatisfy({
                      $0.allSatisfy {
                          comparisonHolds(
                              comparison, $0, bound)
                      }
                  }),
                  seen.insert(swift).inserted
            else { return }
            candidates.append(LemmaCandidate(
                expression: Expr(
                    .allSatisfy(
                        base: Expr(
                            .identifier(collection.name),
                            line: 0),
                        predicate: Expr(
                            .binary(
                                comparison,
                                Expr(
                                    .identifier("$0"),
                                    line: 0),
                                Expr(
                                    .literal(.int(bound)),
                                    line: 0)),
                            line: 0)),
                    line: 0),
                swiftRendered: swift,
                tlaRendered: tla,
                excludesCounterexample:
                    !collection.beforeElements.allSatisfy {
                        comparisonHolds(comparison, $0, bound)
                    },
                widensSearchBudget: true))
        }
        // The sign facts hold vacuously over an empty
        // initial collection, which is the usual queue:
        // `queue.allSatisfy { $0 >= 0 }` is exactly the
        // fact a consume step needs.
        if initialValues.allSatisfy({ $0 >= 0 }) {
            add(.greaterOrEqual, 0)
        }
        if initialValues.allSatisfy({ $0 <= 0 }) {
            add(.lessOrEqual, 0)
        }
        if let beforeMax = collection.beforeElements.max(),
           beforeMax > (initialValues.max() ?? Int.min) {
            var bounds: [Int] = []
            if let initialMax = initialValues.max() {
                let stepped = [1, 2].compactMap {
                    offset -> Int? in
                    let (bound, overflow) = initialMax
                        .addingReportingOverflow(offset)
                    return overflow ? nil : bound
                }
                for bound in [initialMax] + stepped
                where bound < beforeMax
                    && !bounds.contains(bound) {
                    bounds.append(bound)
                }
            }
            if beforeMax != Int.min,
               !bounds.contains(beforeMax - 1) {
                bounds.append(beforeMax - 1)
            }
            for bound in bounds.sorted() {
                add(.lessOrEqual, bound)
            }
        }
        if let beforeMin = collection.beforeElements.min(),
           beforeMin < (initialValues.min() ?? Int.max) {
            var bounds: [Int] = []
            if let initialMin = initialValues.min() {
                let stepped = [1, 2].compactMap {
                    offset -> Int? in
                    let (bound, overflow) = initialMin
                        .subtractingReportingOverflow(offset)
                    return overflow ? nil : bound
                }
                for bound in [initialMin] + stepped
                where bound > beforeMin
                    && !bounds.contains(bound) {
                    bounds.append(bound)
                }
            }
            if beforeMin != Int.max,
               !bounds.contains(beforeMin + 1) {
                bounds.append(beforeMin + 1)
            }
            for bound in bounds.sorted(by: >) {
                add(.greaterOrEqual, bound)
            }
        }
    }
    return candidates
}

/// Candidate lemmas generated from the refuting step, over
/// the atoms and Bool variables above:
///
/// - quantified aggregates over a dictionary's entries
///   (the total, all-entries bounds), strongest first;
/// - pair differences and sums pinned to their initial
///   values, the same as one-sided bounds, and the weakest
///   sum/difference bound that still excludes the
///   counterexample (`queue.count + received.count <= 3`
///   when the initial total is 0 and the counterexample
///   total is 4);
/// - single-atom bounds from the initial and
///   counterexample values;
/// - Bool facts: a flag pinned to its initial value, a
///   pair equivalence, and guarded bounds
///   (`!open || x <= 2`);
/// - coefficient forms (`a == 2 * b`, `2 * a + b <= 6`)
///   pinned, one-sided, and counterexample-excluding;
/// - all-elements bounds over integer arrays and sets
///   (`queue.allSatisfy { $0 >= 0 }`), after the cheaper
///   shapes so existing searches keep their order.
///
/// Every candidate holds in every initial state (checked
/// exactly); whether it is preserved and strong enough is
/// decided by running the proof with it conjoined.
private func synthesizedLemmaCandidates(
    model: AnalyzedModel,
    counterexample: ProofCounterexample
) -> [LemmaCandidate] {
    let (atoms, bools, aggregates, collections) =
        lemmaAtoms(
            model: model, counterexample: counterexample)
    guard let firstAtom = atoms.first,
          !firstAtom.initialValues.isEmpty
    else {
        // Bool-only candidates still apply when no integer
        // atom exists; they are generated below with an
        // empty atom list.
        if bools.isEmpty { return [] }
        return boolLemmaCandidates(
            atoms: [], bools: bools)
    }
    let initialCount = firstAtom.initialValues.count

    var candidates: [LemmaCandidate] = []
    var seen: Set<String> = []
    func add(_ candidate: LemmaCandidate) {
        guard seen.insert(candidate.swiftRendered).inserted
        else { return }
        candidates.append(candidate)
    }

    for candidate in aggregateLemmaCandidates(
        aggregates: aggregates)
    {
        add(candidate)
    }

    func formValues(
        _ terms: [(LemmaAtom, Int)]
    ) -> (initial: [Int], before: Int)? {
        var initial: [Int] = []
        for state in 0..<initialCount {
            guard let value = checkedSum(terms.map {
                ($0.1, $0.0.initialValues[state])
            }) else { return nil }
            initial.append(value)
        }
        guard let before = checkedSum(terms.map {
            ($0.1, $0.0.beforeValue)
        }) else { return nil }
        return (initial, before)
    }

    func termExpression(_ atom: LemmaAtom, _ coefficient: Int)
        -> Expr
    {
        coefficient == 1
            ? atom.expression
            : Expr(
                .binary(
                    .multiply,
                    Expr(.literal(.int(coefficient)), line: 0),
                    atom.expression),
                line: 0)
    }
    func linearExpression(
        _ terms: [(LemmaAtom, Int)],
        _ comparison: BinaryOperator, _ bound: Int
    ) -> Expr {
        var lhs = termExpression(terms[0].0, abs(terms[0].1))
        if terms[0].1 < 0 {
            lhs = Expr(.unary(.negate, lhs), line: 0)
        }
        for term in terms.dropFirst() {
            lhs = Expr(
                .binary(
                    term.1 < 0 ? .subtract : .add, lhs,
                    termExpression(term.0, abs(term.1))),
                line: 0)
        }
        return Expr(
            .binary(
                comparison, lhs,
                Expr(.literal(.int(bound)), line: 0)),
            line: 0)
    }
    func linearRendered(
        _ terms: [(LemmaAtom, Int)],
        _ comparison: BinaryOperator, _ bound: Int,
        tla: Bool
    ) -> String {
        let op: String
        switch comparison {
        case .equal: op = tla ? "=" : "=="
        case .lessOrEqual: op = "<="
        case .greaterOrEqual: op = ">="
        case .less: op = "<"
        case .greater: op = ">"
        default: op = "?"
        }
        func magnitude(_ atom: LemmaAtom, _ coefficient: Int)
            -> String
        {
            let name = tla ? atom.tlaName : atom.swiftName
            return coefficient == 1
                ? name : "\(coefficient) * \(name)"
        }
        if terms.count == 2, terms[0].1 > 0, terms[1].1 < 0,
           bound != Int.min {
            // `a - b <= d` reads better moved across:
            // `a <= b + d`, `a + |d| <= b` for negative d,
            // and plain `a <= b` for d == 0.
            let a = magnitude(terms[0].0, terms[0].1)
            let b = magnitude(terms[1].0, -terms[1].1)
            if bound == 0 { return "\(a) \(op) \(b)" }
            if bound > 0 { return "\(a) \(op) \(b) + \(bound)" }
            return "\(a) + \(-bound) \(op) \(b)"
        }
        var lhs = terms[0].1 < 0
            ? "-\(magnitude(terms[0].0, -terms[0].1))"
            : magnitude(terms[0].0, terms[0].1)
        for term in terms.dropFirst() {
            lhs += term.1 < 0
                ? " - \(magnitude(term.0, -term.1))"
                : " + \(magnitude(term.0, term.1))"
        }
        return "\(lhs) \(op) \(bound)"
    }

    func addLinear(
        _ terms: [(LemmaAtom, Int)],
        _ comparison: BinaryOperator, _ bound: Int
    ) {
        guard let values = formValues(terms),
              values.initial.allSatisfy({
                  comparisonHolds(comparison, $0, bound)
              })
        else { return }
        add(LemmaCandidate(
            expression: linearExpression(terms, comparison, bound),
            swiftRendered: linearRendered(
                terms, comparison, bound, tla: false),
            tlaRendered: linearRendered(
                terms, comparison, bound, tla: true),
            excludesCounterexample: !comparisonHolds(
                comparison, values.before, bound),
            widensSearchBudget: terms.contains {
                $0.0.isElementSum
            }))
    }

    let pairs: [(LemmaAtom, LemmaAtom)] = atoms.indices
        .flatMap { first in
            atoms.indices
                .filter { $0 > first }
                .map { (atoms[first], atoms[$0]) }
        }
    // Strongest shapes first: exact relations, then
    // one-sided ones, then single-atom bounds. Within a
    // shape, candidates excluding the counterexample come
    // first (see `excludesCounterexample`).
    func addShape(_ generate: ((LemmaAtom, LemmaAtom)) -> Void) {
        let start = candidates.count
        for pair in pairs { generate(pair) }
        guard start < candidates.count else { return }
        let shape = Array(candidates[start...])
        candidates.replaceSubrange(
            start..., with: shape.filter(\.excludesCounterexample)
                + shape.filter { !$0.excludesCounterexample })
    }
    func initialForm(_ terms: [(LemmaAtom, Int)]) -> Int? {
        formValues(terms)?.initial.first
    }
    addShape { a, b in
        let terms = [(a, 1), (b, -1)]
        if let bound = initialForm(terms) {
            addLinear(terms, .equal, bound)
        }
    }
    addShape { a, b in
        let terms = [(a, 1), (b, 1)]
        if let bound = initialForm(terms) {
            addLinear(terms, .equal, bound)
        }
    }
    addShape { a, b in
        let terms = [(a, 1), (b, -1)]
        if let bound = initialForm(terms) {
            addLinear(terms, .lessOrEqual, bound)
            addLinear(terms, .greaterOrEqual, bound)
        }
    }
    addShape { a, b in
        let terms = [(a, 1), (b, 1)]
        if let bound = initialForm(terms) {
            addLinear(terms, .lessOrEqual, bound)
            addLinear(terms, .greaterOrEqual, bound)
        }
    }
    for atom in atoms {
        let initial = atom.initialValues[0]
        addLinear([(atom, 1)], .lessOrEqual, initial)
        addLinear([(atom, 1)], .greaterOrEqual, initial)
        addLinear([(atom, 1)], .equal, initial)
        if initial < atom.beforeValue {
            addLinear([(atom, 1)], .less, atom.beforeValue)
        }
        if initial > atom.beforeValue {
            addLinear([(atom, 1)], .greater, atom.beforeValue)
        }
    }
    // The weakest pair bound that still excludes the
    // counterexample: a total that starts at 0 and is 4 in
    // the counterexample gets `<= 3`, where the pinned
    // forms above only offer `== 0` and `<= 0`.
    addShape { a, b in
        for terms in [[(a, 1), (b, 1)], [(a, 1), (b, -1)]] {
            guard let values = formValues(terms),
                  let initial = values.initial.first
            else { continue }
            if values.before > initial,
               values.before != Int.min {
                addLinear(
                    terms, .lessOrEqual, values.before - 1)
            }
            if values.before < initial,
               values.before != Int.max {
                addLinear(
                    terms, .greaterOrEqual, values.before + 1)
            }
        }
    }
    for candidate in boolLemmaCandidates(
        atoms: atoms, bools: bools)
    where seen.insert(candidate.swiftRendered).inserted {
        candidates.append(candidate)
    }
    // Coefficient forms, after the unit shapes and the
    // Bool facts: exact, one-sided, then the weakest
    // counterexample-excluding bound.
    let forms: [(LemmaAtom, LemmaAtom) -> [(LemmaAtom, Int)]] = [
        { a, b in [(a, 2), (b, 1)] },
        { a, b in [(a, 1), (b, 2)] },
        { a, b in [(a, 2), (b, -1)] },
        { a, b in [(a, 1), (b, -2)] },
    ]
    do {
        for form in forms {
            addShape { a, b in
                let terms = form(a, b)
                if let bound = initialForm(terms) {
                    addLinear(terms, .equal, bound)
                }
            }
        }
        for form in forms {
            addShape { a, b in
                let terms = form(a, b)
                if let bound = initialForm(terms) {
                    addLinear(terms, .lessOrEqual, bound)
                    addLinear(terms, .greaterOrEqual, bound)
                }
            }
        }
        for form in forms {
            addShape { a, b in
                let terms = form(a, b)
                guard let values = formValues(terms),
                      let initial = values.initial.first
                else { return }
                if values.before > initial,
                   values.before != Int.min {
                    addLinear(
                        terms, .lessOrEqual, values.before - 1)
                }
                if values.before < initial,
                   values.before != Int.max {
                    addLinear(
                        terms, .greaterOrEqual,
                        values.before + 1)
                }
            }
        }
    }
    for candidate in allSatisfyLemmaCandidates(
        collections: collections)
    where seen.insert(candidate.swiftRendered).inserted {
        candidates.append(candidate)
    }
    return candidates
}

/// Bool candidates: a flag pinned to its initial value, a
/// pair equivalence or disequivalence, and guarded atom
/// bounds (`!open || x <= 2`: while the flag is up, the
/// atom stays under the bound). Guarded bounds that
/// exclude the counterexample come first, then the
/// initial-value bounds.
private func boolLemmaCandidates(
    atoms: [LemmaAtom], bools: [LemmaBoolVariable]
) -> [LemmaCandidate] {
    var candidates: [LemmaCandidate] = []
    var seen: Set<String> = []
    func add(
        _ expression: Expr, swift: String, tla: String,
        initialHolds: [Bool], beforeHolds: Bool
    ) {
        guard initialHolds.allSatisfy({ $0 }),
              seen.insert(swift).inserted
        else { return }
        candidates.append(LemmaCandidate(
            expression: expression, swiftRendered: swift,
            tlaRendered: tla,
            excludesCounterexample: !beforeHolds))
    }
    func identifier(_ name: String) -> Expr {
        Expr(.identifier(name), line: 0)
    }
    for flag in bools {
        let initial = flag.initialValues[0]
        add(
            Expr(
                .binary(
                    .equal, identifier(flag.name),
                    Expr(.literal(.bool(initial)), line: 0)),
                line: 0),
            swift: "\(flag.name) == \(initial)",
            tla: "\(flag.name) = \(initial ? "TRUE" : "FALSE")",
            initialHolds: flag.initialValues.map { $0 == initial },
            beforeHolds: flag.beforeValue == initial)
    }
    for first in bools.indices {
        for second in bools.indices where second > first {
            let a = bools[first]
            let b = bools[second]
            add(
                Expr(
                    .binary(
                        .equal, identifier(a.name),
                        identifier(b.name)),
                    line: 0),
                swift: "\(a.name) == \(b.name)",
                tla: "\(a.name) = \(b.name)",
                initialHolds: zip(
                    a.initialValues, b.initialValues
                ).map { $0 == $1 },
                beforeHolds: a.beforeValue == b.beforeValue)
            add(
                Expr(
                    .binary(
                        .notEqual, identifier(a.name),
                        identifier(b.name)),
                    line: 0),
                swift: "\(a.name) != \(b.name)",
                tla: "\(a.name) # \(b.name)",
                initialHolds: zip(
                    a.initialValues, b.initialValues
                ).map { $0 != $1 },
                beforeHolds: a.beforeValue != b.beforeValue)
        }
    }
    // Guarded bounds, counterexample-excluding shapes
    // first: `flag => atom <= before - 1` and kin, then
    // the initial-value bounds.
    let boundShapes: [(
        comparison: BinaryOperator,
        bound: (LemmaAtom) -> Int?
    )] = [
        (.lessOrEqual, { atom in
            atom.beforeValue == Int.min
                ? nil : atom.beforeValue - 1
        }),
        (.greaterOrEqual, { atom in
            atom.beforeValue == Int.max
                ? nil : atom.beforeValue + 1
        }),
        (.lessOrEqual, { $0.initialValues[0] }),
        (.greaterOrEqual, { $0.initialValues[0] }),
    ]
    for shape in boundShapes {
        for flag in bools {
            for polarity in [true, false] {
                for atom in atoms {
                    guard let bound = shape.bound(atom)
                    else { continue }
                    let guardHolds = { (value: Bool) in
                        polarity ? value : !value
                    }
                    let comparison = Expr(
                        .binary(
                            shape.comparison, atom.expression,
                            Expr(
                                .literal(.int(bound)), line: 0)),
                        line: 0)
                    let negatedGuard = polarity
                        ? Expr(
                            .unary(.not, identifier(flag.name)),
                            line: 0)
                        : identifier(flag.name)
                    let op = shape.comparison == .lessOrEqual
                        ? "<=" : ">="
                    add(
                        Expr(
                            .binary(.or, negatedGuard, comparison),
                            line: 0),
                        swift: "\(polarity ? "!" : "")\(flag.name)"
                            + " || \(atom.swiftName) \(op) \(bound)",
                        tla: "\(polarity ? "~" : "")\(flag.name)"
                            + " \\/ \(atom.tlaName) \(op) \(bound)",
                        initialHolds: zip(
                            flag.initialValues,
                            atom.initialValues
                        ).map {
                            !guardHolds($0)
                                || comparisonHolds(
                                    shape.comparison, $1, bound)
                        },
                        beforeHolds: !guardHolds(flag.beforeValue)
                            || comparisonHolds(
                                shape.comparison,
                                atom.beforeValue, bound))
                }
            }
        }
    }
    return candidates
}

/// Searches synthesised candidates for a conjunction that
/// proves: singles excluding the counterexample first, then
/// pairs from a capped pool, then a counterexample-guided
/// iteration (CEGIS-style) for conjunctions of three or
/// more: conjoin a candidate excluding the current
/// counterexample, prove again, and let the new
/// counterexample drive the next candidate, backtracking
/// over candidate choices. The iteration is bounded -- at
/// most five lemmas in a conjunction, at most twelve
/// candidate choices tried per counterexample, at most 48
/// proof attempts in all -- and a conjunction is reported
/// only when its proof actually succeeds; nothing is
/// suggested on the strength of the generation heuristics
/// alone.
private func synthesizedLemmas(
    model: AnalyzedModel,
    selected: [String]?,
    lemmas: [String],
    counterexample: ProofCounterexample,
    smt: SMTBackendOptions?,
    equalitySpelling: String
) -> [String] {
    let candidates = synthesizedLemmaCandidates(
        model: model, counterexample: counterexample)
    func proves(_ extra: [LemmaCandidate]) -> Bool {
        (try? proveModel(
            model, invariants: selected, lemmas: lemmas,
            extraPredicates: extra.map {
                (name: $0.rendered(
                    equalitySpelling: equalitySpelling),
                 expression: $0.expression)
            },
            smt: smt, provedOnly: true))?
            .isProved == true
    }
    let widens = candidates.contains(where: \.widensSearchBudget)
    let singles = candidates.filter(\.excludesCounterexample)
    for candidate in singles.prefix(widens ? 48 : 24)
    where proves([candidate]) {
        return [candidate.rendered(
            equalitySpelling: equalitySpelling)]
    }
    // Quantified aggregates sit at the front of the
    // candidate list and element-sum forms behind the
    // count shapes; widen the pair pool and attempt cap
    // when either is present so they do not crowd out the
    // pair shapes behind them.
    let pool = Array(candidates.prefix(widens ? 18 : 14))
    let attemptCap = widens ? 96 : 64
    var attempts = 0
    for first in pool.indices {
        for second in pool.indices where second > first {
            let pair = [pool[first], pool[second]]
            guard pair.contains(where: \.excludesCounterexample)
            else { continue }
            attempts += 1
            if attempts > attemptCap { break }
            if proves(pair) {
                return pair.map {
                    $0.rendered(equalitySpelling: equalitySpelling)
                }
            }
        }
    }
    // Counterexample-guided iteration. The root is the
    // original refutation, so no proof is spent re-deriving
    // it; each child conjoins one candidate that excludes
    // the counterexample its parent was refuted by, and is
    // proved in full (not proved-only) so a refutation
    // yields the next counterexample. A candidate that is
    // not preserved, or too weak, is refuted by a step the
    // next candidate must exclude; an undecided child is a
    // dead end, since it yields no counterexample to guide
    // the search. Conjunctions already tried are not
    // retried under a different addition order.
    var budget = 48
    var visited: Set<[String]> = []
    func iterate(
        chosen: [LemmaCandidate],
        counterexample: ProofCounterexample
    ) -> [LemmaCandidate]? {
        guard chosen.count < 5 else { return nil }
        let chosenNames = Set(chosen.map(\.swiftRendered))
        let options = synthesizedLemmaCandidates(
            model: model, counterexample: counterexample
        ).filter {
            $0.excludesCounterexample
                && !chosenNames.contains($0.swiftRendered)
        }.prefix(12)
        for option in options {
            guard budget > 0 else { return nil }
            let next = chosen + [option]
            let key = next.map(\.swiftRendered).sorted()
            guard visited.insert(key).inserted else { continue }
            budget -= 1
            let result = try? proveModel(
                model, invariants: selected, lemmas: lemmas,
                extraPredicates: next.map {
                    (name: $0.rendered(
                        equalitySpelling: equalitySpelling),
                     expression: $0.expression)
                },
                smt: smt)
            switch result {
            case .proved:
                return next
            case .refuted(let nextCounterexample)
                where nextCounterexample.obligation != .initial:
                if let found = iterate(
                    chosen: next,
                    counterexample: nextCounterexample)
                {
                    return found
                }
            default:
                continue
            }
        }
        return nil
    }
    guard let found = iterate(
        chosen: [], counterexample: counterexample)
    else { return [] }
    return found.map {
        $0.rendered(equalitySpelling: equalitySpelling)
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
    lemmas: [String],
    extraPredicates: [(name: String, expression: Expr)] = [],
    smt: SMTBackendOptions? = nil,
    provedOnly: Bool = false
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
    for extra in extraPredicates {
        predicates.append(ProofPredicate(
            name: extra.name,
            expanded: expandOperators(
                extra.expression, operators: operatorsByName)))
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

    var prover = Prover(
        model: model, predicates: predicates, smt: smt,
        provedOnly: provedOnly)
    return prover.run()
}

/// Proves predicate expressions (not necessarily named
/// invariants) by induction over the model's Init/Next, for
/// the THEOREM/PROOF obligation engine. `includeInitial`
/// false discharges only the step obligation
/// `Inv /\ Next => Inv'`.
func provePredicateExprs(
    _ model: AnalyzedModel,
    predicates: [(name: String, expression: Expr)],
    includeInitial: Bool = true,
    smt: SMTBackendOptions? = nil,
    provedOnly: Bool = false
) -> ProofResult {
    let operatorsByName = model.operatorsByName
    let expanded = predicates.map {
        ProofPredicate(
            name: $0.name,
            expanded: expandOperators(
                $0.expression, operators: operatorsByName))
    }
    guard !expanded.isEmpty else {
        return .undecided(
            reason: "no predicate to prove", obligation: nil)
    }
    if model.assumeOnly {
        return .undecided(
            reason: "an ASSUME-only module has no state graph",
            obligation: nil)
    }
    var prover = Prover(
        model: model, predicates: expanded,
        includeInitial: includeInitial, smt: smt,
        provedOnly: provedOnly)
    return prover.run()
}

/// The outcome of a state-predicate implication
/// `assumptions => goal` over the linear fragment.
enum ImplicationOutcome {
    case proved
    /// A verified state satisfying the assumptions and
    /// falsifying the goal.
    case refutedState([VariableValue])
    case unproven(reason: String)
}

/// Whether an expression can rank states in the linear
/// fragment: it linearises, and no bare variable it reads
/// is known to hold a non-integer (a record-valued TLA+
/// variable carries a placeholder Int type, and ranking by
/// the record itself would only waste obligations).
func isLinearRanking(model: AnalyzedModel, expression: Expr) -> Bool {
    let prover = Prover(model: model, predicates: [])
    guard let form = prover.linearForm(expression) else {
        return false
    }
    for variable in form.variables.values
    where variable.dictionaryKey == nil && !variable.after {
        if let index = model.variables.firstIndex(
            where: { $0.name == variable.stateName }),
           index < model.initialValues.count,
           case .int = model.initialValues[index] {
            continue
        }
        if model.variableTypes[variable.stateName] == .int,
           model.initialValues.isEmpty {
            continue
        }
        // A variable with no integer initial value may still
        // be an integer the model never initialises to a
        // literal; only a known non-integer initial value
        // disqualifies it.
        if let index = model.variables.firstIndex(
            where: { $0.name == variable.stateName }),
           index < model.initialValues.count {
            return false
        }
    }
    return true
}

// MARK: - Syntactic fast path

/// Whether `assumptions => goal` follows syntactically:
/// the goal is a conjunct of the assumptions, or follows
/// from assumption conjuncts by monotonicity of a linear
/// comparison, or by a case split on a disjunctive goal
/// (the ENABLED shape `b > 0 \/ (b <= 0 /\ a > 0)` under
/// `a > 0`). Only side-constraint-free linear comparisons
/// are recognised -- exactly the shapes whose extracted
/// constraints the linear fragment would also decide -- so
/// taking the fast path never changes an outcome, a
/// reason, or a method string; it only skips the
/// Fourier-Motzkin elimination (and the DNF branch
/// product) for obligations that are already settled by
/// their statement. An identical nonlinear conjunct, for
/// example, is deliberately not taken: the fragment drops
/// it and stays unproven, and so does this.
func syntacticImplication(
    model: AnalyzedModel,
    assumptions: [Expr],
    goal: Expr,
    extraIntegerNames: Set<String> = []
) -> Bool {
    let prover = Prover(
        model: model, predicates: [],
        extraIntegerNames: extraIntegerNames)
    return prover.syntacticallyImplies(
        assumptions: assumptions, goal: goal)
}

/// Assumption conjuncts with the redundant comparison
/// conjuncts dropped: a side-constraint-free linear
/// comparison the other conjuncts already imply by
/// interval facts (`a >= 0` beside `a > 0`) carries no
/// constraint the solver does not already extract from
/// the rest, so dropping it leaves every DNF branch's
/// constraint system -- and with it the outcome --
/// unchanged, while letting pending assumptions that
/// differ only in such a conjunct share a cache entry.
/// A conjunct is never dropped on the strength of a
/// contradiction among the rest: that would let the
/// contradiction itself be dismantled one conjunct at
/// a time.
func droppingRedundantComparisonConjuncts(
    model: AnalyzedModel, conjuncts: [Expr]
) -> [Expr] {
    let prover = Prover(model: model, predicates: [])
    var result = conjuncts
    var index = 0
    while index < result.count {
        let conjunct = result[index]
        guard prover.comparisonFact(conjunct) != nil else {
            index += 1
            continue
        }
        var others = result
        others.remove(at: index)
        let falseGoal = Expr(.literal(.bool(false)), line: 0)
        if prover.syntacticallyImplies(
            assumptions: others, goal: conjunct),
           !prover.syntacticallyImplies(
               assumptions: others, goal: falseGoal) {
            result = others
            index = 0
        } else {
            index += 1
        }
    }
    return result
}

extension Prover {
    /// One term of a normalised linear form.
    struct FormTerm: Hashable {
        let name: String
        let coefficient: Int
    }

    /// A primitive linear form with a canonical sign: the
    /// first coefficient (by variable name) is positive.
    /// `2a - 2b`, `a - b`, and `b - a` all normalise to
    /// the same key up to the interval they carry, which
    /// is what makes monotonicity a dictionary lookup.
    struct FormKey: Hashable {
        let terms: [FormTerm]
    }

    /// The values one normalised form is known to take:
    /// an interval plus excluded points (disequalities).
    struct FormInterval {
        var lower: Int?
        var upper: Int?
        var excluded: Set<Int> = []

        var isEmpty: Bool {
            guard let lower, let upper else { return false }
            if lower > upper { return true }
            return lower == upper && excluded.contains(lower)
        }

        mutating func merge(_ other: FormInterval) {
            if let otherLower = other.lower {
                lower = lower.map { max($0, otherLower) }
                    ?? otherLower
            }
            if let otherUpper = other.upper {
                upper = upper.map { min($0, otherUpper) }
                    ?? otherUpper
            }
            if !other.excluded.isEmpty {
                excluded.formUnion(other.excluded)
            }
        }

        /// Whether every value in this interval lies in
        /// `needed`.
        func isWithin(_ needed: FormInterval) -> Bool {
            if let neededLower = needed.lower {
                guard let lower, lower >= neededLower
                else { return false }
            }
            if let neededUpper = needed.upper {
                guard let upper, upper <= neededUpper
                else { return false }
            }
            for value in needed.excluded {
                if excluded.contains(value) { continue }
                if let lower, value < lower { continue }
                if let upper, value > upper { continue }
                return false
            }
            return true
        }
    }

    enum ComparisonFact {
        /// The comparison is a constant truth value.
        case constant(Bool)
        /// The comparison bounds one normalised form.
        case interval(FormKey, FormInterval)
    }

    /// The interval fact of a linear comparison, or nil
    /// when the shape is not one (a nonlinear side, a
    /// side constraint, a non-comparison). `negated`
    /// reads the comparison under a `not`. Cached per
    /// prover (see `comparisonFactCache`).
    func comparisonFact(
        _ expression: Expr, negated: Bool = false
    ) -> ComparisonFact? {
        // Only small comparisons are cached: hashing a
        // long sum leaf costs as much as its form, and
        // those leaves are not the repeated conjuncts.
        func isAddChain(_ side: Expr) -> Bool {
            guard case .binary(let op, let left, let right)
                    = side.kind,
                  op == .add || op == .subtract
            else { return false }
            for child in [left, right] {
                if case .binary(let childOp, _, _) = child.kind,
                   childOp == .add || childOp == .subtract {
                    return true
                }
            }
            return false
        }
        func isCacheable(_ expr: Expr) -> Bool {
            switch expr.kind {
            case .label(_, let body), .unary(.not, let body):
                return isCacheable(body)
            case .binary(_, let left, let right):
                return !isAddChain(left) && !isAddChain(right)
            default:
                return true
            }
        }
        guard isCacheable(expression) else {
            return comparisonFactUncached(
                expression, negated: negated)
        }
        let key = ComparisonFactKey(
            expression: expression, negated: negated)
        if let cached = comparisonFactCache.facts[key] {
            return cached
        }
        let fact = comparisonFactUncached(
            expression, negated: negated)
        comparisonFactCache.facts[key] = fact
        return fact
    }

    func comparisonFactUncached(
        _ expression: Expr, negated: Bool
    ) -> ComparisonFact? {
        switch expression.kind {
        case .label(_, let body):
            return comparisonFact(body, negated: negated)
        case .literal(.bool(let value)):
            return .constant(value != negated)
        case .unary(.not, let inner):
            return comparisonFact(inner, negated: !negated)
        case .binary(let op, let left, let right):
            // A literal equality is a constant: the
            // unrolled `while let` exit depths past the
            // first carry `nil != nil` as a guard, and
            // recognising it makes those paths'
            // combinations contradictory on their facts
            // alone instead of solving each one.
            if op == .equal || op == .notEqual {
                func literalValue(_ side: Expr) -> Value? {
                    switch side.kind {
                    case .literal(let value): return value
                    case .nilLiteral: return .optional(nil)
                    default: return nil
                    }
                }
                if let leftValue = literalValue(left),
                   let rightValue = literalValue(right) {
                    var holds = leftValue == rightValue
                    if op == .notEqual { holds.toggle() }
                    if negated { holds.toggle() }
                    return .constant(holds)
                }
            }
            let effective: BinaryOperator
            switch (op, negated) {
            case (.less, false), (.greaterOrEqual, true):
                effective = .less
            case (.lessOrEqual, false), (.greater, true):
                effective = .lessOrEqual
            case (.greater, false), (.lessOrEqual, true):
                effective = .greater
            case (.greaterOrEqual, false), (.less, true):
                effective = .greaterOrEqual
            case (.equal, false), (.notEqual, true):
                effective = .equal
            case (.notEqual, false), (.equal, true):
                effective = .notEqual
            case (.membership, _), (.notMembership, _):
                // `form \in Nat` is `form >= 0` and
                // `form \in Int` is a constant truth for an
                // integer form, the same reading extraction
                // gives them; this is what lets a cited
                // lemma's antecedent (`a \in Int /\ a >= 0`)
                // follow syntactically from `a \in Nat`
                // instead of falling through to the branch
                // product over every instantiated instance.
                let inside = (op == .membership) != negated
                guard case .identifier(let domain) = right.kind,
                      domain == "Nat" || domain == "Int",
                      let form = syntacticForm(left)
                else { return nil }
                if domain == "Int" {
                    return .constant(inside)
                }
                return differenceFact(
                    coefficients: form.coefficients,
                    constant: form.constant,
                    op: inside ? .greaterOrEqual : .less)
            default:
                return nil
            }
            guard let leftForm = syntacticForm(left),
                  let rightForm = syntacticForm(right),
                  let difference = leftForm.adding(
                      rightForm, sign: -1)
            else { return nil }
            return differenceFact(
                coefficients: difference.coefficients,
                constant: difference.constant,
                op: effective)
        default:
            return nil
        }
    }

    /// The form a comparison side contributes to a
    /// syntactic interval fact: the side-free form, or --
    /// for a product or division at the top -- the general
    /// lineariser's form with its side alternatives
    /// dropped. Dropping them only loses facts (the sign
    /// split, the remainder range); the form itself is
    /// the expression's value under its shared abstract
    /// key, so an interval read off `a * b \in Nat` and
    /// one read off `a * b >= 0` are about the same
    /// variable, which is what lets modus ponens close a
    /// cited `NatMulClosed` instance against a
    /// nonnegativity goal. Other shapes keep the
    /// side-free reading, so the fast path does not pay
    /// for the general lineariser on every comparison.
    func syntacticForm(_ expression: Expr) -> LinearForm? {
        if let form = sideFreeLinearForm(expression) {
            return form
        }
        switch expression.kind {
        case .binary(.multiply, _, _), .binary(.power, _, _),
             .binary(.divide, _, _), .binary(.remainder, _, _),
             .binary(.tlaDivide, _, _),
             .binary(.tlaRemainder, _, _),
             .unary(.negate, _), .label(_, _), .prime(_):
            return linearForm(expression)?.form
        default:
            return nil
        }
    }

    /// The linear form of an expression when it has one
    /// with no side constraints. The common arithmetic
    /// shapes are built directly, without the proof
    /// variable table and side alternatives the general
    /// lineariser allocates; shapes that can only carry
    /// side constraints (a conditional ranking, a
    /// division, a square) are refused without asking it.
    func sideFreeLinearForm(_ expression: Expr) -> LinearForm? {
        switch simpleLinearForm(expression) {
        case .some(let form):
            return form
        case .none:
            break
        }
        guard let result = linearForm(expression),
              result.side.count == 1,
              result.side[0].isEmpty
        else { return nil }
        return result.form
    }

    /// A side-constraint-free linear form for the plain
    /// arithmetic shapes, built without allocations the
    /// general lineariser makes. The outer nil means the
    /// shape may still have such a form through the
    /// general lineariser; `.some(nil)` means it cannot,
    /// so the caller need not ask.
    func simpleLinearForm(
        _ expression: Expr, after: Bool = false
    ) -> LinearForm?? {
        switch expression.kind {
        case .literal(.int(let value)):
            return .some(LinearForm(constant: value))
        case .literal:
            return .some(nil)
        case .identifier(let name):
            switch identifierReading(name) {
            case .constant(let value):
                return .some(LinearForm(constant: value))
            case .integerVariable:
                let key = proofKey(stateName: name, after: after)
                return .some(LinearForm(coefficients: [key: 1]))
            case .other:
                return .some(nil)
            }
        case .unary(.negate, let inner):
            switch simpleLinearForm(inner, after: after) {
            case .some(let form):
                return .some(form?.scaled(by: -1))
            case .none:
                return .none
            }
        case .binary(.add, _, _), .binary(.subtract, _, _):
            // Flatten the add/subtract chain and accumulate
            // into one form: a while-unrolled sum leaf is a
            // chain a hundred terms long, and merging a
            // copied coefficient dictionary at every node
            // made each leaf quadratic. The outcome matches
            // the pairwise reading: a term the general
            // lineariser might handle (`.none`) wins over a
            // term that cannot linearise (`.some(nil)`), and
            // overflow gives up the same way.
            var terms: [(sign: Int, term: Expr)] = [(1, expression)]
            var leaves: [(sign: Int, term: Expr)] = []
            while let (sign, term) = terms.popLast() {
                switch term.kind {
                case .binary(.add, let left, let right):
                    terms.append((sign, right))
                    terms.append((sign, left))
                case .binary(.subtract, let left, let right):
                    terms.append((-sign, right))
                    terms.append((sign, left))
                case .unary(.negate, let inner):
                    terms.append((-sign, inner))
                default:
                    leaves.append((sign, term))
                }
            }
            // Coefficients accumulate in a short array
            // (a sum leaf mentions a variable or two), not
            // a dictionary hashed per term.
            var constant = 0
            var coefficients: [(name: String, value: Int)] = []
            var sawUnlinearisable = false
            func addConstant(_ value: Int, sign: Int) -> Bool {
                let (signed, signOverflow) = value
                    .multipliedReportingOverflow(by: sign)
                let (sum, overflow) = constant
                    .addingReportingOverflow(signed)
                guard !signOverflow, !overflow else {
                    return false
                }
                constant = sum
                return true
            }
            func addCoefficient(
                _ name: String, _ value: Int, sign: Int
            ) -> Bool {
                let (signed, signOverflow) = value
                    .multipliedReportingOverflow(by: sign)
                guard !signOverflow else { return false }
                if let index = coefficients.firstIndex(
                    where: { $0.name == name }) {
                    let (sum, overflow) = coefficients[index]
                        .value.addingReportingOverflow(signed)
                    guard !overflow else { return false }
                    coefficients[index].value = sum
                } else {
                    coefficients.append((name, signed))
                }
                return true
            }
            for (sign, leaf) in leaves {
                // The common leaf shapes inline, without a
                // recursive call and a form allocation each.
                switch leaf.kind {
                case .literal(.int(let value)):
                    guard addConstant(value, sign: sign) else {
                        return .some(nil)
                    }
                    continue
                case .identifier(let name):
                    switch identifierReading(name) {
                    case .constant(let value):
                        guard addConstant(value, sign: sign)
                        else { return .some(nil) }
                    case .integerVariable:
                        guard addCoefficient(
                            proofKey(
                                stateName: name, after: after),
                            1, sign: sign)
                        else { return .some(nil) }
                    case .other:
                        sawUnlinearisable = true
                    }
                    continue
                default:
                    break
                }
                switch simpleLinearForm(leaf, after: after) {
                case .none:
                    return .none
                case .some(nil):
                    sawUnlinearisable = true
                case .some(let form?):
                    guard addConstant(
                        form.constant, sign: sign)
                    else { return .some(nil) }
                    for (name, coefficient)
                        in form.coefficients {
                        guard addCoefficient(
                            name, coefficient, sign: sign)
                        else { return .some(nil) }
                    }
                }
            }
            if sawUnlinearisable { return .some(nil) }
            return .some(LinearForm(
                coefficients: Dictionary(
                    uniqueKeysWithValues: coefficients
                        .filter { $0.value != 0 }
                        .map { ($0.name, $0.value) }),
                constant: constant))
        case .binary(.multiply, let left, let right):
            switch (simpleLinearForm(left, after: after),
                    simpleLinearForm(right, after: after)) {
            case (.some(let leftForm), .some(let rightForm)):
                guard let leftForm, let rightForm else {
                    return .some(nil)
                }
                if leftForm.isConstant {
                    return .some(rightForm.scaled(
                        by: leftForm.constant))
                }
                if rightForm.isConstant {
                    return .some(leftForm.scaled(
                        by: rightForm.constant))
                }
                // A product of two non-constants only
                // linearises through side constraints.
                return .some(nil)
            default:
                return .none
            }
        case .binary(.power, let base, let exponent):
            guard case .some(let exponentForm)
                    = simpleLinearForm(exponent, after: after),
                  let exponentForm, exponentForm.isConstant
            else { return .some(nil) }
            switch exponentForm.constant {
            case 0:
                return .some(LinearForm(constant: 1))
            case 1:
                return simpleLinearForm(base, after: after)
            default:
                return .some(nil)
            }
        case .binary(.divide, _, _), .binary(.remainder, _, _),
             .binary(.tlaDivide, _, _),
             .binary(.tlaRemainder, _, _),
             .conditional, .quantified, .setBuilder,
             .functionConstructor, .choose, .letIn, .lambda,
             .enabled, .always, .eventually, .leadsTo,
             .actionBox, .actionDiamond, .fairness, .trap,
             .unchanged:
            return .some(nil)
        case .prime(let inner):
            return simpleLinearForm(inner, after: true)
        case .label(_, let body):
            return simpleLinearForm(body, after: after)
        case .index(let base, let key),
             .tlaIndex(let base, let key):
            guard case .literal(let keyValue) = key.kind,
                  case .identifier(let name) = base.kind,
                  isDictionaryVariable(name)
                    || model.variableTypes[name] == nil
                    || model.variableTypes[name] == .int
            else { return .none }
            let key = proofKey(
                stateName: name, dictionaryKey: keyValue,
                after: after)
            return .some(LinearForm(coefficients: [key: 1]))
        case .member(let base, let field)
            where field != "count" && field != "isEmpty"
                && field != "first":
            guard case .identifier(let name) = base.kind,
                  isDictionaryVariable(name)
                    || model.variableTypes[name] == nil
                    || model.variableTypes[name] == .int
            else { return .none }
            let key = proofKey(
                stateName: name,
                dictionaryKey: .string(field), after: after)
            return .some(LinearForm(coefficients: [key: 1]))
        case .functionCall(let name, _)
            where name != "Len" && name != "Cardinality":
            return .some(nil)
        default:
            return .none
        }
    }

    /// The fact of `sum(coeff * var) + constant <op> 0`,
    /// normalised to an interval on the primitive form.
    func differenceFact(
        coefficients: [String: Int],
        constant: Int,
        op: BinaryOperator
    ) -> ComparisonFact? {
        let nonzero = coefficients.values.contains(0)
            ? coefficients.filter { $0.value != 0 }
            : coefficients
        if nonzero.isEmpty {
            switch op {
            case .less: return .constant(constant < 0)
            case .lessOrEqual: return .constant(constant <= 0)
            case .greater: return .constant(constant > 0)
            case .greaterOrEqual:
                return .constant(constant >= 0)
            case .equal: return .constant(constant == 0)
            case .notEqual: return .constant(constant != 0)
            default: return nil
            }
        }
        guard constant != Int.min else { return nil }
        var divisor = 0
        for coefficient in nonzero.values {
            guard coefficient != Int.min else { return nil }
            divisor = gcd(divisor, abs(coefficient))
        }
        guard divisor > 0 else { return nil }
        var terms: [FormTerm]
        if nonzero.count == 1, let only = nonzero.first {
            terms = [FormTerm(
                name: only.key,
                coefficient: only.value / divisor)]
        } else {
            terms = nonzero.map {
                FormTerm(
                    name: $0.key, coefficient: $0.value / divisor)
            }.sorted { $0.name < $1.name }
        }
        // difference = sign * divisor * form + constant,
        // with the form's first coefficient positive.
        var sign = 1
        if terms[0].coefficient < 0 {
            sign = -1
            terms = terms.map {
                FormTerm(
                    name: $0.name,
                    coefficient: -$0.coefficient)
            }
        }
        let key = FormKey(terms: terms)
        // Bounds on the difference, as `difference <= bound`
        // and `difference >= bound` halves.
        var interval = FormInterval()
        func applyUpperBound(_ bound: Int) -> Bool {
            // sign * divisor * form <= bound - constant
            let (rhs, overflow) = bound
                .subtractingReportingOverflow(constant)
            guard !overflow else { return false }
            if sign > 0 {
                interval.upper = floorDiv(rhs, divisor)
            } else {
                interval.lower = ceilDiv(-rhs, divisor)
            }
            return true
        }
        func applyLowerBound(_ bound: Int) -> Bool {
            let (rhs, overflow) = bound
                .subtractingReportingOverflow(constant)
            guard !overflow else { return false }
            if sign > 0 {
                interval.lower = ceilDiv(rhs, divisor)
            } else {
                interval.upper = floorDiv(-rhs, divisor)
            }
            return true
        }
        switch op {
        case .less:
            guard applyUpperBound(-1) else { return nil }
        case .lessOrEqual:
            guard applyUpperBound(0) else { return nil }
        case .greater:
            guard applyLowerBound(1) else { return nil }
        case .greaterOrEqual:
            guard applyLowerBound(0) else { return nil }
        case .equal:
            guard applyUpperBound(0), applyLowerBound(0)
            else { return nil }
        case .notEqual:
            // sign * divisor * form = -constant has an
            // integer solution only when the divisor
            // divides the constant; otherwise the
            // disequality is a constant truth.
            guard constant % divisor == 0 else {
                return .constant(true)
            }
            interval.excluded = [sign > 0
                ? -constant / divisor
                : constant / divisor]
        default:
            return nil
        }
        return .interval(key, interval)
    }

    /// Collects the interval facts of the assumption
    /// conjuncts. A conjunct outside the recognised
    /// shapes contributes nothing, exactly as extraction
    /// drops it.
    func syntacticFacts(
        assumptions: [Expr]
    ) -> (facts: [FormKey: FormInterval], contradictory: Bool) {
        var facts: [FormKey: FormInterval] = [:]
        var contradictory = false
        func add(_ expression: Expr) {
            switch expression.kind {
            case .label(_, let body):
                add(body)
            case .binary(.and, let left, let right):
                add(left)
                add(right)
            default:
                guard let fact = comparisonFact(expression)
                else { return }
                switch fact {
                case .constant(let holds):
                    if !holds { contradictory = true }
                case .interval(let key, let interval):
                    var merged = facts[key] ?? FormInterval()
                    merged.merge(interval)
                    if merged.isEmpty { contradictory = true }
                    facts[key] = merged
                }
            }
        }
        for assumption in assumptions { add(assumption) }
        return (facts, contradictory)
    }

    /// The interval facts of several conjunct groups
    /// combined: the facts `syntacticFacts` collects over
    /// the concatenation, from each group's own facts.
    /// Branch combinations merge precomputed group facts
    /// instead of rescanning every conjunct of every
    /// combination -- a while-unrolled invariant has a
    /// hundred branches of a hundred conjuncts each, and
    /// the combinations multiply.
    func mergedSyntacticFacts(
        _ groups: [(
            facts: [FormKey: FormInterval], contradictory: Bool
        )]
    ) -> (facts: [FormKey: FormInterval], contradictory: Bool) {
        var facts: [FormKey: FormInterval] = [:]
        var contradictory = false
        for group in groups {
            if group.contradictory { contradictory = true }
            for (key, interval) in group.facts {
                var merged = facts[key] ?? FormInterval()
                merged.merge(interval)
                if merged.isEmpty { contradictory = true }
                facts[key] = merged
            }
        }
        return (facts, contradictory)
    }

    /// The interval facts of each branch, sharing the
    /// work along common conjunct prefixes: the branches
    /// of a while-unrolled invariant are prefixes of one
    /// another (`count > 0`, `count - 1 > 0`, ...), so
    /// collecting each branch's facts from scratch merges
    /// the same condition facts a hundred times over.
    /// Consecutive branches reuse the facts of their
    /// common prefix; the facts are the ones
    /// `syntacticFacts` collects per branch.
    func branchSyntacticFacts(
        _ branches: [[Expr]]
    ) -> [(
        facts: [FormKey: FormInterval], contradictory: Bool
    )] {
        var results: [(
            facts: [FormKey: FormInterval], contradictory: Bool
        )] = []
        results.reserveCapacity(branches.count)
        var previousBranch: [Expr] = []
        // Facts of each prefix of the previous branch:
        // entry `i` covers its first `i` conjuncts.
        var previousPrefixFacts: [(
            facts: [FormKey: FormInterval], contradictory: Bool
        )] = [(facts: [:], contradictory: false)]
        for branch in branches {
            var common = 0
            while common < branch.count,
                  common < previousBranch.count,
                  branch[common] == previousBranch[common] {
                common += 1
            }
            var prefixFacts = Array(
                previousPrefixFacts.prefix(common + 1))
            var current = prefixFacts[common]
            for conjunct in branch[common...] {
                current = mergedSyntacticFacts([
                    current,
                    syntacticFacts(assumptions: [conjunct]),
                ])
                prefixFacts.append(current)
            }
            results.append(current)
            previousBranch = branch
            previousPrefixFacts = prefixFacts
        }
        return results
    }

    /// Whether the goal follows from the assumption
    /// conjuncts by the syntactic shapes above.
    func syntacticallyImplies(
        assumptions: [Expr], goal: Expr
    ) -> Bool {
        let (facts, contradictory) = syntacticFacts(
            assumptions: assumptions)
        if contradictory { return true }
        return goalImplied(goal, facts: facts, budget: 64)
    }

    /// `syntacticallyImplies` from precomputed facts.
    func syntacticallyImplies(
        facts: [FormKey: FormInterval],
        contradictory: Bool,
        goal: Expr
    ) -> Bool {
        if contradictory { return true }
        return goalImplied(goal, facts: facts, budget: 64)
    }

    func goalImplied(
        _ goal: Expr,
        facts: [FormKey: FormInterval],
        budget: Int
    ) -> Bool {
        switch goal.kind {
        case .label(_, let body):
            return goalImplied(body, facts: facts, budget: budget)
        case .literal(.bool(let value)):
            return value
        case .binary(.and, let left, let right):
            return goalImplied(left, facts: facts, budget: budget)
                && goalImplied(right, facts: facts, budget: budget)
        case .binary(.or, let left, let right):
            if goalImplied(left, facts: facts, budget: budget)
                || goalImplied(right, facts: facts, budget: budget) {
                return true
            }
            // Case split: under the negation of one
            // disjunct, the other may follow (the ENABLED
            // shape). The budget keeps nested disjunctions
            // from multiplying the splits.
            guard budget > 0 else { return false }
            return goalImplied(
                    right, assuming: left, negated: true,
                    facts: facts, budget: budget - 1)
                || goalImplied(
                    left, assuming: right, negated: true,
                    facts: facts, budget: budget - 1)
        case .binary(.implies, let left, let right):
            return goalImplied(
                right, assuming: left, negated: false,
                facts: facts, budget: budget)
        case .binary(.iff, let left, let right):
            return goalImplied(
                    right, assuming: left, negated: false,
                    facts: facts, budget: budget)
                && goalImplied(
                    left, assuming: right, negated: false,
                    facts: facts, budget: budget)
        case .unary(.not, let inner):
            switch inner.kind {
            case .binary(.and, let left, let right):
                return goalImplied(
                    Expr(
                        .binary(
                            .or,
                            Expr(.unary(.not, left), line: left.line),
                            Expr(.unary(.not, right), line: right.line)),
                        line: goal.line),
                    facts: facts, budget: budget)
            case .binary(.or, let left, let right):
                return goalImplied(
                    Expr(.unary(.not, left), line: left.line),
                    facts: facts, budget: budget)
                    && goalImplied(
                        Expr(.unary(.not, right), line: right.line),
                        facts: facts, budget: budget)
            case .unary(.not, let innermost):
                return goalImplied(
                    innermost, facts: facts, budget: budget)
            default:
                break
            }
            return comparisonImplied(goal, facts: facts)
        case .conditional(let condition, let then, let otherwise):
            // Decide by the condition first: when a side is
            // already decided, the then-and-else check is
            // subsumed by that side's check, so skipping it
            // returns the same answer. Evaluating it first
            // re-evaluated the taken subtree at every level
            // of a nested conditional -- a while-unrolled
            // invariant is 100 levels deep, and the work
            // doubled per level the facts decided.
            if goalImplied(condition, facts: facts, budget: budget) {
                return goalImplied(then, facts: facts, budget: budget)
            }
            let negated = Expr(
                .unary(.not, condition), line: condition.line, column: condition.column)
            if goalImplied(negated, facts: facts, budget: budget) {
                return goalImplied(
                    otherwise, facts: facts, budget: budget)
            }
            return goalImplied(then, facts: facts, budget: budget)
                && goalImplied(otherwise, facts: facts, budget: budget)
        default:
            return comparisonImplied(goal, facts: facts)
        }
    }

    /// The goal under one extra assumption (or its
    /// negation), when that assumption carries interval
    /// facts. An assumption outside the recognised shapes
    /// adds nothing, so this only ever strengthens the
    /// facts by facts that really hold.
    func goalImplied(
        _ goal: Expr,
        assuming assumption: Expr,
        negated: Bool,
        facts: [FormKey: FormInterval],
        budget: Int
    ) -> Bool {
        let extra = negated
            ? Expr(.unary(.not, assumption), line: assumption.line)
            : assumption
        let (extraFacts, contradictory) = syntacticFacts(
            assumptions: [extra])
        if contradictory { return true }
        var merged = facts
        for (key, interval) in extraFacts {
            var combined = merged[key] ?? FormInterval()
            combined.merge(interval)
            if combined.isEmpty { return true }
            merged[key] = combined
        }
        return goalImplied(goal, facts: merged, budget: budget)
    }

    func comparisonImplied(
        _ goal: Expr, facts: [FormKey: FormInterval]
    ) -> Bool {
        guard let fact = comparisonFact(goal) else { return false }
        switch fact {
        case .constant(let holds):
            return holds
        case .interval(let key, let needed):
            guard let have = facts[key] else { return false }
            return have.isWithin(needed)
        }
    }

    /// Whether extracted constraints already contradict
    /// each other on one normalised form (the negated
    /// goal against an assumption conjunct, say), so the
    /// branch is infeasible without elimination. A subset
    /// contradiction is an infeasibility the elimination
    /// would also find; nothing else is pruned, so a
    /// feasible branch reaches the solver untouched and
    /// its witness is the solver's own.
    func constraintsContradictory(
        _ constraints: [LinearConstraint]
    ) -> Bool {
        var facts: [FormKey: FormInterval] = [:]
        for constraint in constraints {
            // coefficients <= rhs, as a difference fact:
            // sum(coeff * var) - rhs <= 0.
            let (constant, overflow) = (0)
                .subtractingReportingOverflow(constraint.rhs)
            guard !overflow,
                  let fact = differenceFact(
                      coefficients: constraint.coefficients,
                      constant: constant, op: .lessOrEqual)
            else { continue }
            switch fact {
            case .constant(let holds):
                if !holds { return true }
            case .interval(let key, let interval):
                var merged = facts[key] ?? FormInterval()
                merged.merge(interval)
                if merged.isEmpty { return true }
                facts[key] = merged
            }
        }
        return false
    }
}

/// Decides `assumptions => goal` by searching for a
/// counterexample state: every disjunctive branch of
/// `assumptions /\ ~goal` becomes linear constraints;
/// infeasibility of every branch is a proof (conjuncts
/// outside the fragment are dropped, which only enlarges the
/// system), and a feasible witness is reported only after
/// exact verification. `extraIntegerNames` are names the
/// proof introduced (`NEW CONSTANT n`, PICK/TAKE binders)
/// treated as integer variables. `hiddenDefinitions`
/// (a proof's `HIDE DEF`) stay folded: they are not
/// unfolded here, however they are reached, so they
/// read as opaque propositions. Proving with a folded
/// definition is sound (it holds for every value the
/// proposition could take); refuting is not, and the
/// caller downgrades a refutation under a narrowed
/// context to unproven.
func proveImplication(
    _ model: AnalyzedModel,
    assumptions: [Expr],
    goal: Expr,
    extraIntegerNames: Set<String> = [],
    smt: SMTBackendOptions? = nil,
    provedOnly: Bool = false,
    hiddenDefinitions: Set<String> = []
) -> ImplicationOutcome {
    let operatorsByName = model.operatorsByName.filter {
        !hiddenDefinitions.contains($0.key)
    }
    // Assumption conjuncts outside the state-predicate
    // fragment -- temporal (`[][Next]_vars` assumed by a
    // SUFFICES ASSUME step), primed, or reading the TLC
    // runtime -- are dropped: proving the goal from the
    // remaining assumptions proves it under all of
    // them, since dropping only enlarges the system.
    // A counterexample under the remaining assumptions
    // does not refute the obligation, though (the
    // dropped conjunct may exclude that state or
    // behavior), so a refutation is downgraded to
    // unproven when anything was dropped. The goal
    // itself must still be a state predicate.
    var droppedAssumption = false
    func assumptionConjuncts(_ expression: Expr) -> [Expr] {
        if case .binary(.and, let left, let right)
            = expression.kind {
            return assumptionConjuncts(left)
                + assumptionConjuncts(right)
        }
        return [expression]
    }
    let expandedAssumptions = assumptions.flatMap {
        assumptionConjuncts(
            expandOperators($0, operators: operatorsByName))
    }.filter { conjunct in
        let usable = firstImpureName(in: conjunct) == nil
            && !containsTemporalOperator(conjunct)
            && !containsPrime(conjunct)
        if !usable { droppedAssumption = true }
        return usable
    }
    let expandedGoal = expandOperators(
        goal, operators: operatorsByName)
    if let impure = firstImpureName(in: expandedGoal) {
        return .unproven(
            reason: "the statement reads the TLC runtime "
                + "('\(impure)'), whose value depends on the "
                + "search, not the state")
    }
    if containsTemporalOperator(expandedGoal) {
        return .unproven(
            reason: "temporal statement: only "
                + "`Spec => []Inv` (by induction) and the "
                + "leads-to/eventually forms (by WF1/variant "
                + "obligations) are discharged; this shape "
                + "is outside the prover fragment")
    }
    if containsPrime(expandedGoal) {
        return .unproven(
            reason: "primed variables outside an "
                + "`Inv /\\ Next => Inv'` step obligation "
                + "are outside the prover fragment")
    }
    // Syntactic fast path: a goal that is already a
    // conjunct of the assumptions, or follows by
    // monotonicity / a disjunctive case split, needs no
    // branch product or elimination.
    if syntacticImplication(
        model: model, assumptions: expandedAssumptions,
        goal: expandedGoal,
        extraIntegerNames: extraIntegerNames)
    {
        return .proved
    }
    // Finite-domain obligations (enum/Bool variables only)
    // are decided exactly by enumeration: enum equality is
    // outside the linear fragment, and there are only
    // finitely many states to check.
    if let finite = finiteImplicationOutcome(
        model, assumptions: expandedAssumptions,
        goal: expandedGoal,
        extraIntegerNames: extraIntegerNames)
    {
        if droppedAssumption, case .refutedState = finite {
            return .unproven(
                reason: "a counterexample state exists "
                    + "under the state-predicate assumptions, "
                    + "but a temporal/primed assumption was "
                    + "dropped, so the obligation is neither "
                    + "proved nor refuted")
        }
        return finite
    }
    var branches: [[Expr]] = [[]]
    for assumption in expandedAssumptions {
        guard let dnfBranches = dnf(assumption, negated: false)
        else {
            return .unproven(
                reason: "an assumption has too many disjunctive "
                    + "branches")
        }
        branches = branches.flatMap { existing in
            dnfBranches.map { existing + $0 }
        }
        if branches.count > 256 {
            return .unproven(
                reason: "the assumptions have too many "
                    + "disjunctive branches")
        }
    }
    guard let negatedBranches = dnf(expandedGoal, negated: true)
    else {
        return .unproven(
            reason: "the negated goal has too many disjunctive "
                + "branches")
    }
    branches = branches.flatMap { existing in
        negatedBranches.map { existing + $0 }
    }
    if branches.count > 256 {
        return .unproven(
            reason: "the obligation has too many disjunctive "
                + "branches")
    }
    var prover = Prover(
        model: model, predicates: [],
        extraIntegerNames: extraIntegerNames, smt: smt,
        provedOnly: provedOnly)
    var unprovenReason: String?
    for branch in branches {
        switch prover.implicationBranch(
            conjuncts: branch,
            assumptions: expandedAssumptions,
            goal: expandedGoal,
            extraIntegerNames: extraIntegerNames)
        {
        case .proved:
            continue
        case .refutedState(let state):
            if droppedAssumption {
                return .unproven(
                    reason: "a counterexample state exists "
                        + "under the state-predicate "
                        + "assumptions, but a temporal/primed "
                        + "assumption was dropped, so the "
                        + "obligation is neither proved nor "
                        + "refuted")
            }
            return .refutedState(state)
        case .unproven(let reason):
            // A provedOnly caller reads nothing but
            // provedness: the remaining branches could
            // only upgrade this to a refutation, so stop.
            if provedOnly {
                return .unproven(reason: reason)
            }
            if unprovenReason == nil {
                unprovenReason = reason
            }
        }
    }
    if let unprovenReason {
        return .unproven(reason: unprovenReason)
    }
    return .proved
}

/// The outcome of a step obligation
/// `assumptions /\ [Next]_vars => goal'`.
enum StepOutcome {
    case proved
    /// A verified step from a state satisfying the
    /// assumptions to one falsifying the goal. The state
    /// need not be reachable.
    case refuted(ProofCounterexample)
    case unproven(reason: String)

    var isProved: Bool {
        if case .proved = self { return true }
        return false
    }
}

/// Discharges `assumptions /\ [Next]_vars => goal'`, the
/// step obligation temporal proof rules decompose into
/// (TemporalProver.swift). `goal` is read in the after
/// state; `bindings` introduces fresh integer names for
/// before-state values the goal compares against (the
/// variant), with the matching equality added to the
/// assumptions. `actions` restricts the step to those
/// actions (a fair action's own step); nil is every action.
/// `includeStuttering` adds the unchanged-state case as a
/// state implication. Same fragment and exact-verification
/// discipline as invariant induction.
func proveStepImplication(
    _ model: AnalyzedModel,
    assumptions: [Expr],
    goal: Expr,
    goalName: String,
    actions: [AnalyzedAction]? = nil,
    instances: [(action: AnalyzedAction, arguments: [Value])]?
        = nil,
    includeStuttering: Bool = true,
    bindings: [(name: String, before: Expr)] = [],
    smt: SMTBackendOptions? = nil,
    provedOnly: Bool = false
) -> StepOutcome {
    let operatorsByName = model.operatorsByName
    var expandedAssumptions = assumptions.map {
        expandOperators($0, operators: operatorsByName)
    }
    let expandedGoal = expandOperators(
        goal, operators: operatorsByName)
    var expandedBindings: [(name: String, before: Expr)] = []
    for binding in bindings {
        let before = expandOperators(
            binding.before, operators: operatorsByName)
        expandedBindings.append((binding.name, before))
        expandedAssumptions.append(Expr(
            .binary(
                .equal, before,
                Expr(.identifier(binding.name), line: before.line)),
            line: before.line))
    }
    for expression in expandedAssumptions + [expandedGoal] {
        if let impure = firstImpureName(in: expression) {
            return .unproven(
                reason: "the obligation reads the TLC runtime "
                    + "('\(impure)')")
        }
        if containsTemporalOperator(expression)
            || containsPrime(expression) {
            return .unproven(
                reason: "the step obligation is not a state "
                    + "predicate pair")
        }
    }
    if includeStuttering {
        // The unchanged step: assumptions => goal in the
        // same state, with each bound name equal to its
        // before expression (the equalities above), so a
        // variant comparison reads `variant <= variant`.
        switch proveImplication(
            model, assumptions: expandedAssumptions,
            goal: expandedGoal,
            extraIntegerNames: Set(bindings.map(\.name)),
            smt: smt, provedOnly: provedOnly)
        {
        case .proved:
            break
        case .refutedState(let state):
            return .refuted(ProofCounterexample(
                obligation: .step(action: "Stuttering"),
                invariant: goalName,
                before: state, after: state))
        case .unproven(let reason):
            return .unproven(
                reason: "the stuttering case: " + reason)
        }
    }
    // A finite-domain model: decide the step obligation by
    // enumerating every before state and its successors.
    if let finite = finiteStepOutcome(
        model, assumptions: expandedAssumptions,
        goal: expandedGoal, goalName: goalName,
        actions: actions, instances: instances,
        bindings: expandedBindings)
    {
        return finite
    }
    var prover = Prover(
        model: model,
        predicates: expandedAssumptions.enumerated().map {
            ProofPredicate(
                name: "assumption \($0.offset)",
                expanded: $0.element)
        },
        extraIntegerNames: Set(bindings.map(\.name)),
        includeInitial: false, smt: smt,
        provedOnly: provedOnly,
        stepGoal: ProofPredicate(
            name: goalName, expanded: expandedGoal),
        stepGoalBindings: expandedBindings)
    return prover.runStep(
        actions: actions ?? model.actions, instances: instances)
}

// MARK: - Finite-domain obligations

/// The finite domain of a variable type, when the type has
/// one exactly (Bool, enum, and optionals of those). Int
/// and String domains in `ValueType.domain` are parameter
/// bounds, not the type, so they do not qualify.
private func exactFiniteDomain(_ type: ValueType?) -> [Value]? {
    switch type {
    case .bool, .enumeration:
        return type?.domain
    case .optional(.bool), .optional(.enumeration):
        return type?.domain
    default:
        return nil
    }
}

/// Every combination of the given variables' finite
/// domains, as full states over the initial values. Nil
/// when a read variable has no exact finite domain, an
/// unknown name is read, or the product is too large.
private func finiteStates(
    _ model: AnalyzedModel,
    reading expressions: [Expr],
    extraIntegerNames: Set<String> = [],
    allVariables: Bool = false,
    boundNames: Set<String> = []
) -> [[Value]]? {
    var read: Set<String> = []
    for expression in expressions {
        read.formUnion(freeIdentifiers(expression))
    }
    let variableNames = Set(model.variables.map(\.name))
    let constantNames = Set(model.constantValues.keys)
    for name in read
    where !variableNames.contains(name)
        && !constantNames.contains(name)
        && !boundNames.contains(name) {
        return nil
    }
    if !read.isDisjoint(with: extraIntegerNames) { return nil }
    var domains: [(index: Int, domain: [Value])] = []
    var combinations = 1
    for (index, variable) in model.variables.enumerated()
    where allVariables || read.contains(variable.name) {
        let domain: [Value]
        if let exact = exactFiniteDomain(
            model.variableTypes[variable.name]) {
            domain = exact
        } else if let literalDomain = literalEqualityDomain(
            of: variable.name, in: expressions) {
            domain = literalDomain
        } else if let boolDomain = boolReadDomain(
            of: variable.name, in: expressions) {
            domain = boolDomain
        } else {
            return nil
        }
        combinations *= domain.count
        if combinations > 8192 { return nil }
        domains.append((index, domain))
    }
    var states: [[Value]] = [model.initialValues]
    if states[0].count != model.variables.count {
        states = [model.variables.map { _ in .int(0) }]
    }
    for (index, domain) in domains {
        states = states.flatMap { state in
            domain.map { value in
                var copy = state
                copy[index] = value
                return copy
            }
        }
    }
    return states
}


/// A finite domain for a variable read only in equality
/// comparisons against literals (the TLA+ string-state
/// shape: `status = "queued"`), in Bool position, or bare
/// in value position (an assignment's `server' = server`):
/// the literals compared against, plus one sentinel
/// standing for every other value. Equality is the only
/// operation that can tell values apart, a bare read only
/// carries the value along, and the sentinel traps in
/// Bool position just as an unlisted non-Bool value
/// would, so the sentinel behaves exactly as any
/// unlisted value would. Nil when the variable is read
/// any other way (arithmetic, membership, a call
/// argument, comparison against a non-literal), where an
/// omitted value could behave differently.
private func literalEqualityDomain(
    of name: String, in expressions: [Expr]
) -> [Value]? {
    enum Context {
        case bool, value, other
    }
    var literals: [Value] = []
    var valid = true
    func isName(_ expression: Expr) -> Bool {
        switch expression.kind {
        case .identifier(let read):
            return read == name
        case .prime(let inner):
            return isName(inner)
        default:
            return false
        }
    }
    func collectBranchLiterals(_ expression: Expr) {
        switch expression.kind {
        case .literal(let value):
            if !literals.contains(value) {
                literals.append(value)
            }
        case .conditional(_, let then, let otherwise):
            collectBranchLiterals(then)
            collectBranchLiterals(otherwise)
        default:
            break
        }
    }
    func walk(
        _ expression: Expr, context: Context, bound: Set<String>
    ) {
        guard valid else { return }
        if isName(expression), !bound.contains(name) {
            if context == .other { valid = false }
            return
        }
        switch expression.kind {
        case .binary(let op, let left, let right)
        where op == .equal || op == .notEqual:
            for (side, other) in [(left, right), (right, left)]
            where isName(side) && !bound.contains(name) {
                // `x # IF x = "up" THEN "down" ELSE "up"`
                // (an enabledness change term): the branch
                // literals join the domain, and an unlisted
                // value behaves as the sentinel through the
                // conditional. `x = x` and `x # x` are
                // decided for every value alike.
                if isName(other) { return }
                if case .conditional = other.kind {
                    collectBranchLiterals(other)
                    walk(other, context: .value, bound: bound)
                    return
                }
                guard case .literal(let value) = other.kind
                else {
                    valid = false
                    return
                }
                if !literals.contains(value) {
                    literals.append(value)
                }
                return
            }
            walk(left, context: .value, bound: bound)
            walk(right, context: .value, bound: bound)
        case .binary(let op, let left, let right)
        where op == .and || op == .or || op == .iff
            || op == .implies:
            walk(left, context: .bool, bound: bound)
            walk(right, context: .bool, bound: bound)
        case .unary(.not, let operand):
            walk(operand, context: .bool, bound: bound)
        case .conditional(let condition, let then, let otherwise):
            walk(condition, context: .bool, bound: bound)
            walk(then, context: context, bound: bound)
            walk(otherwise, context: context, bound: bound)
        case .prime(let inner):
            walk(inner, context: context, bound: bound)
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            for binder in binders {
                walk(binder.domain, context: .other, bound: bound)
            }
            walk(body, context: context, bound: bound.union(
                binders.flatMap(\.boundNames)))
        case .setBuilder(let element, let binders, let predicate):
            for binder in binders {
                walk(binder.domain, context: .other, bound: bound)
            }
            let inner = bound.union(binders.flatMap(\.boundNames))
            walk(element, context: .other, bound: inner)
            if let predicate {
                walk(predicate, context: .bool, bound: inner)
            }
        case .choose(let binder, let body):
            walk(binder.domain, context: .other, bound: bound)
            walk(body, context: context, bound: bound.union(
                binder.boundNames))
        default:
            for child in expressionChildren(of: expression) {
                walk(child, context: .other, bound: bound)
            }
        }
    }
    for expression in expressions {
        walk(expression, context: .value, bound: [])
    }
    guard valid, !literals.isEmpty else { return nil }
    // The sentinel stands for every unlisted value, so it
    // must compare unequal to each literal without
    // trapping: a fresh string for string literals, a
    // fresh integer for integer literals, a fresh case
    // for enum literals, and an untyped model value for
    // Bool literals (which compares unequal to both).
    // Mixed literal kinds have no such sentinel here.
    if literals.allSatisfy({
        if case .string = $0 { return true }
        return false
    }) {
        var sentinel = "\u{1}other"
        while literals.contains(.string(sentinel)) {
            sentinel += "\u{1}"
        }
        return literals + [.string(sentinel)]
    }
    if literals.allSatisfy({
        if case .bool = $0 { return true }
        return false
    }) {
        return literals + [.modelValue("\u{1}other")]
    }
    let intLiterals = literals.compactMap { value -> Int? in
        if case .int(let number) = value { return number }
        return nil
    }
    if intLiterals.count == literals.count,
       let maximum = intLiterals.max(), maximum < Int.max {
        return literals + [.int(maximum + 1)]
    }
    let enumLiterals = literals.compactMap {
        value -> (typeName: String, caseName: String)? in
        if case .enumeration(let typeName, let caseName, _) = value {
            return (typeName, caseName)
        }
        return nil
    }
    if enumLiterals.count == literals.count,
       let typeName = enumLiterals.first?.typeName,
       enumLiterals.allSatisfy({ $0.typeName == typeName }) {
        var sentinel = "\u{1}other"
        while literals.contains(.enumeration(
            typeName: typeName, caseName: sentinel)) {
            sentinel += "\u{1}"
        }
        return literals + [.enumeration(
            typeName: typeName, caseName: sentinel)]
    }
    return nil
}

/// A finite domain for an untyped (TLA+) variable read
/// as a Bool: compared against Bool literals, or standing
/// where a Bool is required (`~isSent`, a connective
/// operand, a conditional's condition), plus bare reads
/// in value position (an assignment's `isSent' = isSent`).
/// The domain is both Bool values and a sentinel model
/// value for every other value: a non-Bool value traps
/// exactly where the sentinel traps and compares unequal
/// to both literals, so enumeration decides the same
/// obligations. Any other read (arithmetic, comparison
/// against a non-Bool literal or another variable,
/// membership, a call argument) rejects the domain,
/// because an omitted value could behave differently
/// from the sentinel there.
private func boolReadDomain(
    of name: String, in expressions: [Expr]
) -> [Value]? {
    enum Context {
        case bool, value, other
    }
    var valid = true
    var evidence = false
    func isName(_ expression: Expr) -> Bool {
        switch expression.kind {
        case .identifier(let read):
            return read == name
        case .prime(let inner):
            return isName(inner)
        default:
            return false
        }
    }
    func walk(
        _ expression: Expr, context: Context, bound: Bool
    ) {
        guard valid else { return }
        if isName(expression), !bound {
            switch context {
            case .bool:
                evidence = true
            case .value:
                break
            case .other:
                valid = false
            }
            return
        }
        switch expression.kind {
        case .unary(.not, let operand):
            walk(operand, context: .bool, bound: bound)
        case .binary(let op, let left, let right)
        where op == .and || op == .or || op == .iff
            || op == .implies:
            walk(left, context: .bool, bound: bound)
            walk(right, context: .bool, bound: bound)
        case .binary(let op, let left, let right)
        where op == .equal || op == .notEqual:
            for (side, other) in [(left, right), (right, left)]
            where isName(side) && !bound {
                guard case .literal(.bool) = other.kind else {
                    valid = false
                    return
                }
                evidence = true
                return
            }
            walk(left, context: .value, bound: bound)
            walk(right, context: .value, bound: bound)
        case .conditional(let condition, let then, let otherwise):
            walk(condition, context: .bool, bound: bound)
            walk(then, context: context, bound: bound)
            walk(otherwise, context: context, bound: bound)
        case .prime(let inner):
            walk(inner, context: context, bound: bound)
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            for binder in binders {
                walk(binder.domain, context: .other, bound: bound)
            }
            walk(
                body, context: context,
                bound: bound || binders.contains {
                    $0.boundNames.contains(name)
                })
        case .setBuilder(let element, let binders, let predicate):
            for binder in binders {
                walk(binder.domain, context: .other, bound: bound)
            }
            let inner = bound || binders.contains {
                $0.boundNames.contains(name)
            }
            walk(element, context: .other, bound: inner)
            if let predicate {
                walk(predicate, context: .bool, bound: inner)
            }
        case .choose(let binder, let body):
            walk(binder.domain, context: .other, bound: bound)
            walk(
                body, context: context,
                bound: bound || binder.boundNames.contains(name))
        default:
            for child in expressionChildren(of: expression) {
                walk(child, context: .other, bound: bound)
            }
        }
    }
    for expression in expressions {
        walk(expression, context: .value, bound: false)
    }
    return valid && evidence
        ? [.bool(true), .bool(false), .modelValue("\u{1}other")]
        : nil
}

/// Evaluates a Bool expression in a state; nil on a trap
/// or a non-Bool value.
private func evaluateBool(
    _ expression: Expr,
    in state: [Value],
    model: AnalyzedModel,
    operators: inout OperatorTable,
    extraBindings: [String: Value] = [:]
) -> Bool? {
    var environment = environment(for: state, model: model)
    for (name, value) in extraBindings {
        environment.set(value, forID: NameInterner.id(for: name))
    }
    do throws(TLAError) {
        let value = try evaluate(
            expression, environment: &environment,
            operators: &operators,
            variables: model.variables.map(\.name))
        guard case .bool(let holds) = value else { return nil }
        return holds
    } catch {
        return nil
    }
}

/// `assumptions => goal` by enumeration, when every
/// variable read has an exact finite domain. Nil (fall
/// through to the linear fragment) on a trap.
private func finiteImplicationOutcome(
    _ model: AnalyzedModel,
    assumptions: [Expr],
    goal: Expr,
    extraIntegerNames: Set<String>
) -> ImplicationOutcome? {
    guard let states = finiteStates(
        model, reading: assumptions + [goal],
        extraIntegerNames: extraIntegerNames)
    else { return nil }
    var operators = model.operatorTable
    for state in states {
        var assumptionsHold = true
        for assumption in assumptions {
            guard let holds = evaluateBool(
                assumption, in: state, model: model,
                operators: &operators)
            else { return nil }
            if !holds {
                assumptionsHold = false
                break
            }
        }
        guard assumptionsHold else { continue }
        guard let goalHolds = evaluateBool(
            goal, in: state, model: model, operators: &operators)
        else { return nil }
        if !goalHolds {
            return .refutedState(
                zip(model.variables, state).map {
                    VariableValue(name: $0.name, value: $1)
                })
        }
    }
    return .proved
}

/// The step obligation by enumeration, when every variable
/// has an exact finite domain. Nil on a trap or an impure
/// action, falling through to the linear fragment.
private func finiteStepOutcome(
    _ model: AnalyzedModel,
    assumptions: [Expr],
    goal: Expr,
    goalName: String,
    actions: [AnalyzedAction]?,
    instances: [(action: AnalyzedAction, arguments: [Value])]?,
    bindings: [(name: String, before: Expr)]
) -> StepOutcome? {
    let relevantActions = instances?.map(\.action)
        ?? actions ?? model.actions
    for action in relevantActions {
        for path in action.paths {
            let expressions = path.guards + path.primeConstraints
                + path.assignments.map(\.value)
            if expressions.contains(where: {
                firstImpureName(in: $0) != nil
            }) {
                return nil
            }
        }
    }
    var reading = assumptions + [goal] + bindings.map(\.before)
    var boundNames: Set<String> = []
    for action in relevantActions {
        boundNames.formUnion(action.parameters.map(\.name))
        for path in action.paths {
            reading += path.guards + path.primeConstraints
            reading += path.assignments.map(\.value)
        }
    }
    guard let states = finiteStates(
        model, reading: reading,
        allVariables: true, boundNames: boundNames)
    else { return nil }
    var operators = model.operatorTable
    let variableNames = model.variables.map(\.name)
    let variableIndexByName = Dictionary(
        uniqueKeysWithValues: model.variables.enumerated().map {
            ($0.element.name, $0.offset)
        })
    for before in states {
        var assumptionsHold = true
        for assumption in assumptions {
            guard let holds = evaluateBool(
                assumption, in: before, model: model,
                operators: &operators)
            else { return nil }
            if !holds {
                assumptionsHold = false
                break
            }
        }
        guard assumptionsHold else { continue }
        var bindingValues: [String: Value] = [:]
        for binding in bindings {
            var bindingEnvironment = environment(
                for: before, model: model)
            do throws(TLAError) {
                bindingValues[binding.name] = try evaluate(
                    binding.before,
                    environment: &bindingEnvironment,
                    operators: &operators,
                    variables: variableNames)
            } catch {
                return nil
            }
        }
        let work: [(AnalyzedAction, [[Value]])]
        if let instances {
            work = instances.map { ($0.action, [$0.arguments]) }
        } else {
            work = relevantActions.map {
                ($0, argumentCombinations($0.parameters))
            }
        }
        for (action, combinations) in work {
            var expansionEnvironment = environment(
                for: before, model: model)
            let results = successors(
                of: before, action: action, model: model,
                combinations: combinations,
                environment: &expansionEnvironment,
                operators: &operators,
                variableIndexByName: variableIndexByName,
                variableNames: variableNames)
            for result in results {
                if result.crash != nil { return nil }
                guard let after = result.state else { continue }
                guard let goalHolds = evaluateBool(
                    goal, in: after, model: model,
                    operators: &operators,
                    extraBindings: bindingValues)
                else { return nil }
                if !goalHolds {
                    return .refuted(ProofCounterexample(
                        obligation: .step(
                            action: action.callDescription(
                                arguments: combinations[
                                    result.combination])),
                        invariant: goalName,
                        before: zip(model.variables, before).map {
                            VariableValue(name: $0.name, value: $1)
                        },
                        after: zip(model.variables, after).map {
                            VariableValue(name: $0.name, value: $1)
                        }))
                }
            }
        }
    }
    return .proved
}

/// Whether an expression contains a temporal operator
/// (`[]`, `<>`, `~>`, `[A]_vars`, `<<A>>_vars`, fairness).
func containsTemporalOperator(_ expression: Expr) -> Bool {
    switch expression.kind {
    case .always, .eventually, .leadsTo, .actionBox,
         .actionDiamond, .fairness:
        return true
    default:
        return expressionChildren(of: expression).contains {
            containsTemporalOperator($0)
        }
    }
}

/// Whether an expression reads a primed variable.
func containsPrime(_ expression: Expr) -> Bool {
    if case .prime = expression.kind { return true }
    return expressionChildren(of: expression).contains {
        containsPrime($0)
    }
}

private struct Prover {
    let model: AnalyzedModel
    let predicates: [ProofPredicate]
    var operators: OperatorTable
    let variableNames: [String]
    let variableIndexByName: [String: Int]
    var undecided: (reason: String, obligation: String?)?
    /// Branch combinations left in this proof's work
    /// budget. The step search multiplies invariant
    /// branches by guard branches by negated branches by
    /// paths; a while-unrolled model reaches millions of
    /// combinations, each carrying a hundred conjuncts of
    /// preparation, so past the budget the search stops
    /// and reports undecided with the budget as the
    /// reason instead of running until killed. A
    /// refutation found before the budget runs out still
    /// stands.
    static let workBudget = 100_000
    var remainingWork = workBudget
    var workBudgetExceeded = false
    /// Proof-introduced names (`NEW CONSTANT n`, PICK/TAKE
    /// binders) treated as integer variables by the linear
    /// fragment, for THEOREM/PROOF obligations.
    let extraIntegerNames: Set<String>
    /// Whether `run` discharges the initial obligation too;
    /// a proof step `Inv /\ Next => Inv'` needs only the step.
    let includeInitial: Bool
    /// The SMT backend fallback for branches the linear
    /// fragment cannot decide, when configured.
    let smt: SMTBackendOptions?
    /// The caller reads only whether the obligation
    /// proved (the temporal search, lemma suggestions).
    /// Once a branch or action is undecided the outcome
    /// cannot become proved, and the remaining search --
    /// which could only upgrade unproven to refuted --
    /// is skipped. A refutation found before any
    /// undecided branch is still returned as one.
    let provedOnly: Bool
    /// A step goal distinct from the before predicates, for
    /// temporal proof obligations (`proveStepImplication`):
    /// the before predicates are the assumptions, and this
    /// predicate -- read in the after state -- is what every
    /// step must reach. Nil is invariant preservation: every
    /// predicate must hold again after the step.
    let stepGoal: ProofPredicate?
    /// Fresh integer names bound to a before-state expression
    /// (`__variantBefore` bound to the variant), so a step
    /// goal can compare an after-state reading against the
    /// before value. The matching assumption
    /// (`variant = __variantBefore`) holds by construction
    /// and is skipped when a witness is verified exactly;
    /// the goal is then evaluated with the name bound to the
    /// expression's before-state value.
    let stepGoalBindings: [(name: String, before: Expr)]
    /// Constraint extraction by conjunct, and the DNF
    /// branches of the before predicates: both are pure
    /// functions of this prover's fixed model and
    /// predicates, and the branch loops ask for them once
    /// per action, path, and branch combination.
    var constraintExtractionCache: [Expr: [(
        constraints: [LinearConstraint],
        variables: [String: ProofVariable]
    )]] = [:]
    var invariantBranchCache: (
        branches: [[Expr]],
        facts: [(
            facts: [FormKey: FormInterval], contradictory: Bool
        )],
        failure: String?
    )?
    /// Comparison facts by expression: the unrolled
    /// branches repeat the same condition conjuncts
    /// (`count - 1 > 0` in every deeper branch, every
    /// path, every action), and each fact's linear form
    /// is rebuilt from scratch without this. A reference
    /// box because the syntactic fast path reads facts
    /// through non-mutating calls; the model and extra
    /// integer names a fact depends on are fixed for this
    /// prover, and copies share both.
    final class ComparisonFactCache {
        var facts: [ComparisonFactKey: ComparisonFact?] = [:]
        var identifierReadings: [String: IdentifierReading] = [:]
    }
    /// How an identifier reads in the linear fragment: a
    /// constant's value, an integer variable, or neither.
    /// Cached because a sum leaf mentions the same
    /// variable a hundred times and each reading otherwise
    /// hashes the name through three dictionaries.
    enum IdentifierReading {
        case constant(Int)
        case integerVariable
        case other
    }
    func identifierReading(_ name: String) -> IdentifierReading {
        if let cached =
            comparisonFactCache.identifierReadings[name] {
            return cached
        }
        let reading: IdentifierReading
        if let constant = model.constantValues[name] {
            if case .int(let value) = constant {
                reading = .constant(value)
            } else {
                reading = .other
            }
        } else if variableIndexByName[name] != nil
                    && isIntegerVariable(name)
                    || extraIntegerNames.contains(name) {
            reading = .integerVariable
        } else {
            reading = .other
        }
        comparisonFactCache.identifierReadings[name] = reading
        return reading
    }
    struct ComparisonFactKey: Hashable {
        let expression: Expr
        let negated: Bool
    }
    let comparisonFactCache = ComparisonFactCache()

    mutating func extractedConstraints(
        _ leaf: Expr
    ) -> [(
        constraints: [LinearConstraint],
        variables: [String: ProofVariable]
    )] {
        if let cached = constraintExtractionCache[leaf] {
            return cached
        }
        let extracted = extractConstraints(leaf)
        constraintExtractionCache[leaf] = extracted
        return extracted
    }

    init(
        model: AnalyzedModel, predicates: [ProofPredicate],
        extraIntegerNames: Set<String> = [],
        includeInitial: Bool = true,
        smt: SMTBackendOptions? = nil,
        provedOnly: Bool = false,
        stepGoal: ProofPredicate? = nil,
        stepGoalBindings: [(name: String, before: Expr)] = []
    ) {
        self.model = model
        self.predicates = predicates
        self.extraIntegerNames = extraIntegerNames
        self.includeInitial = includeInitial
        self.smt = smt
        self.provedOnly = provedOnly
        self.stepGoal = stepGoal
        self.stepGoalBindings = stepGoalBindings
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
        for initial in includeInitial ? model.initialStates : [] {
            switch evaluatePredicates(in: initial) {
            case .holds:
                continue
            case .fails(let name):
                if provedOnly {
                    return .undecided(
                        reason: "invariant '\(name)' fails in "
                            + "an initial state",
                        obligation: "Init")
                }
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
            if provedOnly || workBudgetExceeded,
               let undecided {
                return .undecided(
                    reason: undecided.reason,
                    obligation: undecided.obligation)
            }
        }
        if let undecided {
            return .undecided(
                reason: undecided.reason,
                obligation: undecided.obligation)
        }
        return .proved(
            invariants: predicates.map(\.name),
            obligations: (includeInitial ? 1 : 0) + model.actions.count)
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
        in state: [Value],
        extraBindings: [String: Value] = [:],
        skipBoundAssumptions: Bool = false
    ) -> PredicateOutcome {
        evaluatePredicateList(
            predicates, in: state,
            extraBindings: extraBindings,
            skipBoundAssumptions: skipBoundAssumptions)
    }

    mutating func evaluatePredicateList(
        _ list: [ProofPredicate],
        in state: [Value],
        extraBindings: [String: Value] = [:],
        skipBoundAssumptions: Bool = false
    ) -> PredicateOutcome {
        var environment = environment(for: state, model: model)
        for (name, value) in extraBindings {
            environment.set(value, forID: NameInterner.id(for: name))
        }
        let boundNames = Set(stepGoalBindings.map(\.name))
        for predicate in list {
            if skipBoundAssumptions,
               !freeIdentifiers(predicate.expanded)
                .isDisjoint(with: boundNames) {
                continue
            }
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

    /// The step half of a temporal obligation: every step of
    /// the given actions from a state satisfying the before
    /// predicates reaches a state satisfying `stepGoal`.
    /// Stuttering is the caller's obligation (a state
    /// implication), since `[Next]_vars` includes it.
    mutating func runStep(
        actions: [AnalyzedAction],
        instances: [(action: AnalyzedAction, arguments: [Value])]?
            = nil
    ) -> StepOutcome {
        if let impure = impureNameInRelevantExpressions() {
            return .unproven(
                reason: "the model reads the TLC runtime "
                    + "('\(impure)'), whose value depends on the "
                    + "search, not the state")
        }
        if let instances {
            for instance in instances {
                if let counterexample = stepCounterexample(
                    for: instance.action,
                    onlyArguments: [instance.arguments])
                {
                    return .refuted(counterexample)
                }
                if provedOnly || workBudgetExceeded,
                   let undecided {
                    return .unproven(reason: undecided.reason)
                }
            }
        } else {
            for action in actions {
                if let counterexample = stepCounterexample(
                    for: action)
                {
                    return .refuted(counterexample)
                }
                if provedOnly || workBudgetExceeded,
                   let undecided {
                    return .unproven(reason: undecided.reason)
                }
            }
        }
        if let undecided {
            return .unproven(reason: undecided.reason)
        }
        return .proved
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

func firstImpureName(in expression: Expr) -> String? {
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
func freeIdentifiers(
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
    case .allSatisfy(let base, let predicate):
        return freeIdentifiers(base, bound: bound)
            .union(freeIdentifiers(
                predicate, bound: bound.union(["$0"])))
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
func substituting(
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
        case .enumCase(let typeName, let caseName, let arguments):
            var newArguments: [CallArgument] = []
            for argument in arguments {
                guard let value = rebuild(argument.value, bound)
                else { return nil }
                newArguments.append(
                    CallArgument(label: argument.label, value: value))
            }
            return Expr(
                .enumCase(
                    typeName: typeName, caseName: caseName,
                    arguments: newArguments),
                line: expr.line, column: expr.column)
        case .enumPayload(let base, let caseName, let index):
            return rebuild(base, bound).map {
                Expr(
                    .enumPayload(base: $0, caseName: caseName, index: index),
                    line: expr.line, column: expr.column)
            }
        case .enumCaseMatch(let subject, let typeName, let caseName):
            return rebuild(subject, bound).map {
                Expr(
                    .enumCaseMatch(
                        subject: $0, typeName: typeName, caseName: caseName),
                    line: expr.line, column: expr.column)
            }
        case .unary(let op, let inner):
            return rebuild(inner, bound).map {
                Expr(.unary(op, $0), line: expr.line, column: expr.column)
            }
        case .unwrap(let inner):
            return rebuild(inner, bound).map {
                Expr(.unwrap($0), line: expr.line, column: expr.column)
            }
        case .tail(let inner):
            return rebuild(inner, bound).map {
                Expr(.tail(base: $0), line: expr.line, column: expr.column)
            }
        case .prime(let inner):
            return rebuild(inner, bound).map {
                Expr(.prime($0), line: expr.line, column: expr.column)
            }
        case .unchanged(let inner):
            return rebuild(inner, bound).map {
                Expr(.unchanged($0), line: expr.line, column: expr.column)
            }
        case .always(let inner):
            return rebuild(inner, bound).map {
                Expr(.always($0), line: expr.line, column: expr.column)
            }
        case .eventually(let inner):
            return rebuild(inner, bound).map {
                Expr(.eventually($0), line: expr.line, column: expr.column)
            }
        case .enabled(let inner):
            return rebuild(inner, bound).map {
                Expr(.enabled($0), line: expr.line, column: expr.column)
            }
        case .binary(let op, let left, let right):
            guard let newLeft = rebuild(left, bound),
                  let newRight = rebuild(right, bound)
            else { return nil }
            return Expr(.binary(op, newLeft, newRight), line: expr.line, column: expr.column)
        case .coalesce(let left, let right):
            guard let newLeft = rebuild(left, bound),
                  let newRight = rebuild(right, bound)
            else { return nil }
            return Expr(.coalesce(newLeft, newRight), line: expr.line, column: expr.column)
        case .leadsTo(let left, let right):
            guard let newLeft = rebuild(left, bound),
                  let newRight = rebuild(right, bound)
            else { return nil }
            return Expr(.leadsTo(newLeft, newRight), line: expr.line, column: expr.column)
        case .conditional(let condition, let thenExpr, let elseExpr):
            guard let newCondition = rebuild(condition, bound),
                  let newThen = rebuild(thenExpr, bound),
                  let newElse = rebuild(elseExpr, bound)
            else { return nil }
            return Expr(
                .conditional(
                    condition: newCondition, then: newThen,
                    else: newElse),
                line: expr.line, column: expr.column)
        case .dictionaryLiteral(let entries):
            var newEntries: [DictionaryLiteralEntry] = []
            for entry in entries {
                guard let key = rebuild(entry.key, bound),
                      let value = rebuild(entry.value, bound)
                else { return nil }
                newEntries.append(DictionaryLiteralEntry(
                    key: key, value: value))
            }
            return Expr(.dictionaryLiteral(newEntries), line: expr.line, column: expr.column)
        case .arrayLiteral(let elements):
            guard let new = rebuildAll(elements, bound) else {
                return nil
            }
            return Expr(.arrayLiteral(new), line: expr.line, column: expr.column)
        case .setLiteral(let elements):
            guard let new = rebuildAll(elements, bound) else {
                return nil
            }
            return Expr(.setLiteral(new), line: expr.line, column: expr.column)
        case .tupleLiteral(let elements):
            var newElements: [CallArgument] = []
            for element in elements {
                guard let value = rebuild(element.value, bound)
                else { return nil }
                newElements.append(
                    CallArgument(label: element.label, value: value))
            }
            return Expr(.tupleLiteral(newElements), line: expr.line, column: expr.column)
        case .index(let base, let key):
            guard let newBase = rebuild(base, bound),
                  let newKey = rebuild(key, bound)
            else { return nil }
            return Expr(
                .index(base: newBase, key: newKey), line: expr.line, column: expr.column)
        case .tlaIndex(let base, let key):
            guard let newBase = rebuild(base, bound),
                  let newKey = rebuild(key, bound)
            else { return nil }
            return Expr(
                .tlaIndex(base: newBase, key: newKey), line: expr.line, column: expr.column)
        case .dictionaryUpdate(let base, let key, let value):
            guard let newBase = rebuild(base, bound),
                  let newKey = rebuild(key, bound),
                  let newValue = rebuild(value, bound)
            else { return nil }
            return Expr(
                .dictionaryUpdate(
                    base: newBase, key: newKey, value: newValue),
                line: expr.line, column: expr.column)
        case .arrayUpdate(let base, let key, let value):
            guard let newBase = rebuild(base, bound),
                  let newKey = rebuild(key, bound),
                  let newValue = rebuild(value, bound)
            else { return nil }
            return Expr(
                .arrayUpdate(
                    base: newBase, index: newKey, value: newValue),
                line: expr.line, column: expr.column)
        case .append(let base, let element):
            guard let newBase = rebuild(base, bound),
                  let newElement = rebuild(element, bound)
            else { return nil }
            return Expr(
                .append(base: newBase, element: newElement),
                line: expr.line, column: expr.column)
        case .setInsert(let base, let element):
            guard let newBase = rebuild(base, bound),
                  let newElement = rebuild(element, bound)
            else { return nil }
            return Expr(
                .setInsert(base: newBase, element: newElement),
                line: expr.line, column: expr.column)
        case .setRemove(let base, let element):
            guard let newBase = rebuild(base, bound),
                  let newElement = rebuild(element, bound)
            else { return nil }
            return Expr(
                .setRemove(base: newBase, element: newElement),
                line: expr.line, column: expr.column)
        case .member(let base, let name):
            return rebuild(base, bound).map {
                Expr(.member(base: $0, name: name), line: expr.line, column: expr.column)
            }
        case .call(let base, let method, let arguments):
            guard let newBase = rebuild(base, bound),
                  let newArguments = rebuildAll(arguments, bound)
            else { return nil }
            return Expr(
                .call(base: newBase, method: method,
                      arguments: newArguments),
                line: expr.line, column: expr.column)
        case .allSatisfy(let base, let predicate):
            guard let newBase = rebuild(base, bound),
                  let newPredicate = rebuildBound(
                      predicate, bound, adding: ["$0"])
            else { return nil }
            return Expr(
                .allSatisfy(
                    base: newBase, predicate: newPredicate),
                line: expr.line, column: expr.column)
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
                line: expr.line, column: expr.column)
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
                line: expr.line, column: expr.column)
        case .functionConstructor(let binders, let body):
            guard let newBinders = rebuildBinders(binders, bound),
                  let newBody = rebuildBound(
                      body, bound,
                      adding: binders.flatMap(\.boundNames))
            else { return nil }
            return Expr(
                .functionConstructor(binders: newBinders, body: newBody),
                line: expr.line, column: expr.column)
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
                line: expr.line, column: expr.column)
        case .functionSet(let domain, let codomain):
            guard let newDomain = rebuild(domain, bound),
                  let newCodomain = rebuild(codomain, bound)
            else { return nil }
            return Expr(
                .functionSet(domain: newDomain, codomain: newCodomain),
                line: expr.line, column: expr.column)
        case .recordSet(let fields):
            var newFields: [TLARecordField] = []
            for field in fields {
                guard let domain = rebuild(field.domain, bound)
                else { return nil }
                newFields.append(TLARecordField(
                    name: field.name, domain: domain))
            }
            return Expr(.recordSet(fields: newFields), line: expr.line, column: expr.column)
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
                line: expr.line, column: expr.column)
        case .choose(let binder, let body):
            guard let newBinders = rebuildBinders([binder], bound),
                  let newBody = rebuildBound(
                      body, bound, adding: binder.boundNames)
            else { return nil }
            return Expr(
                .choose(binder: newBinders[0], body: newBody),
                line: expr.line, column: expr.column)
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
                line: expr.line, column: expr.column)
        case .actionBox(let body, let subscriptExpression, let isAlways):
            guard let newBody = rebuild(body, bound),
                  let newSubscript = rebuild(subscriptExpression, bound)
            else { return nil }
            return Expr(
                .actionBox(
                    body: newBody, subscript: newSubscript,
                    isAlways: isAlways),
                line: expr.line, column: expr.column)
        case .actionDiamond(let body, let subscriptExpression):
            guard let newBody = rebuild(body, bound),
                  let newSubscript = rebuild(subscriptExpression, bound)
            else { return nil }
            return Expr(
                .actionDiamond(body: newBody, subscript: newSubscript),
                line: expr.line, column: expr.column)
        case .fairness(let isStrong, let subscriptExpression, let action):
            guard let newSubscript = rebuild(subscriptExpression, bound),
                  let newAction = rebuild(action, bound)
            else { return nil }
            return Expr(
                .fairness(
                    isStrong: isStrong, subscript: newSubscript,
                    action: newAction),
                line: expr.line, column: expr.column)
        case .lambda(let parameters, let body):
            guard let newBody = rebuildBound(
                body, bound, adding: parameters)
            else { return nil }
            return Expr(
                .lambda(parameters: parameters, body: newBody),
                line: expr.line, column: expr.column)
        case .label(let name, let body):
            return rebuild(body, bound).map {
                Expr(.label(name: name, body: $0), line: expr.line, column: expr.column)
            }
        case .subexpression(let base, let selector):
            return rebuild(base, bound).map {
                Expr(
                    .subexpression(base: $0, selector: selector),
                    line: expr.line, column: expr.column)
            }
        case .subexpressionApply(let base, let arguments):
            guard let newBase = rebuild(base, bound),
                  let newArguments = rebuildAll(arguments, bound)
            else { return nil }
            return Expr(
                .subexpressionApply(
                    base: newBase, arguments: newArguments),
                line: expr.line, column: expr.column)
        case .actionCompose(let left, let right):
            guard let newLeft = rebuild(left, bound),
                  let newRight = rebuild(right, bound)
            else { return nil }
            return Expr(
                .actionCompose(left: newLeft, right: newRight),
                line: expr.line, column: expr.column)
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
func expandOperators(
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
                line: expression.line, column: expression.column)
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
                line: expression.line, column: expression.column)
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
        return Expr(.unary(op, expand(inner)), line: expression.line, column: expression.column)
    case .binary(let op, let left, let right):
        return Expr(
            .binary(op, expand(left), expand(right)),
            line: expression.line, column: expression.column)
    case .conditional(let condition, let thenExpr, let elseExpr):
        return Expr(
            .conditional(
                condition: expand(condition), then: expand(thenExpr),
                else: expand(elseExpr)),
            line: expression.line, column: expression.column)
    case .index(let base, let key):
        let expandedBase = expand(base)
        // A field read of a record literal -- a record
        // view's operator expanded, then `view["open"]` --
        // is the field's expression itself. Projecting it
        // here keeps the Bool fields inside the fragment
        // too, not only the linear ones the entry form
        // projects.
        if case .dictionaryLiteral(let entries) = expandedBase.kind,
           case .literal(let keyValue) = key.kind {
            for entry in entries
            where entry.key.kind == .literal(keyValue) {
                return expand(entry.value)
            }
        }
        return Expr(
            .index(base: expandedBase, key: expand(key)),
            line: expression.line, column: expression.column)
    case .tlaIndex(let base, let key):
        return Expr(
            .tlaIndex(base: expand(base), key: expand(key)),
            line: expression.line, column: expression.column)
    case .dictionaryUpdate(let base, let key, let value):
        return Expr(
            .dictionaryUpdate(
                base: expand(base), key: expand(key),
                value: expand(value)),
            line: expression.line, column: expression.column)
    case .member(let base, let name):
        let expandedBase = expand(base)
        // `view.count` / `view.open` after the view
        // operator expands: the field's expression. A
        // member the literal has no field for (a
        // collection's `count`) keeps its shape.
        if case .dictionaryLiteral(let entries) = expandedBase.kind {
            for entry in entries
            where entry.key.kind == .literal(.string(name)) {
                return expand(entry.value)
            }
        }
        return Expr(
            .member(base: expandedBase, name: name),
            line: expression.line, column: expression.column)
    case .call(let base, let method, let arguments):
        return Expr(
            .call(
                base: expand(base), method: method,
                arguments: arguments.map(expand)),
            line: expression.line, column: expression.column)
    case .coalesce(let left, let right):
        return Expr(
            .coalesce(expand(left), expand(right)),
            line: expression.line, column: expression.column)
    case .unwrap(let inner):
        return Expr(.unwrap(expand(inner)), line: expression.line, column: expression.column)
    case .prime(let inner):
        return Expr(.prime(expand(inner)), line: expression.line, column: expression.column)
    case .label(let name, let body):
        return Expr(
            .label(name: name, body: expand(body)),
            line: expression.line, column: expression.column)
    case .quantified(let isUniversal, let binders, let body):
        return Expr(
            .quantified(
                isUniversal: isUniversal, binders: binders,
                body: expand(body)),
            line: expression.line, column: expression.column)
    default:
        return expression
    }
}

/// Disjunctive normal form: branches of conjuncts, with
/// negation pushed to the leaves. Nil when the branch cap is
/// exceeded. Branches are built under a shared prefix: a
/// while-unrolled invariant is a conditional nested a
/// hundred deep, and prepending each level's condition to
/// every branch below it copied the branches at every
/// level (cubic in the depth). Carrying the prefix down
/// and materialising it once per leaf branch is quadratic,
/// with the same branches in the same order and the same
/// cap failures.
private func dnf(_ expression: Expr, negated: Bool) -> [[Expr]]? {
    dnf(expression, negated: negated, prefix: [])
}

private func dnf(
    _ expression: Expr, negated: Bool, prefix: [Expr]
) -> [[Expr]]? {
    let branchCap = 256
    // The cross product of two relative branch sets under
    // the prefix, or nil past the cap.
    func cross(
        _ left: [[Expr]], _ right: [[Expr]]
    ) -> [[Expr]]? {
        guard left.count * right.count <= branchCap
        else { return nil }
        return left.flatMap { l in
            right.map { prefix + l + $0 }
        }
    }
    switch expression.kind {
    case .label(_, let body):
        return dnf(body, negated: negated, prefix: prefix)
    case .unary(.not, let inner):
        return dnf(inner, negated: !negated, prefix: prefix)
    case .binary(.and, let left, let right):
        if negated {
            guard let l = dnf(
                    left, negated: true, prefix: prefix),
                  let r = dnf(
                    right, negated: true, prefix: prefix),
                  l.count + r.count <= branchCap
            else { return nil }
            return l + r
        }
        guard let l = dnf(left, negated: false, prefix: []),
              let r = dnf(right, negated: false, prefix: [])
        else { return nil }
        return cross(l, r)
    case .binary(.or, let left, let right):
        if negated {
            guard let l = dnf(left, negated: true, prefix: []),
                  let r = dnf(right, negated: true, prefix: [])
            else { return nil }
            return cross(l, r)
        }
        guard let l = dnf(
                left, negated: false, prefix: prefix),
              let r = dnf(
                right, negated: false, prefix: prefix),
              l.count + r.count <= branchCap
        else { return nil }
        return l + r
    case .binary(.implies, let left, let right):
        if negated {
            guard let l = dnf(left, negated: false, prefix: []),
                  let r = dnf(right, negated: true, prefix: [])
            else { return nil }
            return cross(l, r)
        }
        guard let l = dnf(
                left, negated: true, prefix: prefix),
              let r = dnf(
                right, negated: false, prefix: prefix),
              l.count + r.count <= branchCap
        else { return nil }
        return l + r
    case .binary(.iff, let left, let right):
        let first = negated
            ? (dnf(left, negated: false, prefix: []),
               dnf(right, negated: true, prefix: []))
            : (dnf(left, negated: false, prefix: []),
               dnf(right, negated: false, prefix: []))
        let second = negated
            ? (dnf(left, negated: true, prefix: []),
               dnf(right, negated: false, prefix: []))
            : (dnf(left, negated: true, prefix: []),
               dnf(right, negated: true, prefix: []))
        guard let a = first.0, let b = first.1,
              let c = second.0, let d = second.1,
              let ab = cross(a, b), let cd = cross(c, d),
              ab.count + cd.count <= branchCap
        else { return nil }
        return ab + cd
    case .conditional(let condition, let thenExpr, let elseExpr):
        guard let c = dnf(condition, negated: false, prefix: []),
              let notC = dnf(condition, negated: true, prefix: [])
        else { return nil }
        // A single condition branch rides down as prefix;
        // several combine with the relative branches, as
        // before, with the cap checked before combining.
        let first: [[Expr]]?
        if c.count == 1 {
            first = dnf(
                thenExpr, negated: negated, prefix: prefix + c[0])
        } else if let thenBranches = dnf(
            thenExpr, negated: negated, prefix: []) {
            first = cross(c, thenBranches)
        } else {
            first = nil
        }
        let second: [[Expr]]?
        if notC.count == 1 {
            second = dnf(
                elseExpr, negated: negated,
                prefix: prefix + notC[0])
        } else if let elseBranches = dnf(
            elseExpr, negated: negated, prefix: []) {
            second = cross(notC, elseBranches)
        } else {
            second = nil
        }
        guard let first, let second,
              first.count + second.count <= branchCap
        else { return nil }
        return first + second
    default:
        let leaf = negated
            ? Expr(.unary(.not, expression), line: expression.line, column: expression.column)
            : expression
        return [prefix + [leaf]]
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
        // One pass for the zero check and the coefficient
        // gcd; the common already-normalised constraint
        // allocates nothing. A gcd of 1 cannot divide, so
        // the rest of the pass only looks for zeroes. An
        // `Int.min` coefficient has no representable
        // magnitude; it is left undivided (the magnitude
        // cap decides generated constraints carrying one).
        var coefficientGCD = 0
        var hasZero = false
        for coefficient in coefficients.values {
            if coefficient == 0 {
                hasZero = true
            } else if coefficient == Int.min {
                coefficientGCD = 1
            } else if coefficientGCD != 1 {
                coefficientGCD = gcd(
                    coefficientGCD, abs(coefficient))
            }
        }
        normalize(gcd: coefficientGCD, hasZero: hasZero)
    }

    /// `normalize` with the scan already done.
    mutating func normalize(gcd coefficientGCD: Int, hasZero: Bool) {
        if hasZero {
            coefficients = coefficients.filter { $0.value != 0 }
        }
        // Only divide when it is exact for every term;
        // rhs may not share the coefficients' gcd.
        if coefficientGCD > 1, rhs % coefficientGCD == 0 {
            coefficients = coefficients.mapValues {
                $0 / coefficientGCD
            }
            rhs /= coefficientGCD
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
    // Directly, not by negating the numerator: an
    // `Int.min` numerator has no negation.
    let quotient = numerator / denominator
    if numerator % denominator != 0,
       (numerator < 0) == (denominator < 0) {
        return quotient + 1
    }
    return quotient
}

private enum LinearSolution {
    case infeasible
    case witness([String: Int])
    /// Rationally feasible but no integer witness was found,
    /// or elimination blew past its caps.
    case undecided(String)
}

/// One term of an indexed linear constraint: a variable
/// by its index in the solver's name table, not by name.
/// Elimination over string-keyed coefficient dictionaries
/// hashes every name on every round (occurrence counts,
/// the partition lookup, each combined coefficient); the
/// indexed form hashes each name once, on entry, and the
/// rounds are array scans and merges.
private struct IndexedTerm: Hashable {
    var variable: Int
    var coefficient: Int
}

/// `sum(coeff * var) <= rhs` over indexed variables,
/// terms sorted by variable, no zero coefficients.
private struct IndexedConstraint {
    var terms: [IndexedTerm]
    var rhs: Int

    /// Divides through by the gcd, as
    /// `LinearConstraint.normalize` does: only when exact
    /// for every term, rhs included.
    mutating func normalize() {
        var coefficientGCD = 0
        var hasZero = false
        for term in terms {
            if term.coefficient == 0 {
                hasZero = true
            } else if term.coefficient == Int.min {
                coefficientGCD = 1
            } else if coefficientGCD != 1 {
                coefficientGCD = gcd(
                    coefficientGCD, abs(term.coefficient))
            }
        }
        normalize(gcd: coefficientGCD, hasZero: hasZero)
    }

    mutating func normalize(gcd coefficientGCD: Int, hasZero: Bool) {
        if hasZero {
            terms = terms.filter { $0.coefficient != 0 }
        }
        if coefficientGCD > 1, rhs % coefficientGCD == 0 {
            for index in terms.indices {
                terms[index].coefficient /= coefficientGCD
            }
            rhs /= coefficientGCD
        }
    }

    /// The coefficient of `variable`, or 0 when absent.
    /// Terms are sorted, so the scan stops at the first
    /// larger variable; term lists are short enough that
    /// this beats binary search (measured).
    func coefficient(of variable: Int) -> Int {
        for term in terms {
            if term.variable == variable {
                return term.coefficient
            }
            if term.variable > variable { break }
        }
        return 0
    }
}

/// Fourier-Motzkin elimination over the integers. Rational
/// infeasibility is integer infeasibility, so `.infeasible`
/// is a proof; a witness is extracted by back-substitution
/// and still verified exactly by the caller.
///
/// The elimination order (sparsely-occurring variables
/// first, ties to the earliest listed), the generated
/// constraints and their order, both caps, and the
/// back-substitution choices are the algorithm's
/// observable behaviour; the indexed representation,
/// incremental occurrence counts, the eliminated
/// variable's coefficient carried from the partition
/// instead of looked up per pair, stages holding only the
/// constraints that mention their variable, and one scan
/// of a combined constraint for the magnitude cap and the
/// normalisation gcd leave all of them
/// unchanged, so outcomes, reasons, and witnesses stand.
/// Redundant bounds on one form are dropped before the
/// rounds (only the tightest in each direction is kept);
/// the feasible set is unchanged, though a system that
/// would have blown a cap on redundant bounds alone now
/// decides instead of giving up.
private func solveLinear(
    _ constraints: [LinearConstraint], variables: [String]
) -> LinearSolution {
    let constraintCap = 4096
    // Clamped to the platform Int: on wasm32 (the Wasm
    // playground build) Int is 32-bit, so the cap is
    // Int.max and oversized coefficients give up earlier
    // -- undecided, never a wrong verdict.
    let magnitudeCap = Int(clamping: 1_000_000_000_000 as Int64)
    // The name table: listed variables first, in listed
    // order (duplicates once), then any name a constraint
    // mentions that was not listed. Unlisted names are
    // never eliminated, as before; they only constrain
    // the witness through the listed variables' bounds.
    var names: [String] = []
    names.reserveCapacity(variables.count)
    var indexByName: [String: Int] = [:]
    indexByName.reserveCapacity(variables.count)
    var remaining: [Int] = []
    remaining.reserveCapacity(variables.count)
    for name in variables where indexByName[name] == nil {
        indexByName[name] = names.count
        remaining.append(names.count)
        names.append(name)
    }
    // Occurrence counts are taken during conversion
    // (zero coefficients, which normalisation drops, are
    // not counted) and maintained across rounds below.
    var occurrenceCounts = [Int](
        repeating: 0, count: variables.count)
    var system: [IndexedConstraint] = []
    system.reserveCapacity(constraints.count)
    for constraint in constraints {
        var terms: [IndexedTerm] = []
        terms.reserveCapacity(constraint.coefficients.count)
        for (name, coefficient) in constraint.coefficients {
            let variable: Int
            if let existing = indexByName[name] {
                variable = existing
            } else {
                variable = names.count
                indexByName[name] = variable
                names.append(name)
                if variable >= occurrenceCounts.count {
                    occurrenceCounts.append(0)
                }
            }
            if coefficient != 0 {
                occurrenceCounts[variable] += 1
            }
            terms.append(IndexedTerm(
                variable: variable, coefficient: coefficient))
        }
        if terms.count == 2,
           terms[0].variable > terms[1].variable {
            terms.swapAt(0, 1)
        } else if terms.count > 2 {
            terms.sort { $0.variable < $1.variable }
        }
        var indexed = IndexedConstraint(
            terms: terms, rhs: constraint.rhs)
        indexed.normalize()
        system.append(indexed)
    }
    // A constant contradiction is infeasible however the
    // remaining variables eliminate; do not spend the
    // rounds on it.
    for constraint in system
    where constraint.terms.isEmpty && constraint.rhs < 0 {
        return .infeasible
    }
    // Drop redundant bounds on one form, keeping only the
    // tightest in each direction: a while-unrolled branch
    // carries a hundred bounds on the loop variable
    // (`count > 0`, `count - 1 > 0`, ...), and elimination
    // pairs every positive bound with every negative one,
    // so the redundant bounds square the rounds. The kept
    // bound implies each dropped one, so the feasible set
    // -- and with it infeasibility and the witness bounds
    // back-substitution reads -- is unchanged.
    struct FormBoundKey: Hashable {
        var terms: [IndexedTerm]
        var flipped: Bool
    }
    var tightest: [FormBoundKey: (
        index: Int, rhs: Int, divisor: Int
    )] = [:]
    var keep = [Bool](repeating: true, count: system.count)
    for (index, constraint) in system.enumerated()
    where !constraint.terms.isEmpty {
        if constraint.terms.contains(
            where: { $0.coefficient == Int.min }) {
            continue
        }
        var divisor = 0
        for term in constraint.terms {
            divisor = gcd(divisor, abs(term.coefficient))
        }
        guard divisor > 0 else { continue }
        var terms = constraint.terms.map {
            IndexedTerm(
                variable: $0.variable,
                coefficient: $0.coefficient / divisor)
        }
        var flipped = false
        if terms[0].coefficient < 0 {
            flipped = true
            terms = terms.map {
                IndexedTerm(
                    variable: $0.variable,
                    coefficient: -$0.coefficient)
            }
        }
        let key = FormBoundKey(terms: terms, flipped: flipped)
        guard let existing = tightest[key] else {
            tightest[key] = (index, constraint.rhs, divisor)
            continue
        }
        // The tighter bound is the smaller `rhs / divisor`
        // in either direction. On overflow keep both.
        let (left, leftOverflow) = constraint.rhs
            .multipliedReportingOverflow(by: existing.divisor)
        let (right, rightOverflow) = existing.rhs
            .multipliedReportingOverflow(by: divisor)
        if leftOverflow || rightOverflow { continue }
        if left < right {
            keep[existing.index] = false
            tightest[key] = (index, constraint.rhs, divisor)
        } else {
            keep[index] = false
        }
    }
    if keep.contains(false) {
        system = system.enumerated().compactMap {
            keep[$0.offset] ? $0.element : nil
        }
        occurrenceCounts = [Int](
            repeating: 0, count: occurrenceCounts.count)
        for constraint in system {
            for term in constraint.terms
            where term.coefficient != 0 {
                occurrenceCounts[term.variable] += 1
            }
        }
    }
    // The occurrence counts are maintained across rounds:
    // the constraints a round removes are subtracted and
    // the ones it generates added, so the rest of the
    // system is not recounted every round. The counts are
    // the ones a fresh pass would take.
    // One stage per eliminated variable, for
    // back-substitution: the constraints that mention the
    // variable, with its coefficient in each. The rest of
    // the system at that round cannot bound the variable,
    // so it is not retained or rescanned.
    var stages: [(
        variable: Int,
        positive: [(constraint: IndexedConstraint, coefficient: Int)],
        negative: [(constraint: IndexedConstraint, coefficient: Int)]
    )] = []
    stages.reserveCapacity(remaining.count)
    // Eliminate sparsely-occurring variables first.
    // Ties keep the earliest listed variable.
    while !remaining.isEmpty {
        var variablePosition = 0
        var variable = remaining[0]
        var variableCount = occurrenceCounts[variable]
        for position in remaining.indices.dropFirst() {
            let count = occurrenceCounts[remaining[position]]
            if count < variableCount {
                variablePosition = position
                variable = remaining[position]
                variableCount = count
            }
        }
        remaining.remove(at: variablePosition)
        // A variable no constraint mentions bounds nothing
        // and eliminates nothing.
        if variableCount == 0 {
            stages.append((variable, [], []))
            continue
        }
        var positive: [(
            constraint: IndexedConstraint, coefficient: Int
        )] = []
        var negative: [(
            constraint: IndexedConstraint, coefficient: Int
        )] = []
        var rest: [IndexedConstraint] = []
        for constraint in system {
            let coefficient = constraint.coefficient(of: variable)
            if coefficient > 0 {
                positive.append((constraint, coefficient))
            } else if coefficient < 0 {
                negative.append((constraint, coefficient))
            } else {
                rest.append(constraint)
            }
        }
        stages.append((variable, positive, negative))
        for entry in positive {
            for term in entry.constraint.terms {
                occurrenceCounts[term.variable] -= 1
            }
        }
        for entry in negative {
            for term in entry.constraint.terms {
                occurrenceCounts[term.variable] -= 1
            }
        }
        var next = rest
        next.reserveCapacity(max(
            rest.count,
            min(constraintCap + 1,
                rest.count + positive.count * negative.count)))
        for pos in positive {
            for neg in negative {
                // (-cNeg) * pos + cPos * neg eliminates the
                // variable (both multipliers positive). An
                // `Int.min` coefficient has no positive
                // multiplier; it is past the magnitude cap
                // in any case.
                guard neg.coefficient != Int.min else {
                    return .undecided(
                        "linear elimination coefficients grew too large")
                }
                let posFactor = -neg.coefficient
                let negFactor = pos.coefficient
                var overflowed = false
                let (posRHS, posRHSOverflow) = pos.constraint.rhs
                    .multipliedReportingOverflow(by: posFactor)
                let (negRHS, negRHSOverflow) = neg.constraint.rhs
                    .multipliedReportingOverflow(by: negFactor)
                let (rhs, rhsOverflow) = posRHS
                    .addingReportingOverflow(negRHS)
                if posRHSOverflow || negRHSOverflow || rhsOverflow
                    || rhs > magnitudeCap
                    || rhs < -magnitudeCap {
                    return .undecided(
                        "linear elimination coefficients grew too large")
                }
                // Merge the two sorted term lists, scaling
                // each side.
                var terms: [IndexedTerm] = []
                terms.reserveCapacity(
                    pos.constraint.terms.count
                        + neg.constraint.terms.count)
                var posIndex = 0
                var negIndex = 0
                let posTerms = pos.constraint.terms
                let negTerms = neg.constraint.terms
                while posIndex < posTerms.count
                    || negIndex < negTerms.count {
                    if posIndex < posTerms.count
                        && posTerms[posIndex].variable == variable {
                        posIndex += 1
                        continue
                    }
                    if negIndex < negTerms.count
                        && negTerms[negIndex].variable == variable {
                        negIndex += 1
                        continue
                    }
                    if negIndex >= negTerms.count
                        || (posIndex < posTerms.count
                            && posTerms[posIndex].variable
                                < negTerms[negIndex].variable) {
                        let term = posTerms[posIndex]
                        posIndex += 1
                        let (product, productOverflow) = term
                            .coefficient
                            .multipliedReportingOverflow(
                                by: posFactor)
                        if productOverflow { overflowed = true }
                        terms.append(IndexedTerm(
                            variable: term.variable,
                            coefficient: product))
                    } else if posIndex >= posTerms.count
                        || negTerms[negIndex].variable
                            < posTerms[posIndex].variable {
                        let term = negTerms[negIndex]
                        negIndex += 1
                        let (product, productOverflow) = term
                            .coefficient
                            .multipliedReportingOverflow(
                                by: negFactor)
                        if productOverflow { overflowed = true }
                        terms.append(IndexedTerm(
                            variable: term.variable,
                            coefficient: product))
                    } else {
                        let posTerm = posTerms[posIndex]
                        let negTerm = negTerms[negIndex]
                        posIndex += 1
                        negIndex += 1
                        let (posProduct, posOverflow) = posTerm
                            .coefficient
                            .multipliedReportingOverflow(
                                by: posFactor)
                        let (negProduct, negOverflow) = negTerm
                            .coefficient
                            .multipliedReportingOverflow(
                                by: negFactor)
                        let (sum, sumOverflow) = posProduct
                            .addingReportingOverflow(negProduct)
                        if posOverflow || negOverflow || sumOverflow {
                            overflowed = true
                        }
                        terms.append(IndexedTerm(
                            variable: posTerm.variable,
                            coefficient: sum))
                    }
                }
                if overflowed {
                    return .undecided(
                        "linear elimination coefficients grew too large")
                }
                // One scan for the magnitude cap, the
                // normalisation gcd, and zero coefficients.
                var coefficientGCD = 0
                var hasZero = false
                for term in terms {
                    if term.coefficient > magnitudeCap
                        || term.coefficient < -magnitudeCap {
                        return .undecided(
                            "linear elimination coefficients "
                                + "grew too large")
                    }
                    if term.coefficient == 0 {
                        hasZero = true
                    } else if coefficientGCD != 1 {
                        coefficientGCD = gcd(
                            coefficientGCD,
                            abs(term.coefficient))
                    }
                }
                var combined = IndexedConstraint(
                    terms: terms, rhs: rhs)
                combined.normalize(
                    gcd: coefficientGCD, hasZero: hasZero)
                if combined.terms.isEmpty && combined.rhs < 0 {
                    return .infeasible
                }
                for term in combined.terms {
                    occurrenceCounts[term.variable] += 1
                }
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
    // variables eliminated later (already chosen). Values
    // default to 0, for variables no constraint bounded
    // and for unlisted names alike.
    var values = [Int](repeating: 0, count: names.count)
    for stage in stages.reversed() {
        var lower: Int?
        var upper: Int?
        for entries in [stage.positive, stage.negative] {
            for entry in entries {
                var rest = entry.constraint.rhs
                for term in entry.constraint.terms
                where term.variable != stage.variable {
                    let (product, productOverflow) = term
                        .coefficient
                        .multipliedReportingOverflow(
                            by: values[term.variable])
                    let (difference, differenceOverflow) = rest
                        .subtractingReportingOverflow(product)
                    guard !productOverflow, !differenceOverflow
                    else {
                        return .undecided(
                            "the step constraints are rationally "
                                + "feasible but no integer witness "
                                + "was found")
                    }
                    rest = difference
                }
                // coefficient * x <= rest
                if entry.coefficient > 0 {
                    let bound = floorDiv(rest, entry.coefficient)
                    upper = upper.map { min($0, bound) } ?? bound
                } else {
                    // The one unrepresentable bound: the
                    // lower bound past `Int.max` leaves no
                    // witness.
                    guard !(rest == Int.min
                        && entry.coefficient == -1)
                    else {
                        return .undecided(
                            "the step constraints are rationally "
                                + "feasible but no integer witness "
                                + "was found")
                    }
                    let bound = ceilDiv(rest, entry.coefficient)
                    lower = lower.map { max($0, bound) } ?? bound
                }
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
        values[stage.variable] = value
    }
    var witness: [String: Int] = [:]
    witness.reserveCapacity(stages.count)
    for stage in stages {
        witness[names[stage.variable]] = values[stage.variable]
    }
    return .witness(witness)
}

// MARK: - Constraint extraction

/// Where a proof variable lives in a concrete state, for
/// witness reconstruction.
struct ProofVariable {
    enum Kind {
        /// An integer state variable or dictionary entry.
        case integer
        /// The length of an array variable (or of a dictionary
        /// entry holding an array).
        case length
        /// The cardinality of a set variable (or entry).
        case cardinality
        /// The element sum of an integer array or set
        /// variable (or of a dictionary entry holding one):
        /// `queue.reduce(0, +)`.
        case elementSum
        /// One element of an integer array variable, at
        /// `elementIndex` (the head a tail subtracts, an
        /// update's old element).
        case element
        /// A fresh variable defined only by side constraints
        /// (a quotient, a square, an insert's cardinality):
        /// nothing to reconstruct, exact evaluation decides.
        case abstract
    }

    let stateName: String
    /// The dictionary key, for an entry variable.
    let dictionaryKey: Value?
    let after: Bool
    var kind: Kind = .integer
    /// The array index, for an `.element` variable.
    var elementIndex: Int? = nil
}

/// A linear form plus the side constraints that define its
/// abstract variables, as alternatives (division's sign
/// cases). Every alternative enlarges the constraint system
/// only by facts that hold of the real value, so
/// infeasibility stays a proof.
private typealias LinearResult = (
    form: LinearForm,
    variables: [String: ProofVariable],
    side: [[LinearConstraint]]
)

/// One division's quotient/remainder pair, shared by the
/// `\div` and `%` readings of the same operands so the
/// identity relating them is in the system. The side
/// alternatives are tagged with the zero-divisor case,
/// where both values stay free (TLA+ leaves them
/// undefined): a product of the quotient with the divisor
/// linearises through the identity in every other case
/// and to zero in that one.
private struct DivisionPair {
    var quotientKey: String
    var remainderKey: String
    var dividend: LinearResult
    var divisor: LinearResult
    var variables: [String: ProofVariable]
    var alternatives: [(
        zeroDivisor: Bool, constraints: [LinearConstraint]
    )]
}

/// Whether two constraint sets contradict each other on
/// one form: a constraint and its exact negation whose
/// bounds sum below zero (`b >= 1` against `b <= -1`, the
/// sign cases of one division read twice). Only that
/// cheap shape is recognised; anything subtler stays for
/// elimination.
private func constraintsContradict(
    _ left: [LinearConstraint], _ right: [LinearConstraint]
) -> Bool {
    func signature(
        _ coefficients: [String: Int], negated: Bool
    ) -> String? {
        var parts: [String] = []
        for (name, coefficient) in coefficients
            .sorted(by: { $0.key < $1.key }) {
            if coefficient == Int.min { return nil }
            parts.append(
                "\(name)=\(negated ? -coefficient : coefficient)")
        }
        return parts.joined(separator: ",")
    }
    var bounds: [String: Int] = [:]
    for constraint in left {
        guard let key = signature(
            constraint.coefficients, negated: false)
        else { continue }
        bounds[key] = min(bounds[key] ?? .max, constraint.rhs)
    }
    for constraint in right {
        guard let key = signature(
            constraint.coefficients, negated: true),
              let bound = bounds[key]
        else { continue }
        let (sum, overflow) = bound
            .addingReportingOverflow(constraint.rhs)
        if !overflow, sum < 0 { return true }
    }
    return false
}

private func crossSide(
    _ left: [[LinearConstraint]], _ right: [[LinearConstraint]]
) -> [[LinearConstraint]]? {
    if left.count * right.count <= 64 {
        return left.flatMap { l in right.map { l + $0 } }
    }
    // Past the cap, contradictory combinations -- the
    // mismatched sign cases of one division pair read in
    // several places -- are pruned before giving up: they
    // are infeasible in every system they could join, so
    // dropping them changes no outcome.
    guard left.count * right.count <= 4096 else { return nil }
    var result: [[LinearConstraint]] = []
    for l in left {
        for r in right
        where !constraintsContradict(l, r) {
            result.append(l + r)
            if result.count > 64 { return nil }
        }
    }
    return result
}

extension Prover {
    /// The proof-variable key for a state variable or one of
    /// its dictionary entries.
    func proofKey(
        stateName: String, dictionaryKey: Value? = nil,
        after: Bool = false, kind: ProofVariable.Kind = .integer,
        elementIndex: Int? = nil
    ) -> String {
        var key = stateName
        if let dictionaryKey {
            key += "\u{1}\(dictionaryKey)"
        }
        switch kind {
        case .integer: break
        case .length: key += "\u{3}len"
        case .cardinality: key += "\u{3}card"
        case .elementSum: key += "\u{3}sum"
        case .element:
            key += "\u{3}elem\(elementIndex ?? 0)"
        case .abstract: key += "\u{3}abs"
        }
        if after { key += "\u{2}" }
        return key
    }

    /// A fresh abstract variable defined by side constraints,
    /// keyed structurally so the same subexpression in the
    /// hypothesis and the guard shares one variable.
    func freshVariable(
        _ tag: String, _ expression: Expr, after: Bool
    ) -> (key: String, variables: [String: ProofVariable]) {
        let key = "\(tag)\u{3}\(expression.kind)\u{3}\(after)"
        return (key, [key: ProofVariable(
            stateName: "", dictionaryKey: nil, after: after,
            kind: .abstract)])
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

    /// Combines two linear results under `sign`, crossing
    /// their side alternatives.
    func combined(
        _ left: LinearResult, _ right: LinearResult, sign: Int
    ) -> LinearResult? {
        guard let form = left.form.adding(right.form, sign: sign),
              let side = crossSide(left.side, right.side)
        else { return nil }
        return (
            form,
            left.variables.merging(right.variables) { first, _ in first },
            side)
    }

    /// The linear form of an expression, when it is in the
    /// fragment. `after` reads primed (after-state) variables.
    func linearForm(
        _ expression: Expr, after: Bool = false
    ) -> LinearResult? {
        switch expression.kind {
        case .literal(.int(let value)):
            return (LinearForm(constant: value), [:], [[]])
        case .identifier(let name):
            if let constant = model.constantValues[name],
               case .int(let value) = constant {
                return (LinearForm(constant: value), [:], [[]])
            }
            guard variableIndexByName[name] != nil
                    && isIntegerVariable(name)
                    || extraIntegerNames.contains(name)
            else { return nil }
            let key = proofKey(stateName: name, after: after)
            return (
                LinearForm(coefficients: [key: 1]),
                [key: ProofVariable(
                    stateName: name, dictionaryKey: nil, after: after)],
                [[]])
        case .unary(.negate, let inner):
            guard let inner = linearForm(inner, after: after),
                  let scaled = inner.form.scaled(by: -1)
            else { return nil }
            return (scaled, inner.variables, inner.side)
        case .binary(.add, let left, let right):
            guard let leftForm = linearForm(left, after: after),
                  let rightForm = linearForm(right, after: after)
            else { return nil }
            return combined(leftForm, rightForm, sign: 1)
        case .binary(.subtract, let left, let right):
            guard let leftForm = linearForm(left, after: after),
                  let rightForm = linearForm(right, after: after)
            else { return nil }
            return combined(leftForm, rightForm, sign: -1)
        case .binary(.multiply, let left, let right):
            // A multiple of the divisor times the quotient
            // linearises through the div/mod identity
            // before the generic product reading.
            if let product = quotientProduct(
                expression, factor: left, quotient: right,
                after: after)
                ?? quotientProduct(
                    expression, factor: right, quotient: left,
                    after: after) {
                return product
            }
            guard let leftForm = linearForm(left, after: after),
                  let rightForm = linearForm(right, after: after)
            else { return nil }
            if leftForm.form.isConstant {
                guard let scaled = rightForm.form.scaled(
                    by: leftForm.form.constant)
                else { return nil }
                return (scaled, rightForm.variables, rightForm.side)
            }
            if rightForm.form.isConstant {
                guard let scaled = leftForm.form.scaled(
                    by: rightForm.form.constant)
                else { return nil }
                return (scaled, leftForm.variables, leftForm.side)
            }
            return nonlinearProduct(
                expression, leftForm, rightForm, after: after)
        case .binary(.power, let base, let exponent):
            guard let exponentForm = linearForm(exponent, after: after),
                  exponentForm.form.isConstant
            else { return nil }
            switch exponentForm.form.constant {
            case 0:
                return (LinearForm(constant: 1), [:], [[]])
            case 1:
                return linearForm(base, after: after)
            case 2:
                guard let baseForm = linearForm(base, after: after)
                else { return nil }
                return nonlinearProduct(
                    expression, baseForm, baseForm, after: after)
            default:
                return nil
            }
        case .binary(.divide, let left, let right),
             .binary(.remainder, let left, let right),
             .binary(.tlaDivide, let left, let right),
             .binary(.tlaRemainder, let left, let right):
            return divisionForm(expression, left: left, right: right,
                                after: after)
        case .prime(let inner):
            return linearForm(inner, after: true)
        case .label(_, let body):
            return linearForm(body, after: after)
        case .index(let base, let key):
            // An integer array element (`queue[0]`) is an
            // element proof variable, shared with the old
            // element an update subtracts from the sum;
            // anything else reads as a dictionary entry.
            if isIntegerArrayExpression(base) {
                return elementForm(
                    base: base, index: key, after: after)
            }
            return dictionaryEntryForm(
                base: base, key: key, after: after)
        case .tlaIndex(let base, let key):
            return seqElementForm(
                base: base, index: key, after: after)
        case .functionCall("Head", let arguments)
            where arguments.count == 1:
            // The head is the first element: the same
            // reading `s[1]` produces, decomposed through
            // the sequence shapes below.
            return seqElementForm(
                base: arguments[0].value,
                index: Expr(
                    .literal(.int(1)), line: expression.line, column: expression.column),
                after: after)
        case .member(let base, "count"):
            // A record field named `count` (a record view's,
            // after the view operator expands to its record
            // literal) is the field, not a length: project
            // it like any other field read. A dictionary
            // literal without the field keeps the length
            // reading.
            if case .dictionaryLiteral = base.kind,
               let projected = dictionaryEntryForm(
                   base: base,
                   key: Expr(
                       .literal(.string("count")),
                       line: expression.line, column: expression.column),
                   after: after) {
                return projected
            }
            return lengthForm(base, after: after)
        case .member(let base, "first"):
            if case .dictionaryLiteral = base.kind,
               let projected = dictionaryEntryForm(
                   base: base,
                   key: Expr(
                       .literal(.string("first")),
                       line: expression.line, column: expression.column),
                   after: after) {
                return projected
            }
            // The head element: the same variable a tail's
            // element sum subtracts, so a consume step's
            // `received += head` cancels it. Read where the
            // queue is empty it traps or is nil, and the
            // hypothetical element only enlarges the system.
            return elementForm(
                base: base,
                index: Expr(.literal(.int(0)), line: expression.line, column: expression.column),
                after: after)
        case .unwrap(let inner):
            // The unwrapped head a `guard let` binds.
            if case .member(let base, "first") = inner.kind {
                return elementForm(
                    base: base,
                    index: Expr(
                        .literal(.int(0)), line: expression.line, column: expression.column),
                    after: after)
            }
            return nil
        case .call(let base, "reduce", let arguments)
            where arguments.count == 1:
            // `queue.reduce(0, +)`: the element sum.
            guard case .literal(.int(0)) = arguments[0].kind
            else { return nil }
            return elementSumForm(base, after: after)
        case .member(let base, let field)
        where field != "isEmpty" && field != "first"
            && field != "values":
            // Record selection `balances.alice` linearises
            // as the dictionary entry it reads, like
            // `balances["alice"]`: the entry variable is the
            // same proof key either spelling produces.
            return dictionaryEntryForm(
                base: base,
                key: Expr(
                    .literal(.string(field)), line: expression.line, column: expression.column),
                after: after)
        case .functionCall(let name, let arguments)
            where (name == "Len" || name == "Cardinality")
                && arguments.count == 1:
            return lengthForm(arguments[0].value, after: after)
        case .conditional(let condition, let thenExpr, let elseExpr):
            guard let thenForm = linearForm(thenExpr, after: after),
                  let elseForm = linearForm(elseExpr, after: after)
            else { return nil }
            return conditionalForm(
                expression, condition: condition,
                thenForm: thenForm, elseForm: elseForm,
                after: after)
        default:
            return nil
        }
    }


    /// A conditional's linear form from its branches': the
    /// shared form when they agree, whichever way the
    /// condition goes; otherwise a fresh variable equal to
    /// the taken branch, split by the condition. The side
    /// alternatives carry the condition's constraints with
    /// the then equation, and its negation's with the else
    /// equation. Two conditionals on the same condition
    /// (the drain's `a'` and `b'`) correlate through the
    /// shared condition constraints; mixed alternatives are
    /// infeasible. A condition outside the fragment
    /// contributes no constraints, which only weakens the
    /// split to "one branch or the other" -- still sound.
    /// Element sums and elements of a conditional
    /// collection go through the same split.
    func conditionalForm(
        _ expression: Expr, condition: Expr,
        thenForm: LinearResult, elseForm: LinearResult,
        after: Bool
    ) -> LinearResult? {
        if thenForm.form.coefficients
            == elseForm.form.coefficients,
           thenForm.form.constant == elseForm.form.constant,
           let side = crossSide(thenForm.side, elseForm.side) {
            return (
                thenForm.form,
                thenForm.variables.merging(elseForm.variables) {
                    first, _ in first
                },
                side)
        }
        let (key, freshVariables) = freshVariable(
            "conditional", expression, after: after)
        func equation(
            _ branch: LinearResult
        ) -> [LinearConstraint]? {
            var coefficients = branch.form.coefficients
            coefficients[key, default: 0] -= 1
            guard let negated = LinearForm(
                coefficients: coefficients,
                constant: branch.form.constant
            ).scaled(by: -1) else { return nil }
            return [
                LinearConstraint(
                    coefficients: coefficients,
                    rhs: -branch.form.constant),
                LinearConstraint(
                    coefficients: negated.coefficients,
                    rhs: -negated.constant),
            ]
        }
        guard let thenEquation = equation(thenForm),
              let elseEquation = equation(elseForm)
        else { return nil }
        let conditionAlternatives = extractConstraints(condition)
        let negatedAlternatives = extractConstraints(Expr(
            .unary(.not, condition), line: condition.line, column: condition.column))
        guard conditionAlternatives.count
                * thenForm.side.count
                + negatedAlternatives.count
                * elseForm.side.count <= 64
        else { return nil }
        var side: [[LinearConstraint]] = []
        var variables = freshVariables
        for alternative in conditionAlternatives {
            variables.merge(alternative.variables) {
                first, _ in first
            }
            for branchSide in thenForm.side {
                side.append(
                    alternative.constraints + branchSide
                        + thenEquation)
            }
        }
        for alternative in negatedAlternatives {
            variables.merge(alternative.variables) {
                first, _ in first
            }
            for branchSide in elseForm.side {
                side.append(
                    alternative.constraints + branchSide
                        + elseEquation)
            }
        }
        variables.merge(thenForm.variables) { first, _ in first }
        variables.merge(elseForm.variables) { first, _ in first }
        return (
            LinearForm(coefficients: [key: 1], constant: 0),
            variables, side)
    }

    /// Division and remainder through one shared
    /// quotient/remainder pair, keyed by the operands and
    /// the semantics (flooring for `\div` / `%`, truncating
    /// for Swift's `/` / `%`), so the identity
    /// `a = b * (a \div b) + a % b` relates the same two
    /// variables however the occurrences are written.
    ///
    /// A constant divisor keeps the exact equation
    /// `a = d*q + r` with the operator's remainder range.
    /// A variable divisor cannot carry that equation
    /// linearly, so the pair splits on the signs of
    /// dividend and divisor: each case carries the
    /// remainder range (`0 <= r < b` for flooring with a
    /// positive divisor, the dividend's sign for
    /// truncating) and, when the quotient itself is read,
    /// its sign and magnitude bound (`|q| <= |a|` once
    /// `|b| >= 1`). The zero divisor is its own case with
    /// both values free: TLA+ leaves them undefined and
    /// Swift traps, so a goal must hold for every value
    /// before it proves. Omitting the equation only
    /// enlarges the system; the product reading below
    /// restores it where the goal multiplies the quotient
    /// back by the divisor.
    func divisionPair(
        left: Expr, right: Expr, flooring: Bool,
        forQuotient: Bool, after: Bool
    ) -> DivisionPair? {
        guard let dividend = linearForm(left, after: after),
              let divisor = linearForm(right, after: after)
        else { return nil }
        if divisor.form.isConstant,
           divisor.form.constant == 0 {
            return nil
        }
        let pairKey = (flooring ? "floor" : "trunc")
            + "\u{3}" + canonicalExpressionKey(left)
            + "\u{3}" + canonicalExpressionKey(right)
            + "\u{3}\(after)"
        let quotientKey = "quotient\u{3}" + pairKey
        let remainderKey = "remainder\u{3}" + pairKey
        let abstract = ProofVariable(
            stateName: "", dictionaryKey: nil, after: after,
            kind: .abstract)
        let quotientForm = LinearForm(
            coefficients: [quotientKey: 1])
        let remainderForm = LinearForm(
            coefficients: [remainderKey: 1])

        // `form <= bound` as one constraint.
        func atMost(
            _ form: LinearForm, _ bound: Int
        ) -> LinearConstraint? {
            let (rhs, overflow) = bound
                .subtractingReportingOverflow(form.constant)
            guard !overflow else { return nil }
            return LinearConstraint(
                coefficients: form.coefficients, rhs: rhs)
        }
        func difference(
            _ form: LinearForm, _ other: LinearForm
        ) -> LinearForm? {
            guard let negated = other.scaled(by: -1)
            else { return nil }
            return form.adding(negated, sign: 1)
        }
        // Every constraint in a case, or nil when a form
        // overflowed on the way.
        func constraints(
            _ bounds: [(LinearForm, Int)]
        ) -> [LinearConstraint]? {
            var result: [LinearConstraint] = []
            for (form, bound) in bounds {
                guard let constraint = atMost(form, bound)
                else { return nil }
                result.append(constraint)
            }
            return result
        }

        let a = dividend.form
        let b = divisor.form
        guard let negA = a.scaled(by: -1),
              let negB = b.scaled(by: -1),
              let negQ = quotientForm.scaled(by: -1),
              let negR = remainderForm.scaled(by: -1),
              let rMinusB = difference(remainderForm, b),
              let bMinusR = difference(b, remainderForm),
              let rPlusB = remainderForm.adding(b, sign: 1),
              let negRPlusB = negR.adding(b, sign: 1),
              let negRMinusB = difference(negR, b),
              let qMinusA = difference(quotientForm, a),
              let negQMinusA = difference(negQ, a),
              let aMinusQ = difference(a, quotientForm),
              let qPlusA = quotientForm.adding(a, sign: 1),
              let negQPlusA = negQ.adding(a, sign: 1)
        else { return nil }

        typealias Case = (
            zeroDivisor: Bool, constraints: [LinearConstraint])
        let cases: [Case]
        if b.isConstant {
            let d = b.constant
            // a - d*q - r = 0, as two inequalities.
            var equation = a.coefficients
            equation[quotientKey] = -d
            equation[remainderKey] = -1
            let equationConstraints = [
                LinearConstraint(
                    coefficients: equation, rhs: -a.constant),
                LinearConstraint(
                    coefficients: equation.mapValues { -$0 },
                    rhs: a.constant),
            ]
            func remainderRange(
                _ low: Int, _ high: Int
            ) -> [LinearConstraint] {
                [
                    LinearConstraint(
                        coefficients: [remainderKey: 1],
                        rhs: high),
                    LinearConstraint(
                        coefficients: [remainderKey: -1],
                        rhs: -low),
                ]
            }
            let magnitude = abs(d)
            let ranges: [[LinearConstraint]]
            if flooring {
                ranges = [d > 0
                    ? remainderRange(0, d - 1)
                    : remainderRange(d + 1, 0)]
            } else {
                // Truncating: the remainder takes the
                // dividend's sign (or is zero).
                guard let nonnegative = atMost(negA, 0),
                      let negative = atMost(a, -1)
                else { return nil }
                ranges = [
                    [nonnegative]
                        + remainderRange(0, magnitude - 1),
                    [negative]
                        + remainderRange(-(magnitude - 1), 0),
                ]
            }
            cases = ranges.map {
                (false, equationConstraints + $0)
            }
        } else if flooring {
            // Remainder range by the divisor's sign; the
            // quotient's sign and magnitude split further
            // on the dividend's sign.
            var split: [(Bool, [(LinearForm, Int)])] = [
                (false, [(negB, -1), (negR, 0),
                         (rMinusB, -1)]),
                (false, [(b, -1), (remainderForm, 0),
                         (bMinusR, -1)]),
                (true, [(b, 0), (negB, 0)]),
            ]
            if forQuotient {
                split = [
                    (false, [(negB, -1), (negA, 0),
                             (negR, 0), (rMinusB, -1),
                             (negQ, 0), (qMinusA, 0)]),
                    (false, [(negB, -1), (a, -1),
                             (negR, 0), (rMinusB, -1),
                             (quotientForm, -1),
                             (aMinusQ, 0)]),
                    (false, [(b, -1), (negA, -1),
                             (remainderForm, 0),
                             (bMinusR, -1),
                             (quotientForm, -1),
                             (negQMinusA, 0)]),
                    (false, [(b, -1), (a, 0),
                             (remainderForm, 0),
                             (bMinusR, -1), (negQ, 0),
                             (qPlusA, 0)]),
                    (true, [(b, 0), (negB, 0)]),
                ]
            }
            var built: [Case] = []
            for (zero, bounds) in split {
                guard let made = constraints(bounds)
                else { return nil }
                built.append((zero, made))
            }
            cases = built
        } else {
            // Truncating: the remainder takes the
            // dividend's sign and stays below the divisor's
            // magnitude; the quotient's sign is the signs'
            // agreement.
            var split: [(Bool, [(LinearForm, Int)])] = [
                (false, [(negA, 0), (negB, -1),
                         (negR, 0), (rMinusB, -1)]),
                (false, [(negA, 0), (b, -1),
                         (negR, 0), (rPlusB, -1)]),
                (false, [(a, -1), (negB, -1),
                         (remainderForm, 0),
                         (negRMinusB, -1)]),
                (false, [(a, -1), (b, -1),
                         (remainderForm, 0),
                         (negRPlusB, -1)]),
                (true, [(b, 0), (negB, 0)]),
            ]
            if forQuotient {
                split = [
                    (false, [(negA, 0), (negB, -1),
                             (negR, 0), (rMinusB, -1),
                             (negQ, 0), (qMinusA, 0)]),
                    (false, [(negA, 0), (b, -1),
                             (negR, 0), (rPlusB, -1),
                             (quotientForm, 0),
                             (negQMinusA, 0)]),
                    (false, [(a, -1), (negB, -1),
                             (remainderForm, 0),
                             (negRMinusB, -1),
                             (quotientForm, 0),
                             (negQPlusA, 0)]),
                    (false, [(a, -1), (b, -1),
                             (remainderForm, 0),
                             (negRPlusB, -1), (negQ, 0),
                             (qPlusA, 0)]),
                    (true, [(b, 0), (negB, 0)]),
                ]
            }
            var built: [Case] = []
            for (zero, bounds) in split {
                guard let made = constraints(bounds)
                else { return nil }
                built.append((zero, made))
            }
            cases = built
        }

        guard let baseSide = crossSide(
            dividend.side, divisor.side),
              baseSide.count * cases.count <= 64
        else { return nil }
        var alternatives: [Case] = []
        for base in baseSide {
            for entry in cases {
                alternatives.append(
                    (entry.zeroDivisor,
                     base + entry.constraints))
            }
        }
        var variables = dividend.variables
            .merging(divisor.variables) { first, _ in first }
        variables[quotientKey] = abstract
        variables[remainderKey] = abstract
        return DivisionPair(
            quotientKey: quotientKey,
            remainderKey: remainderKey,
            dividend: dividend, divisor: divisor,
            variables: variables, alternatives: alternatives)
    }

    func divisionForm(
        _ expression: Expr, left: Expr, right: Expr,
        after: Bool
    ) -> LinearResult? {
        let flooring: Bool
        let isRemainder: Bool
        switch expression.kind {
        case .binary(.tlaDivide, _, _):
            flooring = true
            isRemainder = false
        case .binary(.tlaRemainder, _, _):
            flooring = true
            isRemainder = true
        case .binary(.remainder, _, _):
            flooring = false
            isRemainder = true
        default:
            flooring = false
            isRemainder = false
        }
        guard let pair = divisionPair(
            left: left, right: right, flooring: flooring,
            forQuotient: !isRemainder, after: after)
        else { return nil }
        return (
            LinearForm(coefficients: [
                isRemainder
                    ? pair.remainderKey : pair.quotientKey: 1]),
            pair.variables,
            pair.alternatives.map(\.constraints))
    }

    /// A product of a quotient with a multiple of its
    /// divisor, `(k*b + c) * (a \div b)`, linearised
    /// through the identity: `k*(a - a % b) + c*(a \div b)`
    /// in every nonzero-divisor case, and `c*(a \div b)`
    /// in the zero case, where the quotient is an
    /// undefined value the product still reads. A negated
    /// quotient flips the result. Anything else is the
    /// generic product reading's business.
    func quotientProduct(
        _ expression: Expr, factor factorExpression: Expr,
        quotient quotientExpression: Expr, after: Bool
    ) -> LinearResult? {
        var sign = 1
        var quotient = quotientExpression
        while true {
            switch quotient.kind {
            case .label(_, let body):
                quotient = body
            case .unary(.negate, let inner):
                sign = -sign
                quotient = inner
            default:
                break
            }
            if case .label = quotient.kind { continue }
            if case .unary(.negate, _) = quotient.kind {
                continue
            }
            break
        }
        let flooring: Bool
        let left: Expr
        let right: Expr
        switch quotient.kind {
        case .binary(.tlaDivide, let dividend, let divisor):
            flooring = true
            left = dividend
            right = divisor
        case .binary(.divide, let dividend, let divisor):
            flooring = false
            left = dividend
            right = divisor
        default:
            return nil
        }
        guard let pair = divisionPair(
            left: left, right: right, flooring: flooring,
            forQuotient: true, after: after),
              let factor = linearForm(
                factorExpression, after: after),
              !factor.form.isConstant,
              !pair.divisor.form.isConstant
        else { return nil }
        // factor = k * divisor + c, exactly.
        let divisorForm = pair.divisor.form
        guard let pivot = divisorForm.coefficients
            .keys.sorted().first,
              let pivotCoefficient =
                divisorForm.coefficients[pivot],
              pivotCoefficient != 0
        else { return nil }
        let factorCoefficient =
            factor.form.coefficients[pivot] ?? 0
        guard factorCoefficient % pivotCoefficient == 0
        else { return nil }
        let k = factorCoefficient / pivotCoefficient
        guard k != 0,
              let scaledDivisor = divisorForm.scaled(by: k),
              scaledDivisor.coefficients
                == factor.form.coefficients
        else { return nil }
        let (scaledConstant, multiplyOverflow) =
            k.multipliedReportingOverflow(
                by: divisorForm.constant)
        let (c, subtractOverflow) = factor.form.constant
            .subtractingReportingOverflow(scaledConstant)
        guard !multiplyOverflow, !subtractOverflow
        else { return nil }

        let (productKey, productVariables) = freshVariable(
            "quotientProduct", expression, after: after)
        let quotientForm = LinearForm(
            coefficients: [pair.quotientKey: 1])
        let remainderForm = LinearForm(
            coefficients: [pair.remainderKey: 1])
        guard let negRemainder = remainderForm.scaled(by: -1),
              let dividendMinusRemainder = pair.dividend.form
                .adding(negRemainder, sign: 1),
              let scaledDifference = dividendMinusRemainder
                .scaled(by: k),
              let scaledQuotient = quotientForm.scaled(by: c),
              let nonzeroTarget = scaledDifference
                .adding(scaledQuotient, sign: 1)
        else { return nil }

        guard pair.alternatives.count * factor.side.count
                <= 64
        else { return nil }
        var side: [[LinearConstraint]] = []
        for alternative in pair.alternatives {
            let target = alternative.zeroDivisor
                ? scaledQuotient : nonzeroTarget
            // product - target = 0, as two inequalities.
            guard let negTarget = target.scaled(by: -1)
            else { return nil }
            var equation = negTarget.coefficients
            equation[productKey, default: 0] += 1
            if equation[productKey] == 0 {
                equation[productKey] = nil
            }
            let equationConstraints = [
                LinearConstraint(
                    coefficients: equation, rhs: target.constant),
                LinearConstraint(
                    coefficients: equation.mapValues { -$0 },
                    rhs: -target.constant),
            ]
            for factorSide in factor.side {
                side.append(
                    alternative.constraints + factorSide
                        + equationConstraints)
            }
        }
        let variables = pair.variables
            .merging(factor.variables) { first, _ in first }
            .merging(productVariables) { first, _ in first }
        return (
            LinearForm(coefficients: [productKey: sign]),
            variables, side)
    }

    /// The limited nonlinear fragment. A square gets its
    /// tangent bundle (`p >= 2a*x - a^2` for small integers
    /// and half-integers `a`, all sound by `(x - a)^2 >= 0`),
    /// which proves lower bounds but never upper ones; a
    /// product of two length/cardinality variables is merely
    /// nonnegative, in one alternative as before. A general
    /// product splits on the factors' signs -- positive
    /// (`>= 1`), zero, negative (`<= -1`) -- and each case
    /// carries the product's sign and, when both factors
    /// are nonzero, its magnitude bounds (`|p| >= |left|`
    /// and `|p| >= |right|`, since the other factor has
    /// magnitude at least one); a zero factor pins the
    /// product to zero. That is what closes natural
    /// multiplication (`a * b \in Nat` under `a, b \in
    /// Nat`) and the sign rules, while an upper bound on a
    /// product of unbounded factors stays undecided. The
    /// product variable is keyed by the factor forms,
    /// sorted, so `a * b` and `b * a` share it.
    func nonlinearProduct(
        _ expression: Expr,
        _ left: LinearResult, _ right: LinearResult,
        after: Bool
    ) -> LinearResult? {
        func formKey(_ form: LinearForm) -> String {
            form.coefficients.keys.sorted()
                .map { "\($0)=\(form.coefficients[$0]!)" }
                .joined(separator: ",")
                + "+\(form.constant)"
        }
        let factorKeys = [formKey(left.form), formKey(right.form)]
            .sorted()
        let productKey = "product\u{3}"
            + factorKeys.joined(separator: "\u{3}")
            + "\u{3}\(after)"
        let productVariables = [productKey: ProofVariable(
            stateName: "", dictionaryKey: nil, after: after,
            kind: .abstract)]
        var tangents: [LinearConstraint] = [
            LinearConstraint(coefficients: [productKey: -1], rhs: 0)
        ]
        if left.form.coefficients == right.form.coefficients,
           left.form.constant == right.form.constant {
            // -p + 2a*coeffs <= a^2 - 2a*constant
            for a in -3...3 where a != 0 {
                var coefficients = left.form.coefficients
                    .mapValues { 2 * a * $0 }
                coefficients[productKey] = -1
                tangents.append(LinearConstraint(
                    coefficients: coefficients,
                    rhs: a * a - 2 * a * left.form.constant))
            }
            // -4p + 4m*coeffs <= m^2 - 4m*constant, m odd.
            for m in [-5, -3, -1, 1, 3, 5] {
                var coefficients = left.form.coefficients
                    .mapValues { 4 * m * $0 }
                coefficients[productKey] = -4
                tangents.append(LinearConstraint(
                    coefficients: coefficients,
                    rhs: m * m - 4 * m * left.form.constant))
            }
        } else {
            func isNonnegativeAbstract(_ result: LinearResult) -> Bool {
                guard result.form.constant == 0,
                      result.form.coefficients.count == 1,
                      let (key, coefficient) = result.form
                          .coefficients.first,
                      coefficient == 1,
                      let variable = result.variables[key]
                else { return false }
                return variable.kind == .length
                    || variable.kind == .cardinality
            }
            if !(isNonnegativeAbstract(left)
                    && isNonnegativeAbstract(right)) {
                // The sign split. `atMost`/`atLeast` read a
                // form against a bound; a coefficient that
                // cannot negate (Int.min) keeps the product
                // outside the fragment.
                func atMost(
                    _ form: LinearForm, _ bound: Int
                ) -> LinearConstraint {
                    LinearConstraint(
                        coefficients: form.coefficients,
                        rhs: bound - form.constant)
                }
                func atLeast(
                    _ form: LinearForm, _ bound: Int
                ) -> LinearConstraint? {
                    guard let negated = form.scaled(by: -1)
                    else { return nil }
                    return LinearConstraint(
                        coefficients: negated.coefficients,
                        rhs: -negated.constant - bound)
                }
                // p <= form / p >= form, as constraints.
                func productAtMost(
                    _ form: LinearForm
                ) -> LinearConstraint? {
                    guard let negated = form.scaled(by: -1)
                    else { return nil }
                    var coefficients = negated.coefficients
                    coefficients[productKey, default: 0] += 1
                    if coefficients[productKey] == 0 {
                        coefficients[productKey] = nil
                    }
                    return LinearConstraint(
                        coefficients: coefficients,
                        rhs: form.constant)
                }
                func productAtLeast(
                    _ form: LinearForm
                ) -> LinearConstraint? {
                    var coefficients = form.coefficients
                    coefficients[productKey, default: 0] -= 1
                    if coefficients[productKey] == 0 {
                        coefficients[productKey] = nil
                    }
                    return LinearConstraint(
                        coefficients: coefficients,
                        rhs: -form.constant)
                }
                let productForm = LinearForm(
                    coefficients: [productKey: 1])
                // One factor's sign cases: (sign, constraints).
                func signCases(
                    _ form: LinearForm
                ) -> [(Int, [LinearConstraint])]? {
                    guard let positive = atLeast(form, 1),
                          let zeroLow = atLeast(form, 0)
                    else { return nil }
                    return [
                        (1, [positive]),
                        (0, [atMost(form, 0), zeroLow]),
                        (-1, [atMost(form, -1)]),
                    ]
                }
                guard let leftCases = signCases(left.form),
                      let rightCases = signCases(right.form)
                else { return nil }
                var alternatives: [[LinearConstraint]] = []
                for (leftSign, leftConstraints) in leftCases {
                    for (rightSign, rightConstraints)
                    in rightCases {
                        var constraints = leftConstraints
                            + rightConstraints
                        if leftSign == 0 || rightSign == 0 {
                            guard let low = atLeast(productForm, 0)
                            else { return nil }
                            constraints.append(
                                atMost(productForm, 0))
                            constraints.append(low)
                        } else if leftSign * rightSign > 0 {
                            // p >= 1, p >= |left|, p >= |right|;
                            // |form| is sign * form here.
                            guard let low = atLeast(productForm, 1),
                                  let leftMagnitude = left.form
                                      .scaled(by: leftSign),
                                  let rightMagnitude = right.form
                                      .scaled(by: rightSign),
                                  let overLeft = productAtLeast(
                                      leftMagnitude),
                                  let overRight = productAtLeast(
                                      rightMagnitude)
                            else { return nil }
                            constraints += [low, overLeft, overRight]
                        } else {
                            // p <= -1, p <= -|left|,
                            // p <= -|right|.
                            guard let leftMagnitude = left.form
                                      .scaled(by: -leftSign),
                                  let rightMagnitude = right.form
                                      .scaled(by: -rightSign),
                                  let underLeft = productAtMost(
                                      leftMagnitude),
                                  let underRight = productAtMost(
                                      rightMagnitude)
                            else { return nil }
                            constraints.append(
                                atMost(productForm, -1))
                            constraints += [underLeft, underRight]
                        }
                        alternatives.append(constraints)
                    }
                }
                guard let crossed = crossSide(
                        left.side, right.side),
                      let side = crossSide(crossed, alternatives)
                else { return nil }
                return (
                    LinearForm(coefficients: [productKey: 1]),
                    left.variables
                        .merging(right.variables) { first, _ in first }
                        .merging(productVariables) {
                            first, _ in first
                        },
                    side)
            }
        }
        guard let crossed = crossSide(left.side, right.side),
              let side = crossSide(crossed, [tangents])
        else { return nil }
        return (
            LinearForm(coefficients: [productKey: 1]),
            left.variables
                .merging(right.variables) { first, _ in first }
                .merging(productVariables) { first, _ in first },
            side)
    }

    /// The length/cardinality of a collection expression as a
    /// linear form. A state variable's length is a
    /// nonnegative abstract variable; append and tail shift
    /// it exactly (tail of an empty sequence traps, and the
    /// hypothetical length -1 only enlarges the system);
    /// insert and remove bound the new cardinality between
    /// the old and one more or less, since membership is not
    /// linear. Union/intersection/difference get their
    /// cardinality bounds the same way.
    func lengthForm(
        _ expression: Expr, after: Bool
    ) -> LinearResult? {
        switch expression.kind {
        case .identifier(let name):
            if let constant = model.constantValues[name] {
                switch constant {
                case .array(let elements):
                    return (
                        LinearForm(constant: elements.count), [:], [[]])
                case .set(let elements):
                    return (
                        LinearForm(constant: elements.count), [:], [[]])
                case .dictionary(let entries):
                    return (
                        LinearForm(constant: entries.count), [:], [[]])
                default:
                    return nil
                }
            }
            if variableIndexByName[name] == nil {
                // A proof-introduced name (`NEW CONSTANT s`,
                // a TAKE/PICK binder, a universal goal's
                // binder): its length/cardinality is a
                // nonnegative integer when it evaluates, the
                // same reading an untyped state variable
                // gets below. This is what lets a library
                // lemma over `s \in Seq(Int)` or an
                // unbounded set binder discharge: the
                // binder is not a state variable, but
                // `Len(s)` / `Cardinality(S)` still read
                // linearly. The witness reconstruction
                // leaves such a key unassigned (it is no
                // state variable), so a refutation resting
                // on it still has to verify exactly.
                guard extraIntegerNames.contains(name)
                else { return nil }
                let key = proofKey(
                    stateName: name, after: after, kind: .length)
                return (
                    LinearForm(coefficients: [key: 1]),
                    [key: ProofVariable(
                        stateName: name, dictionaryKey: nil,
                        after: after, kind: .length)],
                    [[LinearConstraint(
                        coefficients: [key: -1], rhs: 0)]])
            }
            let kind: ProofVariable.Kind
            var upperBound: Int?
            switch model.variableTypes[name] {
            case .array:
                kind = .length
            case .set(let element):
                kind = .cardinality
                switch element {
                case .bool, .enumeration, .optional(.bool),
                     .optional(.enumeration):
                    upperBound = element.domain.count
                default:
                    break
                }
            case .dictionary(_, _, let keys):
                return (LinearForm(constant: keys.count), [:], [[]])
            case .int:
                // The TLA+ frontend types every variable Int as
                // a placeholder; the initial value says what
                // collection it really holds. A Swift Int
                // variable never reaches here (`.count` on it
                // is rejected in analysis), so the fallback
                // length is a hypothetical enlargement only.
                if let index = variableIndexByName[name],
                   index < model.initialValues.count {
                    switch model.initialValues[index] {
                    case .set:
                        kind = .cardinality
                    case .dictionary(let entries):
                        return (
                            LinearForm(constant: entries.count),
                            [:], [[]])
                    default:
                        kind = .length
                    }
                } else {
                    kind = .length
                }
            case nil:
                // An untyped TLA+ variable read through Len /
                // Cardinality: the length is still a
                // nonnegative integer when it evaluates.
                kind = .length
            default:
                return nil
            }
            let key = proofKey(stateName: name, after: after, kind: kind)
            var side = [LinearConstraint(
                coefficients: [key: -1], rhs: 0)]
            if let upperBound {
                side.append(LinearConstraint(
                    coefficients: [key: 1], rhs: upperBound))
            }
            return (
                LinearForm(coefficients: [key: 1]),
                [key: ProofVariable(
                    stateName: name, dictionaryKey: nil,
                    after: after, kind: kind)],
                [side])
        case .prime(let inner):
            return lengthForm(inner, after: true)
        case .label(_, let body):
            return lengthForm(body, after: after)
        case .member(let base, "count"):
            return lengthForm(base, after: after)
        case .arrayLiteral(let elements):
            return (LinearForm(constant: elements.count), [:], [[]])
        case .setLiteral(let elements):
            // Exact when every element is a distinct literal;
            // otherwise bounded between the distinct literals
            // and the element count (`{u}` is exactly one).
            var seen: [Value] = []
            var allLiteral = true
            for element in elements {
                if case .literal(let value) = element.kind {
                    if !seen.contains(value) { seen.append(value) }
                } else {
                    allLiteral = false
                }
            }
            if allLiteral {
                return (LinearForm(constant: seen.count), [:], [[]])
            }
            if elements.count == 1 {
                return (LinearForm(constant: 1), [:], [[]])
            }
            let (freshKey, freshVariables) = freshVariable(
                "setLiteralCardinality", expression, after: after)
            return (
                LinearForm(coefficients: [freshKey: 1]),
                freshVariables,
                [[
                    LinearConstraint(
                        coefficients: [freshKey: 1],
                        rhs: elements.count),
                    LinearConstraint(
                        coefficients: [freshKey: -1],
                        rhs: -seen.count),
                ]])
        case .dictionaryLiteral(let entries):
            var seen: [Value] = []
            for entry in entries {
                guard case .literal(let key) = entry.key.kind,
                      !seen.contains(key)
                else { return nil }
                seen.append(key)
            }
            return (LinearForm(constant: seen.count), [:], [[]])
        case .functionCall("Append", let arguments)
            where arguments.count == 2:
            guard let baseForm = lengthForm(
                arguments[0].value, after: after)
            else { return nil }
            var form = baseForm.form
            form.constant += 1
            return (form, baseForm.variables, baseForm.side)
        case .functionCall("Tail", let arguments)
            where arguments.count == 1:
            guard let baseForm = lengthForm(
                arguments[0].value, after: after)
            else { return nil }
            var form = baseForm.form
            form.constant -= 1
            return (form, baseForm.variables, baseForm.side)
        case .append(let base, _):
            guard let baseForm = lengthForm(base, after: after)
            else { return nil }
            var form = baseForm.form
            form.constant += 1
            return (form, baseForm.variables, baseForm.side)
        case .tail(let base):
            guard let baseForm = lengthForm(base, after: after)
            else { return nil }
            var form = baseForm.form
            form.constant -= 1
            return (form, baseForm.variables, baseForm.side)
        case .setInsert(let base, _), .setRemove(let base, _):
            guard let baseForm = lengthForm(base, after: after)
            else { return nil }
            let isInsert: Bool
            if case .setInsert = expression.kind {
                isInsert = true
            } else {
                isInsert = false
            }
            let (freshKey, freshVariables) = freshVariable(
                isInsert ? "insertCardinality" : "removeCardinality",
                expression, after: after)
            // old <= new <= old + 1 (insert), or
            // old - 1 <= new <= old (remove); new >= 0.
            var rise = baseForm.form.coefficients.mapValues { -$0 }
            rise[freshKey] = 1
            var fall = baseForm.form.coefficients
            fall[freshKey] = -1
            let bounds = [
                LinearConstraint(
                    coefficients: rise,
                    rhs: (isInsert ? 1 : 0) + baseForm.form.constant),
                LinearConstraint(
                    coefficients: fall,
                    rhs: (isInsert ? 0 : 1) - baseForm.form.constant),
                LinearConstraint(
                    coefficients: [freshKey: -1], rhs: 0),
            ]
            guard let side = crossSide(baseForm.side, [bounds])
            else { return nil }
            return (
                LinearForm(coefficients: [freshKey: 1]),
                baseForm.variables.merging(freshVariables) {
                    first, _ in first
                },
                side)
        case .dictionaryUpdate(let base, _, _),
             .arrayUpdate(let base, _, _),
             .except(let base, _):
            return lengthForm(base, after: after)
        case .conditional(let condition, let then, let other):
            guard let thenForm = lengthForm(then, after: after),
                  let elseForm = lengthForm(other, after: after)
            else { return nil }
            return conditionalForm(
                expression, condition: condition,
                thenForm: thenForm, elseForm: elseForm,
                after: after)
        case .binary(.concat, let left, let right):
            guard let leftForm = lengthForm(left, after: after),
                  let rightForm = lengthForm(right, after: after)
            else { return nil }
            return combined(leftForm, rightForm, sign: 1)
        case .binary(.union, let left, let right),
             .binary(.intersect, let left, let right),
             .binary(.setMinus, let left, let right):
            guard let leftForm = lengthForm(left, after: after),
                  let rightForm = lengthForm(right, after: after)
            else { return nil }
            let (freshKey, freshVariables) = freshVariable(
                "setCardinality", expression, after: after)
            // Bounds in terms of the operand cardinalities:
            // union max(a,b) <= f <= a+b; intersect
            // 0 <= f <= min(a,b); difference a-b <= f <= a.
            func bound(
                _ form: LinearForm, freshCoefficient: Int,
                adjustment: Int
            ) -> LinearConstraint {
                var coefficients = form.coefficients
                coefficients[freshKey] = freshCoefficient
                return LinearConstraint(
                    coefficients: coefficients,
                    rhs: adjustment - form.constant)
            }
            let bounds: [LinearConstraint]
            switch expression.kind {
            case .binary(.union, _, _):
                guard let sum = combined(leftForm, rightForm, sign: 1)
                else { return nil }
                bounds = [
                    bound(leftForm.form, freshCoefficient: -1,
                          adjustment: 0),
                    bound(rightForm.form, freshCoefficient: -1,
                          adjustment: 0),
                    bound(sum.form, freshCoefficient: 1, adjustment: 0),
                ]
            case .binary(.intersect, _, _):
                bounds = [
                    LinearConstraint(
                        coefficients: [freshKey: -1], rhs: 0),
                    bound(leftForm.form, freshCoefficient: 1,
                          adjustment: 0),
                    bound(rightForm.form, freshCoefficient: 1,
                          adjustment: 0),
                ]
            default:
                guard let difference = combined(
                    leftForm, rightForm, sign: -1)
                else { return nil }
                bounds = [
                    bound(difference.form, freshCoefficient: -1,
                          adjustment: 0),
                    bound(leftForm.form, freshCoefficient: 1,
                          adjustment: 0),
                    LinearConstraint(
                        coefficients: [freshKey: -1], rhs: 0),
                ]
            }
            guard let crossed = crossSide(leftForm.side, rightForm.side),
                  let side = crossSide(crossed, [bounds])
            else { return nil }
            return (
                LinearForm(coefficients: [freshKey: 1]),
                leftForm.variables
                    .merging(rightForm.variables) { first, _ in first }
                    .merging(freshVariables) { first, _ in first },
                side)
        case .binary(.range, let low, let high):
            guard let lowForm = linearForm(low, after: after),
                  lowForm.form.isConstant,
                  let highForm = linearForm(high, after: after),
                  highForm.form.isConstant
            else { return nil }
            return (
                LinearForm(constant: max(
                    0, highForm.form.constant
                        - lowForm.form.constant + 1)),
                [:], [[]])
        case .index(let base, let key), .tlaIndex(let base, let key):
            // The length of a collection stored in a dictionary
            // entry, through updates like dictionary entries.
            guard case .literal(let keyValue) = key.kind else {
                return nil
            }
            switch base.kind {
            case .identifier(let name):
                guard case .dictionary(_, let valueType, _) =
                        model.variableTypes[name]
                else { return nil }
                let kind: ProofVariable.Kind
                switch valueType {
                case .array: kind = .length
                case .set: kind = .cardinality
                default: return nil
                }
                let proofKey = proofKey(
                    stateName: name, dictionaryKey: keyValue,
                    after: after, kind: kind)
                return (
                    LinearForm(coefficients: [proofKey: 1]),
                    [proofKey: ProofVariable(
                        stateName: name, dictionaryKey: keyValue,
                        after: after, kind: kind)],
                    [[LinearConstraint(
                        coefficients: [proofKey: -1], rhs: 0)]])
            case .prime(let inner):
                return lengthForm(
                    Expr(.index(base: inner, key: key),
                         line: expression.line, column: expression.column),
                    after: true)
            case .dictionaryUpdate(let innerBase, let updateKey, let value):
                guard case .literal(let updateKeyValue) = updateKey.kind
                else { return nil }
                if updateKeyValue == keyValue {
                    return lengthForm(value, after: after)
                }
                return lengthForm(
                    Expr(.index(base: innerBase, key: key),
                         line: expression.line, column: expression.column),
                    after: after)
            default:
                return nil
            }
        default:
            return nil
        }
    }

    /// Whether an expression is known to hold an integer
    /// array, so its elements can be proof variables. An
    /// untyped variable whose initial value is an integer
    /// array counts; anything else (an enum array's head)
    /// stays outside the fragment.
    func isIntegerArrayExpression(_ expression: Expr) -> Bool {
        switch expression.kind {
        case .identifier(let name):
            switch model.variableTypes[name] {
            case .array(.int):
                return true
            case .int, nil:
                guard let index = variableIndexByName[name],
                      index < model.initialValues.count,
                      case .array(let elements) =
                        model.initialValues[index]
                else { return false }
                return elements.allSatisfy {
                    if case .int = $0 { return true }
                    return false
                }
            default:
                return false
            }
        case .prime(let inner), .label(_, let inner),
             .tail(let inner):
            return isIntegerArrayExpression(inner)
        case .append(let base, let element),
             .arrayUpdate(let base, _, let element):
            return isIntegerArrayExpression(base)
                && linearForm(element) != nil
        case .arrayLiteral(let elements):
            return elements.allSatisfy {
                linearForm($0) != nil
            }
        case .conditional(_, let thenExpr, let elseExpr):
            return isIntegerArrayExpression(thenExpr)
                && isIntegerArrayExpression(elseExpr)
        case .binary(.concat, let left, let right):
            return isIntegerArrayExpression(left)
                && isIntegerArrayExpression(right)
        case .index(let base, _), .tlaIndex(let base, _):
            guard case .identifier(let name) = base.kind,
                  case .dictionary(_, .array(.int), _) =
                    model.variableTypes[name]
            else { return false }
            return true
        default:
            return false
        }
    }

    /// One element of an integer array expression as a
    /// linear form. A state variable's element at a literal
    /// index is an element proof variable -- the same key
    /// the old element of an update and the head a tail
    /// subtracts produce, so those readings cancel. A tail's
    /// element is the base's next element, an update's
    /// matching element is its value; shapes that cannot
    /// share a key get a fresh abstract variable, which
    /// only enlarges the system.
    func elementForm(
        base: Expr, index: Expr, after: Bool
    ) -> LinearResult? {
        guard isIntegerArrayExpression(base) else { return nil }
        guard case .literal(.int(let position)) = index.kind
        else {
            let (key, variables) = freshVariable(
                "element",
                Expr(.index(base: base, key: index), line: base.line, column: base.column),
                after: after)
            return (
                LinearForm(coefficients: [key: 1]), variables, [[]])
        }
        switch base.kind {
        case .identifier(let name):
            if let constant = model.constantValues[name] {
                guard case .array(let elements) = constant,
                      elements.indices.contains(position),
                      case .int(let value) = elements[position]
                else { return nil }
                return (LinearForm(constant: value), [:], [[]])
            }
            guard variableIndexByName[name] != nil else {
                return nil
            }
            let key = proofKey(
                stateName: name, after: after, kind: .element,
                elementIndex: position)
            var variable = ProofVariable(
                stateName: name, dictionaryKey: nil, after: after,
                kind: .element)
            variable.elementIndex = position
            return (
                LinearForm(coefficients: [key: 1]),
                [key: variable], [[]])
        case .prime(let inner):
            return elementForm(base: inner, index: index, after: true)
        case .label(_, let body):
            return elementForm(base: body, index: index, after: after)
        case .arrayLiteral(let elements):
            guard elements.indices.contains(position) else {
                return nil
            }
            return linearForm(elements[position], after: after)
        case .tail(let inner):
            return elementForm(
                base: inner,
                index: Expr(
                    .literal(.int(position + 1)), line: index.line),
                after: after)
        case .arrayUpdate(let inner, let updateIndex, let value):
            if case .literal(.int(let updated)) = updateIndex.kind {
                if updated == position {
                    return linearForm(value, after: after)
                }
                return elementForm(
                    base: inner, index: index, after: after)
            }
            let (key, variables) = freshVariable(
                "element",
                Expr(.index(base: base, key: index), line: base.line, column: base.column),
                after: after)
            return (
                LinearForm(coefficients: [key: 1]), variables, [[]])
        case .index(let inner, let key):
            // An element of an array stored in a dictionary
            // entry.
            guard case .literal(let keyValue) = key.kind,
                  case .identifier(let name) = inner.kind,
                  case .dictionary(_, .array(.int), _) =
                    model.variableTypes[name]
            else { return nil }
            let proofKey = proofKey(
                stateName: name, dictionaryKey: keyValue,
                after: after, kind: .element,
                elementIndex: position)
            var variable = ProofVariable(
                stateName: name, dictionaryKey: keyValue,
                after: after, kind: .element)
            variable.elementIndex = position
            return (
                LinearForm(coefficients: [proofKey: 1]),
                [proofKey: variable], [[]])
        case .conditional(let condition, let thenExpr, let elseExpr):
            guard let thenForm = elementForm(
                    base: thenExpr, index: index, after: after),
                  let elseForm = elementForm(
                    base: elseExpr, index: index, after: after)
            else { return nil }
            return conditionalForm(
                base, condition: condition, thenForm: thenForm,
                elseForm: elseForm, after: after)
        default:
            let (key, variables) = freshVariable(
                "element",
                Expr(.index(base: base, key: index), line: base.line, column: base.column),
                after: after)
            return (
                LinearForm(coefficients: [key: 1]), variables, [[]])
        }
    }

    /// The sum of several linear results, crossing their
    /// side alternatives.
    func summedForms(_ forms: [LinearResult]) -> LinearResult? {
        var result: LinearResult = (LinearForm(constant: 0), [:], [[]])
        for form in forms {
            guard let combined = combined(result, form, sign: 1)
            else { return nil }
            result = combined
        }
        return result
    }

    /// Side alternatives pinning a fresh variable to one
    /// of two forms (a set insert's sum, with or without
    /// the element), crossed with both forms' sides.
    func membershipSplitForm(
        _ expression: Expr, tag: String,
        unchanged: LinearResult, changed: LinearResult,
        after: Bool
    ) -> LinearResult? {
        let (key, freshVariables) = freshVariable(
            tag, expression, after: after)
        func equation(_ branch: LinearResult)
            -> [LinearConstraint]? {
            var coefficients = branch.form.coefficients
            coefficients[key, default: 0] -= 1
            guard let negated = LinearForm(
                coefficients: coefficients,
                constant: branch.form.constant
            ).scaled(by: -1) else { return nil }
            return [
                LinearConstraint(
                    coefficients: coefficients,
                    rhs: -branch.form.constant),
                LinearConstraint(
                    coefficients: negated.coefficients,
                    rhs: -negated.constant),
            ]
        }
        guard let unchangedEquation = equation(unchanged),
              let changedEquation = equation(changed),
              let crossed = crossSide(
                unchanged.side, changed.side),
              let side = crossSide(
                crossed, [unchangedEquation, changedEquation])
        else { return nil }
        return (
            LinearForm(coefficients: [key: 1]),
            unchanged.variables
                .merging(changed.variables) { first, _ in first }
                .merging(freshVariables) { first, _ in first },
            side)
    }

    /// The element sum of a collection expression
    /// (`queue.reduce(0, +)`) as a linear form. A state
    /// variable's sum is an element-sum proof variable;
    /// append adds the element exactly, tail subtracts the
    /// head element variable, insert and remove split on
    /// membership (already present keeps the sum, absent
    /// adds or subtracts the element), an array update
    /// subtracts the old element and adds the value, and
    /// concatenation adds. A set literal with a repeated
    /// non-literal element, a union/intersection/
    /// difference, and other shapes whose sum the fragment
    /// cannot relate stay outside (nil), so the obligation
    /// is undecided rather than guessed.
    func elementSumForm(
        _ expression: Expr, after: Bool
    ) -> LinearResult? {
        switch expression.kind {
        case .identifier(let name):
            if let constant = model.constantValues[name] {
                switch constant {
                case .array(let elements), .set(let elements):
                    var total = 0
                    for element in elements {
                        guard case .int(let value) = element
                        else { return nil }
                        let (next, overflow) = total
                            .addingReportingOverflow(value)
                        guard !overflow else { return nil }
                        total = next
                    }
                    return (LinearForm(constant: total), [:], [[]])
                default:
                    return nil
                }
            }
            guard variableIndexByName[name] != nil else {
                return nil
            }
            switch model.variableTypes[name] {
            case .array(.int), .set(.int):
                break
            case .int, nil:
                // An untyped variable whose initial value is
                // an integer array or set, as `lengthForm`
                // reads it.
                guard let index = variableIndexByName[name],
                      index < model.initialValues.count
                else { return nil }
                switch model.initialValues[index] {
                case .array(let elements), .set(let elements):
                    guard elements.allSatisfy({
                        if case .int = $0 { return true }
                        return false
                    }) else { return nil }
                default:
                    return nil
                }
            default:
                return nil
            }
            let key = proofKey(
                stateName: name, after: after, kind: .elementSum)
            return (
                LinearForm(coefficients: [key: 1]),
                [key: ProofVariable(
                    stateName: name, dictionaryKey: nil,
                    after: after, kind: .elementSum)],
                [[]])
        case .prime(let inner):
            return elementSumForm(inner, after: true)
        case .label(_, let body):
            return elementSumForm(body, after: after)
        case .member(let inner, "values"):
            return dictionaryTotalForm(inner, after: after)
        case .append(let base, let element):
            guard let baseSum = elementSumForm(base, after: after),
                  let elementForm = linearForm(element, after: after)
            else { return nil }
            return combined(baseSum, elementForm, sign: 1)
        case .tail(let base):
            guard let baseSum = elementSumForm(base, after: after),
                  let head = elementForm(
                    base: base,
                    index: Expr(
                        .literal(.int(0)), line: expression.line, column: expression.column),
                    after: after)
            else { return nil }
            return combined(baseSum, head, sign: -1)
        case .setInsert(let base, let element),
             .setRemove(let base, let element):
            guard let baseSum = elementSumForm(base, after: after),
                  let elementForm = linearForm(element, after: after),
                  let changed = combined(
                    baseSum, elementForm,
                    sign: {
                        if case .setInsert = expression.kind {
                            return 1
                        }
                        return -1
                    }())
            else { return nil }
            return membershipSplitForm(
                expression,
                tag: {
                    if case .setInsert = expression.kind {
                        return "insertSum"
                    }
                    return "removeSum"
                }(),
                unchanged: baseSum, changed: changed, after: after)
        case .arrayUpdate(let base, let index, let value):
            guard let baseSum = elementSumForm(base, after: after),
                  let old = elementForm(
                    base: base, index: index, after: after),
                  let valueForm = linearForm(value, after: after),
                  let withoutOld = combined(baseSum, old, sign: -1)
            else { return nil }
            return combined(withoutOld, valueForm, sign: 1)
        case .arrayLiteral(let elements):
            var forms: [LinearResult] = []
            for element in elements {
                guard let form = linearForm(element, after: after)
                else { return nil }
                forms.append(form)
            }
            return summedForms(forms)
        case .setLiteral(let elements):
            // Exact when every element is a distinct literal
            // (or the single element, repeated or not);
            // a repeated non-literal collapses, and its sum
            // is not the sum of the spellings.
            if elements.count == 1 {
                return linearForm(elements[0], after: after)
            }
            var seen: [Int] = []
            for element in elements {
                guard case .literal(.int(let value)) = element.kind,
                      !seen.contains(value)
                else { return nil }
                seen.append(value)
            }
            return (
                LinearForm(constant: seen.reduce(0, +)), [:], [[]])
        case .binary(.concat, let left, let right):
            guard let leftSum = elementSumForm(left, after: after),
                  let rightSum = elementSumForm(right, after: after)
            else { return nil }
            return combined(leftSum, rightSum, sign: 1)
        case .index(let base, let key):
            // The sum of a collection stored in a dictionary
            // entry, through updates like dictionary entries.
            guard case .literal(let keyValue) = key.kind
            else { return nil }
            switch base.kind {
            case .identifier(let name):
                guard case .dictionary(_, let valueType, _) =
                        model.variableTypes[name]
                else { return nil }
                switch valueType {
                case .array(.int), .set(.int):
                    break
                default:
                    return nil
                }
                let proofKey = proofKey(
                    stateName: name, dictionaryKey: keyValue,
                    after: after, kind: .elementSum)
                return (
                    LinearForm(coefficients: [proofKey: 1]),
                    [proofKey: ProofVariable(
                        stateName: name, dictionaryKey: keyValue,
                        after: after, kind: .elementSum)],
                    [[]])
            case .prime(let inner):
                return elementSumForm(
                    Expr(.index(base: inner, key: key),
                         line: expression.line, column: expression.column),
                    after: true)
            case .dictionaryUpdate(
                let innerBase, let updateKey, let value):
                guard case .literal(let updateKeyValue) =
                        updateKey.kind
                else { return nil }
                if updateKeyValue == keyValue {
                    return elementSumForm(value, after: after)
                }
                return elementSumForm(
                    Expr(.index(base: innerBase, key: key),
                         line: expression.line, column: expression.column),
                    after: after)
            case .except(let innerBase, let updates):
                for update in updates.reversed() {
                    guard update.path.count == 1 else { return nil }
                    let updateKeyValue: Value
                    switch update.path[0] {
                    case .key(let updateKey):
                        guard case .literal(let value) =
                                updateKey.kind
                        else { return nil }
                        updateKeyValue = value
                    case .field(let field):
                        updateKeyValue = .string(field)
                    }
                    if updateKeyValue == keyValue {
                        let oldEntry = Expr(
                            .index(base: innerBase, key: key),
                            line: update.value.line)
                        return elementSumForm(
                            substitutingAtSign(
                                in: update.value, with: oldEntry),
                            after: after)
                    }
                }
                return elementSumForm(
                    Expr(.index(base: innerBase, key: key),
                         line: expression.line, column: expression.column),
                    after: after)
            case .dictionaryLiteral(let entries):
                for entry in entries {
                    if case .literal(let entryKey) = entry.key.kind,
                       entryKey == keyValue {
                        return elementSumForm(
                            entry.value, after: after)
                    }
                }
                return nil
            default:
                return nil
            }
        case .conditional(let condition, let thenExpr, let elseExpr):
            guard let thenSum = elementSumForm(
                    thenExpr, after: after),
                  let elseSum = elementSumForm(
                    elseExpr, after: after)
            else { return nil }
            return conditionalForm(
                expression, condition: condition,
                thenForm: thenSum, elseForm: elseSum, after: after)
        default:
            return nil
        }
    }

    /// A dictionary's total (`balances.values.reduce(0, +)`)
    /// as a linear form: the expanded sum of its entry
    /// variables over the known key domain, through updates
    /// (subtract the old entry, add the value). A domain
    /// the prover cannot enumerate stays outside.
    func dictionaryTotalForm(
        _ expression: Expr, after: Bool
    ) -> LinearResult? {
        switch expression.kind {
        case .identifier(let name):
            if let constant = model.constantValues[name] {
                guard case .dictionary(let entries) = constant
                else { return nil }
                var total = 0
                for entry in entries {
                    guard case .int(let value) = entry.value
                    else { return nil }
                    let (next, overflow) = total
                        .addingReportingOverflow(value)
                    guard !overflow else { return nil }
                    total = next
                }
                return (LinearForm(constant: total), [:], [[]])
            }
            let keys: [Value]
            if case .dictionary(_, .int, let typedKeys) =
                model.variableTypes[name] {
                keys = typedKeys
            } else if model.variableTypes[name] == nil
                || model.variableTypes[name] == .int,
                let index = variableIndexByName[name],
                index < model.initialValues.count,
                case .dictionary(let entries) =
                    model.initialValues[index],
                entries.allSatisfy({
                    if case .int = $0.value { return true }
                    return false
                }) {
                keys = entries.map(\.key)
            } else {
                return nil
            }
            guard keys.count <= 64 else { return nil }
            var forms: [LinearResult] = []
            for key in keys {
                guard let form = dictionaryEntryForm(
                    base: expression,
                    key: Expr(.literal(key), line: expression.line, column: expression.column),
                    after: after)
                else { return nil }
                forms.append(form)
            }
            return summedForms(forms)
        case .prime(let inner):
            return dictionaryTotalForm(inner, after: true)
        case .label(_, let body):
            return dictionaryTotalForm(body, after: after)
        case .dictionaryUpdate(let base, let key, let value):
            guard let total = dictionaryTotalForm(base, after: after),
                  let old = dictionaryEntryForm(
                    base: base, key: key, after: after),
                  let valueForm = linearForm(value, after: after),
                  let withoutOld = combined(total, old, sign: -1)
            else { return nil }
            return combined(withoutOld, valueForm, sign: 1)
        case .except(let base, let updates):
            var total = dictionaryTotalForm(base, after: after)
            for update in updates {
                guard let current = total,
                      update.path.count == 1
                else { return nil }
                let key: Expr
                switch update.path[0] {
                case .key(let updateKey):
                    key = updateKey
                case .field(let field):
                    key = Expr(
                        .literal(.string(field)),
                        line: update.value.line)
                }
                let oldEntry = Expr(
                    .index(base: base, key: key),
                    line: update.value.line)
                guard let old = dictionaryEntryForm(
                        base: base, key: key, after: after),
                      let valueForm = linearForm(
                        substitutingAtSign(
                            in: update.value, with: oldEntry),
                        after: after),
                      let withoutOld = combined(
                        current, old, sign: -1)
                else { return nil }
                total = combined(withoutOld, valueForm, sign: 1)
            }
            return total
        case .dictionaryLiteral(let entries):
            var seen: [Value] = []
            var forms: [LinearResult] = []
            for entry in entries {
                guard case .literal(let key) = entry.key.kind,
                      !seen.contains(key),
                      let form = linearForm(entry.value, after: after)
                else { return nil }
                seen.append(key)
                forms.append(form)
            }
            return summedForms(forms)
        case .literal(.dictionary(let entries)):
            var total = 0
            for entry in entries {
                guard case .int(let value) = entry.value
                else { return nil }
                let (next, overflow) = total
                    .addingReportingOverflow(value)
                guard !overflow else { return nil }
                total = next
            }
            return (LinearForm(constant: total), [:], [[]])
        case .conditional(let condition, let thenExpr, let elseExpr):
            guard let thenTotal = dictionaryTotalForm(
                    thenExpr, after: after),
                  let elseTotal = dictionaryTotalForm(
                    elseExpr, after: after)
            else { return nil }
            return conditionalForm(
                expression, condition: condition,
                thenForm: thenTotal, elseForm: elseTotal,
                after: after)
        default:
            return nil
        }
    }

    /// `balances[.alice]` as a proof variable, through
    /// dictionary updates and literals (the shape an invariant
    /// takes after an assignment is substituted into it). A
    /// dictionary total written as the sum of its entries --
    /// typically a computed property the expansion inlines --
    /// is then just the sum of entry variables.
    /// Replaces `@` (the old entry in an EXCEPT update
    /// value) with the entry expression it stands for, in
    /// the expression shapes a ranking update uses. Shapes
    /// not rebuilt keep their `@`, which the lineariser
    /// then refuses, as before.
    func substitutingAtSign(
        in expression: Expr, with replacement: Expr
    ) -> Expr {
        switch expression.kind {
        case .identifier("@"):
            return replacement
        case .binary(let op, let left, let right):
            return Expr(
                .binary(
                    op,
                    substitutingAtSign(in: left, with: replacement),
                    substitutingAtSign(in: right, with: replacement)),
                line: expression.line, column: expression.column)
        case .unary(let op, let inner):
            return Expr(
                .unary(
                    op,
                    substitutingAtSign(in: inner, with: replacement)),
                line: expression.line, column: expression.column)
        case .conditional(let condition, let then, let otherwise):
            return Expr(
                .conditional(
                    condition: substitutingAtSign(
                        in: condition, with: replacement),
                    then: substitutingAtSign(
                        in: then, with: replacement),
                    else: substitutingAtSign(
                        in: otherwise, with: replacement)),
                line: expression.line, column: expression.column)
        case .member(let base, let name):
            return Expr(
                .member(
                    base: substitutingAtSign(
                        in: base, with: replacement),
                    name: name),
                line: expression.line, column: expression.column)
        case .index(let base, let key):
            return Expr(
                .index(
                    base: substitutingAtSign(
                        in: base, with: replacement),
                    key: substitutingAtSign(
                        in: key, with: replacement)),
                line: expression.line, column: expression.column)
        case .tlaIndex(let base, let key):
            return Expr(
                .tlaIndex(
                    base: substitutingAtSign(
                        in: base, with: replacement),
                    key: substitutingAtSign(
                        in: key, with: replacement)),
                line: expression.line, column: expression.column)
        default:
            return expression
        }
    }

    func dictionaryEntryForm(
        base: Expr, key: Expr, after: Bool
    ) -> LinearResult? {
        guard case .literal(let keyValue) = key.kind else {
            return nil
        }
        switch base.kind {
        case .identifier(let name):
            // Typed dictionaries, and untyped TLA+ variables
            // (whose initial value is a dictionary, or which
            // are simply read as one: a non-dictionary traps,
            // and the hypothetical entry only enlarges).
            guard isDictionaryVariable(name)
                    || model.variableTypes[name] == nil
                    || model.variableTypes[name] == .int
            else { return nil }
            let proofKey = proofKey(
                stateName: name, dictionaryKey: keyValue, after: after)
            return (
                LinearForm(coefficients: [proofKey: 1]),
                [proofKey: ProofVariable(
                    stateName: name, dictionaryKey: keyValue,
                    after: after)],
                [[]])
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
                guard update.path.count == 1 else { return nil }
                // A record field update (`!.alice = ...`)
                // names the same entry as the string key.
                let updateKeyValue: Value
                switch update.path[0] {
                case .key(let updateKey):
                    guard case .literal(let value) =
                        updateKey.kind else { return nil }
                    updateKeyValue = value
                case .field(let field):
                    updateKeyValue = .string(field)
                }
                if updateKeyValue == keyValue {
                    // `@` in the update value is the old
                    // entry: substitute the entry expression
                    // so `@ - 1` linearises as the entry
                    // minus one.
                    let oldEntry = Expr(
                        .index(base: innerBase, key: key),
                        line: update.value.line)
                    return linearForm(
                        substitutingAtSign(
                            in: update.value, with: oldEntry),
                        after: after)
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
        case .literal(.dictionary(let entries)):
            for entry in entries where entry.key == keyValue {
                if case .int(let amount) = entry.value {
                    return (
                        LinearForm(coefficients: [:], constant: amount),
                        [:], [[]])
                }
                return nil
            }
            return nil
        default:
            return nil
        }
    }

    /// One element of a TLA+ sequence reading, `s[i]` or
    /// `Head(s)` (the index-1 reading), as a linear form.
    /// A literal index into a plain variable is the
    /// dictionary-entry variable `s[1]` already produced,
    /// so the two spellings share a key; a variable index
    /// is a canonical abstract variable keyed by the
    /// sequence and index expressions, so the same
    /// reading in an assumption and in the negated goal
    /// shares one key across lines. Derived sequences
    /// decompose where the element is determined: a
    /// tail's element is the base's next, a conditional's
    /// splits over its sides, an append's literal-index
    /// element is the base's element, the appended value
    /// at the one length where it lands there, or an
    /// unspecified canonical variable past that (the
    /// out-of-range reading TLA+ leaves unspecified, so
    /// no bound is invented for it). A concat's element
    /// splits on where the index lands -- in the first
    /// sequence, in the second, or out of range -- so
    /// `Head(s \o t)` is `Head(s)` only under
    /// `Len(s) >= 1` and `Head(t)` only under
    /// `Len(s) = 0` with `t` nonempty. A SubSeq element
    /// is the base element `s[m + i - 1]` only inside
    /// its range (`1 <= m`, `1 <= i`, `i <= n - m + 1`);
    /// outside it is the unspecified canonical variable.
    /// Anything else is the canonical variable for the
    /// whole reading.
    /// The form alone carries no element-type bound:
    /// `boundingSeqElements` adds that from a holding
    /// `Seq(S)` membership, split on the index being in
    /// range, so a bound is only usable under a range
    /// premise the branch carries.
    func seqElementForm(
        base: Expr, index: Expr, after: Bool
    ) -> LinearResult? {
        func canonical() -> LinearResult {
            let key = "seqElement\u{3}"
                + canonicalExpressionKey(base)
                + "\u{3}" + canonicalExpressionKey(index)
                + "\u{3}\(after)"
            return (
                LinearForm(coefficients: [key: 1]),
                [key: ProofVariable(
                    stateName: "", dictionaryKey: nil,
                    after: after, kind: .abstract)],
                [[]])
        }
        // A non-integer key is a dictionary/record entry,
        // never a sequence element.
        if case .literal(let keyValue) = index.kind {
            var isInt = false
            if case .int = keyValue { isInt = true }
            if !isInt {
                return dictionaryEntryForm(
                    base: base, key: index, after: after)
            }
        }
        var sequence = base
        while case .label(_, let body) = sequence.kind {
            sequence = body
        }
        switch sequence.kind {
        case .prime(let inner):
            return seqElementForm(
                base: inner, index: index, after: true)
        case .arrayLiteral(let elements):
            if case .literal(.int(let position)) = index.kind {
                guard elements.indices.contains(position - 1)
                else { return canonical() }
                return linearForm(
                    elements[position - 1], after: after)
            }
            return canonical()
        case .functionCall("Tail", let arguments)
            where arguments.count == 1:
            return seqElementForm(
                base: arguments[0].value,
                index: shiftedIndex(index, by: 1),
                after: after)
        case .tail(let inner):
            return seqElementForm(
                base: inner,
                index: shiftedIndex(index, by: 1),
                after: after)
        case .functionCall("Append", let arguments)
            where arguments.count == 2:
            return appendElementForm(
                base: arguments[0].value,
                value: arguments[1].value,
                index: index, after: after,
                canonical: canonical)
        case .append(let inner, let value):
            return appendElementForm(
                base: inner, value: value,
                index: index, after: after,
                canonical: canonical)
        case .binary(.concat, let first, let second):
            return concatElementForm(
                first: first, second: second,
                index: index, after: after,
                canonical: canonical)
        case .functionCall("SubSeq", let arguments)
            where arguments.count == 3:
            return subSeqElementForm(
                base: arguments[0].value,
                from: arguments[1].value,
                to: arguments[2].value,
                index: index, after: after,
                canonical: canonical)
        case .conditional(let condition, let then, let other):
            guard let thenForm = seqElementForm(
                    base: then, index: index, after: after),
                  let elseForm = seqElementForm(
                    base: other, index: index, after: after)
            else { return canonical() }
            return conditionalForm(
                base, condition: condition,
                thenForm: thenForm, elseForm: elseForm,
                after: after) ?? canonical()
        default:
            if case .literal = index.kind,
               let entry = dictionaryEntryForm(
                base: base, key: index, after: after) {
                return entry
            }
            return canonical()
        }
    }

    /// An index expression shifted by a constant, folded
    /// when literal so `Tail(s)[1]` and `s[2]` are the
    /// same reading.
    func shiftedIndex(_ index: Expr, by amount: Int) -> Expr {
        if amount == 0 { return index }
        if case .literal(.int(let position)) = index.kind {
            return Expr(
                .literal(.int(position + amount)),
                line: index.line)
        }
        return Expr(
            .binary(
                .add, index,
                Expr(.literal(.int(amount)), line: index.line)),
            line: index.line)
    }

    /// A literal-index element of an append: the base's
    /// element when the base is long enough, the appended
    /// value at the one length where it lands at this
    /// index, and an unspecified canonical variable when
    /// the base is shorter than that. A variable index
    /// does not decompose (which side it lands on depends
    /// on the length, and past the append it is
    /// unspecified).
    func appendElementForm(
        base: Expr, value: Expr, index: Expr, after: Bool,
        canonical: () -> LinearResult
    ) -> LinearResult? {
        guard case .literal(.int(let position)) = index.kind,
              position >= 1,
              let baseElement = seqElementForm(
                base: base, index: index, after: after),
              let valueForm = linearForm(value, after: after)
        else { return canonical() }
        let length = Expr(
            .functionCall(
                name: "Len",
                arguments: [CallArgument(label: nil, value: base)]),
            line: index.line)
        func comparison(
            _ op: BinaryOperator, _ bound: Int
        ) -> Expr {
            Expr(
                .binary(
                    op, length,
                    Expr(
                        .literal(.int(bound)),
                        line: index.line)),
                line: index.line)
        }
        let landed = position == 1
            ? valueForm
            : conditionalForm(
                base,
                condition: comparison(.equal, position - 1),
                thenForm: valueForm,
                elseForm: canonical(),
                after: after) ?? canonical()
        return conditionalForm(
            base,
            condition: comparison(.greaterOrEqual, position),
            thenForm: baseElement,
            elseForm: landed,
            after: after) ?? canonical()
    }

    /// An expression read in the after state when the
    /// whole reading is primed: the components of a
    /// primed concat/SubSeq are themselves primed, so a
    /// decomposition condition over `Len(s)` or a bound
    /// `m` must read `Len(s')` / `m'`, not the
    /// before-state values.
    func primedIfAfter(_ expression: Expr, _ after: Bool) -> Expr {
        after
            ? Expr(.prime(expression), line: expression.line, column: expression.column)
            : expression
    }

    /// A concat element `(s \o t)[i]`, split on where
    /// the index lands: in `s` (`1 <= i <= Len(s)`), in
    /// `t` (`Len(s) < i <= Len(s) + Len(t)`, reading
    /// `t[i - Len(s)]`), or out of range, where the
    /// reading is unspecified and stays the canonical
    /// variable. A literal index splits on the exact
    /// first length instead, so `Head(s \o t)` reaches
    /// `Head(t)` (not `t[1 - Len(s)]`) in the empty
    /// case, and each side's element is only equated
    /// when that side is long enough to hold it: with
    /// `Len(s) = 0` and `t` empty the head is
    /// unspecified, not `Head(t)`. Shapes whose index
    /// or lengths do not read linearly do not
    /// decompose, since a dropped condition conjunct
    /// would equate the reading under no premise.
    func concatElementForm(
        first: Expr, second: Expr, index: Expr,
        after: Bool, canonical: () -> LinearResult
    ) -> LinearResult? {
        let reading = Expr(
            .tlaIndex(
                base: Expr(
                    .binary(.concat, first, second),
                    line: index.line),
                key: index),
            line: index.line)
        func length(of sequence: Expr) -> Expr {
            Expr(
                .functionCall(
                    name: "Len",
                    arguments: [CallArgument(
                        label: nil,
                        value: primedIfAfter(sequence, after))]),
                line: index.line)
        }
        func comparison(
            _ op: BinaryOperator, _ left: Expr, _ right: Expr
        ) -> Expr {
            Expr(.binary(op, left, right), line: index.line)
        }
        func literal(_ value: Int) -> Expr {
            Expr(.literal(.int(value)), line: index.line)
        }
        func conjunction(_ parts: [Expr]) -> Expr {
            parts.dropFirst().reduce(parts[0]) {
                Expr(.binary(.and, $0, $1), line: index.line)
            }
        }
        guard lengthForm(first, after: after) != nil,
              lengthForm(second, after: after) != nil
        else { return canonical() }
        if case .literal(.int(let position)) = index.kind {
            // Past a small literal the exact-length split
            // multiplies alternatives for a reading no
            // proof writes; it stays canonical.
            guard position >= 1, position <= 8,
                  let firstElement = seqElementForm(
                    base: first, index: index, after: after)
            else { return canonical() }
            var chain = canonical()
            for firstLength in 0..<position {
                let secondIndex = position - firstLength
                guard let secondElement = seqElementForm(
                    base: second,
                    index: literal(secondIndex),
                    after: after)
                else { return canonical() }
                chain = conditionalForm(
                    reading,
                    condition: conjunction([
                        comparison(
                            .equal, length(of: first),
                            literal(firstLength)),
                        comparison(
                            .greaterOrEqual, length(of: second),
                            literal(secondIndex)),
                    ]),
                    thenForm: secondElement,
                    elseForm: chain,
                    after: after) ?? canonical()
            }
            return conditionalForm(
                reading,
                condition: comparison(
                    .greaterOrEqual, length(of: first),
                    literal(position)),
                thenForm: firstElement,
                elseForm: chain,
                after: after) ?? canonical()
        }
        guard linearForm(index, after: after) != nil,
              let firstElement = seqElementForm(
                base: first, index: index, after: after)
        else { return canonical() }
        let secondIndex = Expr(
            .binary(.subtract, index, length(of: first)),
            line: index.line)
        guard let secondElement = seqElementForm(
            base: second, index: secondIndex, after: after)
        else { return canonical() }
        let totalLength = Expr(
            .binary(.add, length(of: first), length(of: second)),
            line: index.line)
        let inSecond = conditionalForm(
            reading,
            condition: conjunction([
                comparison(.greaterOrEqual, index, literal(1)),
                comparison(.greater, index, length(of: first)),
                comparison(.lessOrEqual, index, totalLength),
            ]),
            thenForm: secondElement,
            elseForm: canonical(),
            after: after) ?? canonical()
        return conditionalForm(
            reading,
            condition: conjunction([
                comparison(.greaterOrEqual, index, literal(1)),
                comparison(
                    .lessOrEqual, index, length(of: first)),
            ]),
            thenForm: firstElement,
            elseForm: inSecond,
            after: after) ?? canonical()
    }

    /// A SubSeq element `SubSeq(s, m, n)[i]`: the base
    /// element `s[m + i - 1]` inside the SubSeq range
    /// (`1 <= m`, `1 <= i`, `i <= n - m + 1`, the
    /// premises of TLAPM's `SeqSubseqApp`), and the
    /// unspecified canonical variable outside it. The
    /// base index is normalised so a literal bound
    /// folds (`SubSeq(s, 2, 3)`'s head is `s[2]`, the
    /// reading a goal writes). No premise about
    /// `Len(s)` is needed for the equality itself --
    /// the SubSeq body is that base reading -- but the
    /// element-type bound still needs the base index
    /// in range, which `boundingSeqElements` split
    /// enforces. Bounds or an index that do not read
    /// linearly do not decompose.
    func subSeqElementForm(
        base: Expr, from: Expr, to: Expr, index: Expr,
        after: Bool, canonical: () -> LinearResult
    ) -> LinearResult? {
        let reading = Expr(
            .tlaIndex(
                base: Expr(
                    .functionCall(
                        name: "SubSeq",
                        arguments: [base, from, to].map {
                            CallArgument(label: nil, value: $0)
                        }),
                    line: index.line),
                key: index),
            line: index.line)
        let start = primedIfAfter(from, after)
        let end = primedIfAfter(to, after)
        guard linearForm(start, after: after) != nil,
              linearForm(end, after: after) != nil,
              linearForm(index, after: after) != nil
        else { return canonical() }
        let baseIndex = subSeqBaseIndex(
            from: start, index: index)
        guard let baseElement = seqElementForm(
            base: base, index: baseIndex, after: after)
        else { return canonical() }
        func literal(_ value: Int) -> Expr {
            Expr(.literal(.int(value)), line: index.line)
        }
        func comparison(
            _ op: BinaryOperator, _ left: Expr, _ right: Expr
        ) -> Expr {
            Expr(.binary(op, left, right), line: index.line)
        }
        // i <= n - m + 1, written so each side reads
        // linearly however the bounds are spelled.
        let lastIndex = Expr(
            .binary(
                .add,
                Expr(
                    .binary(.subtract, end, start),
                    line: index.line),
                literal(1)),
            line: index.line)
        let condition = [
            comparison(.greaterOrEqual, start, literal(1)),
            comparison(.greaterOrEqual, index, literal(1)),
            comparison(.lessOrEqual, index, lastIndex),
        ].dropFirst().reduce(
            comparison(.greaterOrEqual, start, literal(1))
        ) {
            Expr(.binary(.and, $0, $1), line: index.line)
        }
        return conditionalForm(
            reading, condition: condition,
            thenForm: baseElement,
            elseForm: canonical(),
            after: after) ?? canonical()
    }

    /// The base index of a SubSeq element, `m + i - 1`
    /// normalised: a literal bound or index folds into
    /// the other side, so `SubSeq(s, 2, n)[i]` reads
    /// `s[i + 1]` and its head `s[2]`.
    func subSeqBaseIndex(from: Expr, index: Expr) -> Expr {
        if case .literal(.int(let start)) = from.kind {
            return shiftedIndex(index, by: start - 1)
        }
        if case .literal(.int(let position)) = index.kind {
            return shiftedIndex(from, by: position - 1)
        }
        return Expr(
            .binary(
                .subtract,
                Expr(
                    .binary(.add, from, index),
                    line: index.line),
                Expr(.literal(.int(1)), line: index.line)),
            line: index.line)
    }

    /// A typed Bool state variable as a 0/1 proof variable:
    /// the leaf `open` is `open = 1`, `!open` is `open = 0`,
    /// and `a == b` / `a != false` are linear (dis)equalities
    /// over the same keys, each with the `0 <= b <= 1` bounds.
    /// Only typed Bool variables encode this way: an untyped
    /// TLA+ variable read as a Bool might hold a non-Bool
    /// value elsewhere (`flag # TRUE` with `flag = 5`), where
    /// a 0/1 key would invent a contradiction; those stay
    /// with the finite-domain enumeration. Witness
    /// reconstruction overwrites the key with the enumerated
    /// finite value, so exact verification is unaffected.
    func boolVariable(
        _ expression: Expr
    ) -> (key: String, variable: ProofVariable)? {
        let name: String
        let after: Bool
        switch expression.kind {
        case .identifier(let read):
            name = read
            after = false
        case .prime(let inner):
            guard case .identifier(let read) = inner.kind
            else { return nil }
            name = read
            after = true
        default:
            return nil
        }
        guard model.variableTypes[name] == .bool,
              variableIndexByName[name] != nil
        else { return nil }
        let key = proofKey(stateName: name, after: after)
        return (key, ProofVariable(
            stateName: name, dictionaryKey: nil, after: after))
    }

    /// The 0/1 affine form of a Bool leaf side: a variable,
    /// its negation, or a literal, as
    /// `coefficient * key + constant`.
    func boolForm(
        _ expression: Expr
    ) -> (key: String?, coefficient: Int, constant: Int,
          variable: ProofVariable?)? {
        switch expression.kind {
        case .literal(.bool(let value)):
            return (nil, 0, value ? 1 : 0, nil)
        case .unary(.not, let inner):
            guard let form = boolForm(inner),
                  form.key != nil
            else { return nil }
            return (form.key, -form.coefficient,
                    1 - form.constant, form.variable)
        default:
            guard let found = boolVariable(expression)
            else { return nil }
            return (found.key, 1, 0, found.variable)
        }
    }

    /// Constraints for a Bool leaf holding (or, negated,
    /// failing): a variable pinned to 1 or 0, a literal
    /// deciding the branch outright. Nil when the leaf is
    /// not a Bool variable or literal.
    func boolLeafConstraints(
        _ leaf: Expr, holds: Bool
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])]? {
        if case .literal(.bool(let value)) = leaf.kind {
            // A false conjunct (an assignment substituted
            // `false` into the after-state predicate) makes
            // the branch infeasible, not merely undecided.
            return value == holds
                ? [([], [:])]
                : [([LinearConstraint(
                    coefficients: [:], rhs: -1)], [:])]
        }
        guard let found = boolVariable(leaf) else { return nil }
        let value = holds ? 1 : 0
        return [([
            LinearConstraint(
                coefficients: [found.key: 1], rhs: value),
            LinearConstraint(
                coefficients: [found.key: -1], rhs: -value),
        ], [found.key: found.variable])]
    }

    /// `IsFiniteSet(S)` as an abstract 0/1 proposition
    /// keyed structurally by its argument (line-insensitive
    /// for the shapes a proof writes: a name, a union, a
    /// set literal, a range), so the same set read in an
    /// assumption and in the negated goal shares one key.
    /// A union is finite exactly when both sides are, so
    /// the positive reading decomposes to both sides and
    /// the negated reading splits; a set literal and an
    /// integer range are finite outright. Anything else
    /// pins its key and says nothing more -- in
    /// particular a finite intersection or difference
    /// does not make its left side finite, so those do
    /// not decompose. This is what the FiniteSets library
    /// lemmas (`UnionFinite`, `SingletonFinite`, ...)
    /// discharge through.
    func finiteSetConstraints(
        _ argument: Expr, holds: Bool
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        switch argument.kind {
        case .label(_, let body):
            return finiteSetConstraints(body, holds: holds)
        case .binary(.union, let left, let right):
            if holds {
                let leftAlternatives = finiteSetConstraints(
                    left, holds: true)
                let rightAlternatives = finiteSetConstraints(
                    right, holds: true)
                return leftAlternatives.flatMap { leftOption in
                    rightAlternatives.map { rightOption in
                        (
                            leftOption.constraints
                                + rightOption.constraints,
                            leftOption.variables.merging(
                                rightOption.variables) {
                                    first, _ in first
                                })
                    }
                }
            }
            return finiteSetConstraints(left, holds: false)
                + finiteSetConstraints(right, holds: false)
        case .setLiteral, .binary(.range, _, _):
            // Finite outright: the positive reading is no
            // constraint, the negated branch infeasible.
            return holds
                ? [([], [:])]
                : [([LinearConstraint(
                    coefficients: [:], rhs: -1)], [:])]
        default:
            let key = "isFiniteSet\u{3}"
                + finiteSetKey(argument)
            let value = holds ? 1 : 0
            let variable = ProofVariable(
                stateName: "", dictionaryKey: nil,
                after: false, kind: .abstract)
            return [([
                LinearConstraint(
                    coefficients: [key: 1], rhs: value),
                LinearConstraint(
                    coefficients: [key: -1], rhs: -value),
            ], [key: variable])]
        }
    }

    /// A line-insensitive structural key for the set
    /// expressions `IsFiniteSet` is read over in a proof.
    /// Shapes outside the list fall back to the kind's
    /// description, which only loses key sharing between
    /// readings at different lines, never soundness.
    func finiteSetKey(_ expression: Expr) -> String {
        switch expression.kind {
        case .identifier(let name):
            return name
        case .prime(let inner):
            return finiteSetKey(inner) + "'"
        case .label(_, let body):
            return finiteSetKey(body)
        case .binary(let op, let left, let right):
            return "(\(finiteSetKey(left)) \(op) "
                + "\(finiteSetKey(right)))"
        case .setLiteral(let elements):
            return "{"
                + elements.map(finiteSetKey)
                    .joined(separator: ",")
                + "}"
        case .literal(let value):
            return "\(value)"
        default:
            return "\(expression.kind)"
        }
    }

    /// `S \subseteq T` as cardinality constraints, split
    /// on the right side's finiteness. When `T` is finite
    /// the subset is finite and no larger; when `T` is
    /// infinite `Cardinality(T)` is unspecified in
    /// FiniteSets (the `CHOOSE` has no witness), so the
    /// monotonicity claim would be unsound without the
    /// premise and that alternative claims nothing beyond
    /// the infiniteness itself. The split reuses the
    /// `IsFiniteSet` abstract keys, so a finiteness
    /// assumption elsewhere in the branch kills the
    /// infinite alternative, and a syntactically finite
    /// right side (a set literal, a range, a union of
    /// those) makes it infeasible outright. A negated
    /// subset claims nothing: a witness element bounds
    /// neither cardinality. Sides whose cardinality does
    /// not read linearly (a subset of `Nat`, say) stay
    /// outside the fragment.
    func subsetConstraints(
        left: Expr, right: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        guard let leftForm = lengthForm(left, after: false),
              let rightForm = lengthForm(right, after: false),
              let difference = leftForm.form.adding(
                  rightForm.form, sign: -1)
        else { return [([], [:])] }
        let cardinality = LinearConstraint(
            coefficients: difference.coefficients,
            rhs: -difference.constant)
        var variables = leftForm.variables.merging(
            rightForm.variables) { first, _ in first }
        func crossed(
            _ groups: [[(constraints: [LinearConstraint],
                          variables: [String: ProofVariable])]],
            extra: [LinearConstraint]
        ) -> [(constraints: [LinearConstraint],
               variables: [String: ProofVariable])]? {
            var alternatives: [[LinearConstraint]] = [extra]
            for group in groups {
                guard alternatives.count * group.count <= 256
                else { return nil }
                alternatives = alternatives.flatMap { existing in
                    group.map { existing + $0.constraints }
                }
                for option in group {
                    variables.merge(option.variables) {
                        first, _ in first
                    }
                }
            }
            return alternatives.map { ($0, variables) }
        }
        let sideGroups: [[(constraints: [LinearConstraint],
                            variables: [String: ProofVariable])]] = [
            leftForm.side.map { ($0, leftForm.variables) },
            rightForm.side.map { ($0, rightForm.variables) },
        ]
        guard let finite = crossed(
                sideGroups + [
                    finiteSetConstraints(right, holds: true),
                    finiteSetConstraints(left, holds: true),
                ],
                extra: [cardinality]),
              let infinite = crossed(
                sideGroups + [
                    finiteSetConstraints(right, holds: false),
                ],
                extra: [])
        else { return [([], [:])] }
        // The infinite alternative's variables were merged
        // into the shared dictionary by `crossed`; both
        // readings report the same variable set, which
        // only names keys, never constrains them.
        return finite + infinite
    }

    /// `a == b`, `a != false`, `!a == b` and kin as linear
    /// constraints over the 0/1 keys. Nil when neither side
    /// is a Bool form.
    func boolComparisonConstraints(
        op: BinaryOperator, left: Expr, right: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])]? {
        guard op == .equal || op == .notEqual,
              let leftForm = boolForm(left),
              let rightForm = boolForm(right),
              leftForm.key != nil || rightForm.key != nil
        else { return nil }
        var coefficients: [String: Int] = [:]
        var variables: [String: ProofVariable] = [:]
        var bounds: [LinearConstraint] = []
        for (form, sign) in [(leftForm, 1), (rightForm, -1)] {
            guard let key = form.key,
                  let variable = form.variable
            else { continue }
            coefficients[key, default: 0] += sign * form.coefficient
            if variables[key] == nil {
                variables[key] = variable
                bounds.append(LinearConstraint(
                    coefficients: [key: 1], rhs: 1))
                bounds.append(LinearConstraint(
                    coefficients: [key: -1], rhs: 0))
            }
        }
        coefficients = coefficients.filter { $0.value != 0 }
        let constant = leftForm.constant - rightForm.constant
        // difference = coefficients + constant; the branch
        // needs difference == 0, or != 0 as two alternatives.
        func alternative(
            _ adjustment: Int, negated: Bool
        ) -> (constraints: [LinearConstraint],
              variables: [String: ProofVariable]) {
            let signed = negated
                ? coefficients.mapValues { -$0 } : coefficients
            let rhs = (negated ? constant : -constant)
                + adjustment
            return (bounds + [LinearConstraint(
                coefficients: signed, rhs: rhs)], variables)
        }
        if op == .equal {
            return [(
                bounds + [
                    LinearConstraint(
                        coefficients: coefficients,
                        rhs: -constant),
                    LinearConstraint(
                        coefficients: coefficients.mapValues {
                            -$0
                        },
                        rhs: constant),
                ], variables)]
        }
        return [alternative(-1, negated: false),
                alternative(-1, negated: true)]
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
        case .allSatisfy(let base, let predicate):
            return allSatisfyConstraints(
                base: base, predicate: predicate,
                negated: false)
        case .member(let base, "isEmpty"):
            return lengthComparison(
                base: base, op: .equal, value: 0)
        case .call(let base, "contains", let arguments)
            where arguments.count == 1:
            // A contained element witnesses a nonempty
            // collection; the element itself is not linear.
            return lengthComparison(
                base: base, op: .greaterOrEqual, value: 1)
        case .quantified(let isUniversal, let binders, let body):
            return quantifiedConstraints(
                isUniversal: isUniversal, binders: binders, body: body)
        case .functionCall("IsFiniteSet", let arguments)
            where arguments.count == 1:
            return finiteSetConstraints(
                arguments[0].value, holds: true)
        case .binary(let op, let left, let right):
            switch op {
            case .and:
                // A conjunction reached as one leaf -- a
                // conditional's condition, a decomposition
                // split -- crosses its parts; branch
                // conjuncts arrive pre-split and never
                // take this path. Past the cap the leaf
                // contributes nothing, which only weakens.
                return crossAlternatives([
                    extractConstraints(left),
                    extractConstraints(right),
                ]) ?? [([], [:])]
            case .or:
                let alternatives = extractConstraints(left)
                    + extractConstraints(right)
                return alternatives.count <= 256
                    ? alternatives : [([], [:])]
            case .less, .lessOrEqual, .greater, .greaterOrEqual,
                 .equal, .notEqual:
                if let empty = emptyComparison(
                    op: op, left: left, right: right) {
                    return empty
                }
                if let bool = boolComparisonConstraints(
                    op: op, left: left, right: right) {
                    return bool
                }
                return comparisonConstraints(
                    op: op, left: left, right: right)
            case .subsetEq:
                return subsetConstraints(left: left, right: right)
            case .membership, .notMembership:
                if op == .membership {
                    // `item \in pending` witnesses a nonempty
                    // collection, like `pending.contains`.
                    switch right.kind {
                    case .identifier, .prime:
                        if lengthForm(right, after: false) != nil {
                            return lengthComparison(
                                base: right,
                                op: .greaterOrEqual, value: 1)
                        }
                    default:
                        break
                    }
                }
                return membershipConstraints(
                    negated: op == .notMembership,
                    left: left, right: right)
            default:
                return [([], [:])]
            }
        default:
            if let bool = boolLeafConstraints(leaf, holds: true) {
                return bool
            }
            return [([], [:])]
        }
    }

    /// `queue.isEmpty`, `queue.isEmpty == false`, and kin as
    /// length constraints.
    func emptyComparison(
        op: BinaryOperator, left: Expr, right: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])]? {
        func emptyBase(_ expr: Expr) -> Expr? {
            if case .member(let base, "isEmpty") = expr.kind {
                return base
            }
            return nil
        }
        // `queue.first != nil` / `== nil`: the guard-let shape.
        func firstBase(_ expr: Expr) -> Expr? {
            if case .member(let base, "first") = expr.kind {
                return base
            }
            return nil
        }
        func isNil(_ expr: Expr) -> Bool {
            if case .nilLiteral = expr.kind { return true }
            if case .literal(.optional(nil)) = expr.kind { return true }
            return false
        }
        if op == .equal || op == .notEqual {
            let foundBase = firstBase(left) ?? firstBase(right)
            let other = firstBase(left) != nil ? right : left
            if let foundBase, isNil(other) {
                return op == .equal
                    ? lengthComparison(
                        base: foundBase, op: .equal, value: 0)
                    : lengthComparison(
                        base: foundBase, op: .greaterOrEqual, value: 1)
            }
        }
        func boolLiteral(_ expr: Expr) -> Bool? {
            if case .literal(.bool(let value)) = expr.kind {
                return value
            }
            return nil
        }
        let base: Expr
        let literal: Bool
        if let found = emptyBase(left), let value = boolLiteral(right) {
            base = found
            literal = value
        } else if let found = emptyBase(right),
                  let value = boolLiteral(left) {
            base = found
            literal = value
        } else {
            return nil
        }
        let isEmpty = (op == .equal) == literal
        guard op == .equal || op == .notEqual else { return nil }
        return isEmpty
            ? lengthComparison(base: base, op: .equal, value: 0)
            : lengthComparison(base: base, op: .greaterOrEqual, value: 1)
    }

    func lengthComparison(
        base: Expr, op: BinaryOperator, value: Int
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        guard let form = lengthForm(base, after: false) else {
            return [([], [:])]
        }
        let literal = Expr(.literal(.int(value)), line: base.line, column: base.column)
        let count = Expr(
            .member(base: base, name: "count"), line: base.line, column: base.column)
        _ = form
        return comparisonConstraints(op: op, left: count, right: literal)
    }

    /// A quantified leaf over a finite domain the prover can
    /// enumerate -- an enum's cases, a dictionary's keys
    /// (`\A a \in DOMAIN balances`), a set literal, a constant
    /// range: universal instances conjoin, existential
    /// instances split. This is how dictionary-wide facts
    /// (`balances[a] >= 0` for every account) enter the
    /// fragment. A tuple binder enumerates a finite tuple
    /// domain (a set of tuples, or a product of finite
    /// factors) componentwise.
    func quantifiedConstraints(
        isUniversal: Bool, binders: [TLABinder], body: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        guard binders.count == 1 else { return [([], [:])] }
        let binder = binders[0]
        let instances: [[String: Expr]]
        if let tupleNames = binder.tupleNames {
            guard let tuples = tupleDomainInstances(
                domain: binder.domain,
                arity: tupleNames.count),
                tuples.count <= 64
            else { return [([], [:])] }
            instances = tuples.map { components in
                var mapping: [String: Expr] = [:]
                for (name, component) in zip(
                    tupleNames, components) {
                    mapping[name] = component
                }
                return mapping
            }
        } else {
            guard let domain = finiteDomain(
                of: binder.domain),
                domain.count <= 64
            else { return [([], [:])] }
            instances = domain.map { value in
                [binder.name: Expr(
                    .literal(value), line: body.line)]
            }
        }
        var perInstance: [[(
            constraints: [LinearConstraint],
            variables: [String: ProofVariable]
        )]] = []
        for mapping in instances {
            guard let instance = substituting(
                body,
                replacementFreeNames: Set(
                    mapping.values.flatMap {
                        freeIdentifiers($0)
                    }),
                replace: { mapping[$0] })
            else { return [([], [:])] }
            // The instance may itself be a conjunction or a
            // nested quantifier; go through DNF when it is a
            // plain boolean combination, else extract it as a
            // leaf (nested quantifiers recurse there).
            if let branches = dnf(instance, negated: false) {
                var alternatives: [(
                    constraints: [LinearConstraint],
                    variables: [String: ProofVariable]
                )] = []
                for branch in branches {
                    var combined: [(
                        constraints: [LinearConstraint],
                        variables: [String: ProofVariable]
                    )] = [([], [:])]
                    for conjunct in branch {
                        let extracted = extractConstraints(conjunct)
                        combined = combined.flatMap { existing in
                            extracted.map { option in
                                (
                                    existing.constraints
                                        + option.constraints,
                                    existing.variables.merging(
                                        option.variables) {
                                            first, _ in first
                                        })
                            }
                        }
                        if combined.count > 256 {
                            return [([], [:])]
                        }
                    }
                    alternatives += combined
                }
                perInstance.append(alternatives)
            } else {
                perInstance.append(extractConstraints(instance))
            }
        }
        if isUniversal {
            var combined: [(
                constraints: [LinearConstraint],
                variables: [String: ProofVariable]
            )] = [([], [:])]
            for alternatives in perInstance {
                combined = combined.flatMap { existing in
                    alternatives.map { option in
                        (
                            existing.constraints + option.constraints,
                            existing.variables.merging(option.variables) {
                                first, _ in first
                            })
                    }
                }
                if combined.count > 256 { return [([], [:])] }
            }
            return combined
        }
        return perInstance.flatMap { $0 }
    }

    /// The values of a finite binder domain, when the prover
    /// can enumerate it exactly.
    func finiteDomain(of domain: Expr) -> [Value]? {
        switch domain.kind {
        case .memberAccess(let typeName, "allCases"):
            guard let typeName,
                  let decl = model.enums.first(where: {
                      $0.name == typeName
                          || $0.qualifiedName == typeName
                  })
            else { return nil }
            if decl.hasPayloads { return nil }
            return decl.caseNames.map {
                .enumeration(typeName: decl.name, caseName: $0)
            }
        case .identifier(let name):
            if let decl = model.enums.first(where: { $0.name == name }) {
                if decl.hasPayloads { return nil }
                return decl.caseNames.map {
                    .enumeration(typeName: name, caseName: $0)
                }
            }
            if let constant = model.constantValues[name],
               case .set(let elements) = constant {
                return elements
            }
            return nil
        case .unary(.domain, let base):
            return finiteDomain(
                of: Expr(
                    .functionCall(
                        name: "DOMAIN",
                        arguments: [CallArgument(
                            label: nil, value: base)]),
                    line: domain.line))
        case .functionCall("DOMAIN", let arguments)
            where arguments.count == 1:
            let domainBase: Expr
            if case .prime(let inner) = arguments[0].value.kind {
                domainBase = inner
            } else {
                domainBase = arguments[0].value
            }
            // After assignment substitution the domain may
            // read `DOMAIN [balances EXCEPT ...]`.
            if let keys = dictionaryKeys(of: domainBase) {
                return keys
            }
            guard case .identifier(let name) = domainBase.kind
            else { return nil }
            if case .dictionary(_, _, let keys) =
                model.variableTypes[name] {
                return keys
            }
            if let index = variableIndexByName[name],
               index < model.initialValues.count,
               case .dictionary(let entries) =
                   model.initialValues[index] {
                return entries.map(\.key)
            }
            return nil
        case .setLiteral(let elements):
            var values: [Value] = []
            for element in elements {
                guard case .literal(let value) = element.kind
                else { return nil }
                if !values.contains(value) { values.append(value) }
            }
            return values
        case .binary(.range, let low, let high):
            guard let lowForm = linearForm(low),
                  lowForm.form.isConstant,
                  let highForm = linearForm(high),
                  highForm.form.isConstant,
                  highForm.form.constant - lowForm.form.constant < 64
            else { return nil }
            guard lowForm.form.constant <= highForm.form.constant
            else { return [] }
            return (lowForm.form.constant...highForm.form.constant)
                .map(Value.int)
        case .label(_, let body):
            return finiteDomain(of: body)
        default:
            return nil
        }
    }

    func extractNegated(
        _ inner: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        switch inner.kind {
        case .member(let base, "isEmpty"):
            return lengthComparison(
                base: base, op: .greaterOrEqual, value: 1)
        case .quantified(let isUniversal, let binders, let body):
            // ~(forall) is exists-not; ~(exists) is forall-not.
            let negatedBody = Expr(
                .unary(.not, body), line: body.line)
            return quantifiedConstraints(
                isUniversal: !isUniversal, binders: binders,
                body: negatedBody)
        case .binary(let op, let left, let right):
            // De Morgan: a negated conjunction splits
            // over its parts, a negated disjunction
            // crosses them.
            if op == .and {
                let alternatives = extractNegated(left)
                    + extractNegated(right)
                return alternatives.count <= 256
                    ? alternatives : [([], [:])]
            }
            if op == .or {
                return crossAlternatives([
                    extractNegated(left),
                    extractNegated(right),
                ]) ?? [([], [:])]
            }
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
            if let empty = emptyComparison(
                op: flipped, left: left, right: right) {
                return empty
            }
            if let bool = boolComparisonConstraints(
                op: flipped, left: left, right: right) {
                return bool
            }
            return comparisonConstraints(
                op: flipped, left: left, right: right)
        case .label(_, let body):
            return extractNegated(body)
        case .functionCall("IsFiniteSet", let arguments)
            where arguments.count == 1:
            return finiteSetConstraints(
                arguments[0].value, holds: false)
        case .allSatisfy(let base, let predicate):
            return allSatisfyConstraints(
                base: base, predicate: predicate,
                negated: true)
        default:
            if let bool = boolLeafConstraints(inner, holds: false) {
                return bool
            }
            return [([], [:])]
        }
    }

    func comparisonConstraints(
        op: BinaryOperator, left: Expr, right: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        // A relational step constraint between collections
        // (`queue' = Append(queue, 1)`, `UNCHANGED active`)
        // links their lengths/cardinalities and, for integer
        // collections, their element sums; a dictionary
        // equality (`balances' = [balances EXCEPT ...]`)
        // links every entry.
        if op == .equal || op == .notEqual,
           linearForm(left) == nil || linearForm(right) == nil {
            if let entries = dictionaryEqualityConstraints(
                op: op, left: left, right: right) {
                return entries
            }
            var readings: [[(
                constraints: [LinearConstraint],
                variables: [String: ProofVariable]
            )]] = []
            if let leftLength = lengthForm(left, after: false),
               let rightLength = lengthForm(right, after: false) {
                readings.append(formComparisonConstraints(
                    op: op, leftForm: leftLength,
                    rightForm: rightLength))
            }
            if let leftSum = elementSumForm(left, after: false),
               let rightSum = elementSumForm(right, after: false) {
                readings.append(formComparisonConstraints(
                    op: op, leftForm: leftSum,
                    rightForm: rightSum))
            }
            if readings.count == 1 {
                return readings[0]
            }
            if readings.count == 2 {
                if op == .notEqual {
                    // Either reading differs.
                    return readings[0] + readings[1]
                }
                // Both readings agree: cross the alternatives.
                var combined: [(
                    constraints: [LinearConstraint],
                    variables: [String: ProofVariable]
                )] = []
                for first in readings[0] {
                    for second in readings[1] {
                        combined.append((
                            first.constraints + second.constraints,
                            first.variables.merging(
                                second.variables) {
                                    first, _ in first
                                }))
                    }
                }
                if combined.count <= 256 {
                    return combined
                }
                return readings[0]
            }
        }
        guard let leftForm = linearForm(left),
              let rightForm = linearForm(right),
              let difference = leftForm.form.adding(
                  rightForm.form, sign: -1),
              let side = crossSide(leftForm.side, rightForm.side)
        else { return [([], [:])] }
        let variables = leftForm.variables.merging(
            rightForm.variables) { first, _ in first }
        // difference <op> 0  becomes  coefficients <= rhs.
        func constraint(_ adjustment: Int) -> LinearConstraint {
            LinearConstraint(
                coefficients: difference.coefficients,
                rhs: -difference.constant + adjustment)
        }
        func withSide(
            _ constraints: [LinearConstraint]
        ) -> [(constraints: [LinearConstraint],
               variables: [String: ProofVariable])] {
            side.map { (constraints + $0, variables) }
        }
        switch op {
        case .less:
            return withSide([constraint(-1)])
        case .lessOrEqual:
            return withSide([constraint(0)])
        case .greater:
            guard let negated = difference.scaled(by: -1) else {
                return [([], [:])]
            }
            return withSide([LinearConstraint(
                coefficients: negated.coefficients,
                rhs: -negated.constant - 1)])
        case .greaterOrEqual:
            guard let negated = difference.scaled(by: -1) else {
                return [([], [:])]
            }
            return withSide([LinearConstraint(
                coefficients: negated.coefficients,
                rhs: -negated.constant)])
        case .equal:
            guard let negated = difference.scaled(by: -1) else {
                return [([], [:])]
            }
            return withSide([
                constraint(0),
                LinearConstraint(
                    coefficients: negated.coefficients,
                    rhs: -negated.constant),
            ])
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


    /// Comparison constraints from precomputed linear forms
    /// (the length/cardinality reading of a collection
    /// equality).
    func formComparisonConstraints(
        op: BinaryOperator,
        leftForm: LinearResult, rightForm: LinearResult
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        guard let difference = leftForm.form.adding(
                rightForm.form, sign: -1),
              let side = crossSide(leftForm.side, rightForm.side)
        else { return [([], [:])] }
        let variables = leftForm.variables.merging(
            rightForm.variables) { first, _ in first }
        func constraint(_ adjustment: Int) -> LinearConstraint {
            LinearConstraint(
                coefficients: difference.coefficients,
                rhs: -difference.constant + adjustment)
        }
        func withSide(
            _ constraints: [LinearConstraint]
        ) -> [(constraints: [LinearConstraint],
               variables: [String: ProofVariable])] {
            side.map { (constraints + $0, variables) }
        }
        switch op {
        case .less:
            return withSide([constraint(-1)])
        case .lessOrEqual:
            return withSide([constraint(0)])
        case .greater:
            guard let negated = difference.scaled(by: -1) else {
                return [([], [:])]
            }
            return withSide([LinearConstraint(
                coefficients: negated.coefficients,
                rhs: -negated.constant - 1)])
        case .greaterOrEqual:
            guard let negated = difference.scaled(by: -1) else {
                return [([], [:])]
            }
            return withSide([LinearConstraint(
                coefficients: negated.coefficients,
                rhs: -negated.constant)])
        case .equal:
            guard let negated = difference.scaled(by: -1) else {
                return [([], [:])]
            }
            return withSide([
                constraint(0),
                LinearConstraint(
                    coefficients: negated.coefficients,
                    rhs: -negated.constant),
            ])
        case .notEqual:
            return formComparisonConstraints(
                op: .less, leftForm: leftForm, rightForm: rightForm)
                + formComparisonConstraints(
                    op: .greater, leftForm: leftForm,
                    rightForm: rightForm)
        default:
            return [([], [:])]
        }
    }

    /// Entry-wise constraints from a dictionary equality, or
    /// nil when the shape is not a dictionary equality over
    /// known keys. Disequality splits per entry.
    func dictionaryEqualityConstraints(
        op: BinaryOperator, left: Expr, right: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])]? {
        guard let leftKeys = dictionaryKeys(of: left),
              let rightKeys = dictionaryKeys(of: right)
        else { return nil }
        let allKeys = leftKeys + rightKeys.filter {
            !leftKeys.contains($0)
        }
        guard !allKeys.isEmpty, allKeys.count <= 64 else { return nil }
        var perEntry: [[(
            constraints: [LinearConstraint],
            variables: [String: ProofVariable]
        )]] = []
        for key in allKeys {
            let literal = Expr(.literal(key), line: left.line)
            let leftEntry = Expr(
                .index(base: left, key: literal), line: left.line)
            let rightEntry = Expr(
                .index(base: right, key: literal), line: right.line)
            guard let leftForm = linearForm(leftEntry),
                  let rightForm = linearForm(rightEntry)
            else { return nil }
            perEntry.append(formComparisonConstraints(
                op: op, leftForm: leftForm, rightForm: rightForm))
        }
        if op == .notEqual {
            return perEntry.flatMap { $0 }
        }
        var combined: [(
            constraints: [LinearConstraint],
            variables: [String: ProofVariable]
        )] = [([], [:])]
        for alternatives in perEntry {
            combined = combined.flatMap { existing in
                alternatives.map { option in
                    (
                        existing.constraints + option.constraints,
                        existing.variables.merging(option.variables) {
                            first, _ in first
                        })
                }
            }
            if combined.count > 256 { return nil }
        }
        return combined
    }


    /// The known keys of a dictionary expression: typed key
    /// domain, initial value, or through EXCEPT/update and
    /// literals.
    func dictionaryKeys(of expr: Expr) -> [Value]? {
        switch expr.kind {
        case .identifier(let name):
            if case .dictionary(_, _, let keys) =
                model.variableTypes[name] {
                return keys
            }
            if let index = variableIndexByName[name],
               index < model.initialValues.count,
               case .dictionary(let entries) =
                   model.initialValues[index] {
                return entries.map(\.key)
            }
            return nil
        case .prime(let inner):
            return dictionaryKeys(of: inner)
        case .except(let base, let updates):
            var result = dictionaryKeys(of: base) ?? []
            for update in updates {
                if update.path.count == 1,
                   case .key(let key) = update.path[0],
                   case .literal(let value) = key.kind,
                   !result.contains(value) {
                    result.append(value)
                }
            }
            return result.isEmpty ? nil : result
        case .dictionaryUpdate(let base, let key, _):
            var result = dictionaryKeys(of: base) ?? []
            if case .literal(let value) = key.kind,
               !result.contains(value) {
                result.append(value)
            }
            return result.isEmpty ? nil : result
        case .dictionaryLiteral(let entries):
            var result: [Value] = []
            for entry in entries {
                guard case .literal(let value) = entry.key.kind
                else { return nil }
                if !result.contains(value) { result.append(value) }
            }
            return result
        case .literal(.dictionary(let entries)):
            // A literal dictionary value, as the initial
            // predicate spells a record-valued variable.
            return entries.map(\.key)
        default:
            return nil
        }
    }

    /// The factors of a product set `S \X T \X U`,
    /// flattened left-nested as TLC reads it: a
    /// parenthesised factor (the parser's label marker)
    /// stays one factor, so `({1} \X {2}) \X {3}` has
    /// two factors, the first a set of pairs. Nil when
    /// the expression is not a product.
    func productFactors(_ expression: Expr) -> [Expr]? {
        guard case .binary(.product, let left, let right)
            = expression.kind
        else { return nil }
        if let leftFactors = productFactors(left) {
            return leftFactors + [right]
        }
        return [left, right]
    }

    /// The product of alternative lists (one per
    /// conjunct), capped; nil past the cap, where the
    /// caller drops the constraint instead of guessing.
    func crossAlternatives(
        _ lists: [[(
            constraints: [LinearConstraint],
            variables: [String: ProofVariable]
        )]]
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])]? {
        var combined: [(
            constraints: [LinearConstraint],
            variables: [String: ProofVariable]
        )] = [([], [:])]
        for alternatives in lists {
            combined = combined.flatMap { existing in
                alternatives.map { option in
                    (
                        existing.constraints
                            + option.constraints,
                        existing.variables.merging(
                            option.variables) {
                                first, _ in first
                            })
                }
            }
            if combined.count > 256 { return nil }
        }
        return combined
    }

    /// `s \in Seq(S)` as an abstract 0/1 proposition
    /// keyed structurally by the sequence and element-set
    /// expressions, so the same reading in an assumption
    /// and in the negated goal shares one key. The
    /// decomposition is the sound direction only. A
    /// negated closure shape splits over the premises
    /// that would close it: `~(Append(s, x) \in Seq(S))`
    /// is `s` out or `x` out, `~(Tail(s) \in Seq(S))` is
    /// `s` out, concat and an element update split over
    /// their parts, and `SubSeq(s, m, n)` over `s` and
    /// the integer bounds. A holding tuple literal bounds
    /// each element (the empty tuple is in every
    /// `Seq(S)`, so its negation is infeasible), and a
    /// holding membership widens along the element sets
    /// the fragment can order (`Seq(Nat)` into `Seq(Int)`,
    /// a constant integer range or set literal into
    /// `Nat`/`Int` as its values allow; dually a negated
    /// `Seq(Int)` pins `Seq(Nat)` out). The converse is
    /// not claimed: `Append(s, x) \in Seq(S)` holding
    /// proves neither part, because `Len` of a
    /// non-sequence is unspecified in TLA+, so the
    /// closure shapes pin their own proposition and say
    /// nothing more. Anything else pins its key the same
    /// way. Nil when the right side is not `Seq(...)`.
    func seqMembershipConstraints(
        negated: Bool, left: Expr, right: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])]? {
        var domain = right
        while case .label(_, let body) = domain.kind {
            domain = body
        }
        guard case .functionCall("Seq", let arguments)
                = domain.kind,
              arguments.count == 1
        else { return nil }
        let elementSet = arguments[0].value
        let infeasible: [(
            constraints: [LinearConstraint],
            variables: [String: ProofVariable]
        )] = [(
            [LinearConstraint(coefficients: [:], rhs: -1)],
            [:])]
        func pin(
            _ sequence: Expr, _ set: Expr, holds: Bool
        ) -> (constraints: [LinearConstraint],
              variables: [String: ProofVariable]) {
            let key = "seqMembership\u{3}"
                + canonicalExpressionKey(sequence)
                + "\u{3}" + canonicalExpressionKey(set)
            let value = holds ? 1 : 0
            let variable = ProofVariable(
                stateName: "", dictionaryKey: nil,
                after: false, kind: .abstract)
            return ([
                LinearConstraint(
                    coefficients: [key: 1], rhs: value),
                LinearConstraint(
                    coefficients: [key: -1], rhs: -value),
            ], [key: variable])
        }
        func withPins(
            _ alternatives: [(
                constraints: [LinearConstraint],
                variables: [String: ProofVariable]
            )]
        ) -> [(constraints: [LinearConstraint],
               variables: [String: ProofVariable])] {
            var pins = [pin(left, elementSet, holds: !negated)]
            // Widening (holding) and narrowing (negated)
            // along the element sets the fragment orders.
            for set in seqElementSupersets(elementSet)
            where !negated {
                pins.append(pin(left, set, holds: true))
            }
            if negated,
               case .identifier("Int") = elementSet.kind {
                let nat = Expr(
                    .identifier("Nat"), line: elementSet.line)
                pins.append(pin(left, nat, holds: false))
            }
            let pinConstraints = pins.flatMap(\.constraints)
            var pinVariables: [String: ProofVariable] = [:]
            for entry in pins {
                pinVariables.merge(entry.variables) {
                    first, _ in first
                }
            }
            return alternatives.map {
                (
                    $0.constraints + pinConstraints,
                    $0.variables.merging(pinVariables) {
                        first, _ in first
                    })
            }
        }
        func recurse(
            _ sequence: Expr, negated: Bool
        ) -> [(constraints: [LinearConstraint],
               variables: [String: ProofVariable])] {
            seqMembershipConstraints(
                negated: negated, left: sequence,
                right: domain) ?? [([], [:])]
        }
        func element(
            _ value: Expr, negated: Bool
        ) -> [(constraints: [LinearConstraint],
               variables: [String: ProofVariable])] {
            membershipConstraints(
                negated: negated, left: value,
                right: elementSet)
        }
        var sequence = left
        while case .label(_, let body) = sequence.kind {
            sequence = body
        }
        switch sequence.kind {
        case .arrayLiteral(let elements):
            if negated {
                if elements.isEmpty {
                    return withPins(infeasible)
                }
                return withPins(elements.flatMap {
                    element($0, negated: true)
                })
            }
            return withPins(crossAlternatives(
                elements.map { element($0, negated: false) })
                ?? [([], [:])])
        case .literal(.array(let elements)):
            let expressions = elements.map {
                Expr(.literal($0), line: sequence.line)
            }
            if negated {
                if expressions.isEmpty {
                    return withPins(infeasible)
                }
                return withPins(expressions.flatMap {
                    element($0, negated: true)
                })
            }
            return withPins(crossAlternatives(
                expressions.map {
                    element($0, negated: false)
                }) ?? [([], [:])])
        case .literal(.int), .literal(.bool),
             .setLiteral:
            // Not a sequence at all.
            return withPins(negated ? [([], [:])] : infeasible)
        case .append(let base, let value):
            guard negated else { return withPins([([], [:])]) }
            return withPins(
                recurse(base, negated: true)
                    + element(value, negated: true))
        case .functionCall("Append", let callArguments)
            where callArguments.count == 2:
            guard negated else { return withPins([([], [:])]) }
            return withPins(
                recurse(callArguments[0].value, negated: true)
                    + element(
                        callArguments[1].value, negated: true))
        case .tail(let base):
            guard negated else { return withPins([([], [:])]) }
            return withPins(recurse(base, negated: true))
        case .functionCall("Tail", let callArguments)
            where callArguments.count == 1:
            guard negated else { return withPins([([], [:])]) }
            return withPins(
                recurse(callArguments[0].value, negated: true))
        case .binary(.concat, let first, let second):
            guard negated else { return withPins([([], [:])]) }
            return withPins(
                recurse(first, negated: true)
                    + recurse(second, negated: true))
        case .functionCall("SubSeq", let callArguments)
            where callArguments.count == 3:
            // Closure needs integer bounds; bounds the
            // fragment cannot read as integers leave the
            // shape pinned but undecomposed.
            guard negated,
                  linearForm(callArguments[1].value) != nil,
                  linearForm(callArguments[2].value) != nil
            else { return withPins([([], [:])]) }
            let intSet = Expr(
                .identifier("Int"), line: sequence.line)
            return withPins(
                recurse(callArguments[0].value, negated: true)
                    + membershipConstraints(
                        negated: true,
                        left: callArguments[1].value,
                        right: intSet)
                    + membershipConstraints(
                        negated: true,
                        left: callArguments[2].value,
                        right: intSet))
        case .arrayUpdate(let base, _, let value):
            guard negated else { return withPins([([], [:])]) }
            return withPins(
                recurse(base, negated: true)
                    + element(value, negated: true))
        case .except(let base, let updates):
            guard negated,
                  updates.allSatisfy({ update in
                      update.path.count == 1
                          && update.path.allSatisfy { component in
                              if case .key = component {
                                  return true
                              }
                              return false
                          }
                  })
            else { return withPins([([], [:])]) }
            var alternatives = recurse(base, negated: true)
            for update in updates {
                guard case .key(let key) = update.path[0]
                else { continue }
                // An effective update writes the value
                // with `@` the old element, itself in the
                // element set; that case is the value out
                // with `@` in, which is what lets
                // `![i] = @ + 1` close over `Seq(Nat)`.
                let oldElement = Expr(
                    .tlaIndex(base: base, key: key),
                    line: update.value.line)
                let value = substitutingAtSign(
                    in: update.value, with: oldElement)
                let cases = crossAlternatives([
                    recurse(base, negated: false),
                    element(oldElement, negated: false),
                    element(value, negated: true),
                ]) ?? [([], [:])]
                alternatives += cases
                if alternatives.count > 256 {
                    return withPins([([], [:])])
                }
            }
            return withPins(alternatives)
        case .conditional(let condition, let then, let other):
            // Either way the chosen side carries the
            // membership (or its negation).
            let thenCases = crossAlternatives([
                extractConstraints(condition),
                recurse(then, negated: negated),
            ]) ?? [([], [:])]
            let elseCases = crossAlternatives([
                extractNegated(condition),
                recurse(other, negated: negated),
            ]) ?? [([], [:])]
            return withPins(thenCases + elseCases)
        default:
            return withPins([([], [:])])
        }
    }

    /// The element sets a holding `Seq(S)` membership
    /// widens to: `Nat` into `Int`, and a constant
    /// integer range or set literal into `Nat` and/or
    /// `Int` as its values allow. Anything else widens
    /// nowhere the fragment can name.
    func seqElementSupersets(_ elementSet: Expr) -> [Expr] {
        func named(_ name: String) -> Expr {
            Expr(.identifier(name), line: elementSet.line)
        }
        var set = elementSet
        while case .label(_, let body) = set.kind {
            set = body
        }
        switch set.kind {
        case .identifier("Nat"):
            return [named("Int")]
        case .binary(.range, let low, let high):
            guard let lowForm = linearForm(low),
                  lowForm.form.isConstant,
                  let highForm = linearForm(high),
                  highForm.form.isConstant
            else { return [] }
            return lowForm.form.constant >= 0
                ? [named("Nat"), named("Int")]
                : [named("Int")]
        case .setLiteral(let elements):
            var values: [Int] = []
            for entry in elements {
                guard case .literal(.int(let value))
                        = entry.kind
                else { return [] }
                values.append(value)
            }
            return values.allSatisfy({ $0 >= 0 })
                ? [named("Nat"), named("Int")]
                : [named("Int")]
        default:
            return []
        }
    }

    /// Tuple membership, decomposed componentwise:
    /// `<<a, b>> \in S \X T` is `a \in S /\ b \in T`
    /// (its negation, one component out), and
    /// `<<a, b>> \in {<<1, 2>>, <<3, 4>>}` splits over
    /// the tuples. A non-literal witness (`pair \in
    /// Nat \X Nat`, the membership a WITNESS step
    /// records) decomposes positively through
    /// `pair[1]`/`pair[2]`; its negation does not (the
    /// value may not be a tuple at all), so that form
    /// is left uninterpreted. Nil when the membership
    /// is not a tuple shape this handles.
    func tupleMembershipConstraints(
        negated: Bool, left: Expr, right: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])]? {
        let infeasible: [(
            constraints: [LinearConstraint],
            variables: [String: ProofVariable]
        )] = [(
            [LinearConstraint(coefficients: [:], rhs: -1)],
            [:])]
        var domain = right
        while case .label(_, let body) = domain.kind {
            domain = body
        }
        if let factors = productFactors(domain) {
            let components: [Expr]
            if case .arrayLiteral(let elements) = left.kind {
                guard elements.count == factors.count else {
                    // A tuple of the wrong arity is
                    // never in the product.
                    return negated ? [([], [:])] : infeasible
                }
                components = elements
            } else {
                guard !negated else { return nil }
                switch left.kind {
                case .identifier, .prime, .tlaIndex, .index:
                    components = factors.indices.map {
                        Expr(
                            .tlaIndex(
                                base: left,
                                key: Expr(
                                    .literal(.int($0 + 1)),
                                    line: left.line)),
                            line: left.line)
                    }
                default:
                    return nil
                }
            }
            if negated {
                return components.indices.flatMap {
                    membershipConstraints(
                        negated: true,
                        left: components[$0],
                        right: factors[$0])
                }
            }
            return crossAlternatives(
                components.indices.map {
                    membershipConstraints(
                        negated: false,
                        left: components[$0],
                        right: factors[$0])
                }) ?? [([], [:])]
        }
        guard case .arrayLiteral(let elements) = left.kind
        else { return nil }
        switch domain.kind {
        case .setLiteral(let setElements):
            var tuples: [[Expr]] = []
            for element in setElements {
                guard case .arrayLiteral(let components)
                    = element.kind
                else { return nil }
                tuples.append(components)
            }
            if negated {
                // Not equal to any tuple in the set:
                // for each, some component differs (a
                // tuple of another arity differs
                // automatically).
                let perTuple = tuples.map { tuple in
                    tuple.count == elements.count
                        ? elements.indices.flatMap {
                            comparisonConstraints(
                                op: .notEqual,
                                left: elements[$0],
                                right: tuple[$0])
                        }
                        : [(
                            constraints: [LinearConstraint](),
                            variables:
                                [String: ProofVariable]())]
                }
                return crossAlternatives(perTuple)
                    ?? [([], [:])]
            }
            var alternatives: [(
                constraints: [LinearConstraint],
                variables: [String: ProofVariable]
            )] = []
            for tuple in tuples
            where tuple.count == elements.count {
                guard let crossed = crossAlternatives(
                    elements.indices.map {
                        comparisonConstraints(
                            op: .equal,
                            left: elements[$0],
                            right: tuple[$0])
                    })
                else { return [([], [:])] }
                alternatives += crossed
                if alternatives.count > 256 {
                    return [([], [:])]
                }
            }
            return alternatives.isEmpty
                ? infeasible : alternatives
        case .identifier(let name)
            where ["Nat", "Int"].contains(name):
            // A tuple is a function, not an integer.
            return negated ? [([], [:])] : infeasible
        case .binary(.range, _, _):
            return negated ? [([], [:])] : infeasible
        default:
            return nil
        }
    }

    /// The component tuples of a finite tuple-binder
    /// domain: a set literal of tuples, a product of
    /// finite factors, or a constant set of tuples.
    /// Nil when the domain is not finite in that shape
    /// (the quantified leaf then stays uninterpreted).
    func tupleDomainInstances(
        domain: Expr, arity: Int
    ) -> [[Expr]]? {
        var domain = domain
        while case .label(_, let body) = domain.kind {
            domain = body
        }
        switch domain.kind {
        case .setLiteral(let elements):
            var tuples: [[Expr]] = []
            for element in elements {
                guard case .arrayLiteral(let components)
                    = element.kind,
                    components.count == arity
                else { return nil }
                tuples.append(components)
            }
            return tuples
        case .binary(.product, _, _):
            guard let factors = productFactors(domain),
                  factors.count == arity
            else { return nil }
            var tuples: [[Expr]] = [[]]
            for factor in factors {
                guard let values = finiteDomain(of: factor)
                else { return nil }
                tuples = tuples.flatMap { tuple in
                    values.map {
                        tuple + [Expr(
                            .literal($0), line: domain.line)]
                    }
                }
                if tuples.count > 64 { return nil }
            }
            return tuples
        default:
            guard let values = finiteDomain(of: domain)
            else { return nil }
            var tuples: [[Expr]] = []
            for value in values {
                guard case .array(let components) = value,
                      components.count == arity
                else { return nil }
                tuples.append(components.map {
                    Expr(.literal($0), line: domain.line)
                })
            }
            return tuples
        }
    }

    func membershipConstraints(
        negated: Bool, left: Expr, right: Expr
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        if let tuple = tupleMembershipConstraints(
            negated: negated, left: left, right: right) {
            return tuple
        }
        if let sequence = seqMembershipConstraints(
            negated: negated, left: left, right: right) {
            return sequence
        }
        // Set algebra decomposes over its sides, in
        // whichever polarity the leaf asserts: in a union
        // is in a side, out of a union is out of both,
        // and dually for intersection and difference.
        var set = right
        while case .label(_, let body) = set.kind {
            set = body
        }
        switch set.kind {
        case .binary(.union, let first, let second):
            if negated {
                return crossAlternatives([
                    membershipConstraints(
                        negated: true, left: left, right: first),
                    membershipConstraints(
                        negated: true, left: left, right: second),
                ]) ?? [([], [:])]
            }
            return membershipConstraints(
                    negated: false, left: left, right: first)
                + membershipConstraints(
                    negated: false, left: left, right: second)
        case .binary(.intersect, let first, let second):
            if negated {
                return membershipConstraints(
                        negated: true, left: left, right: first)
                    + membershipConstraints(
                        negated: true, left: left, right: second)
            }
            return crossAlternatives([
                membershipConstraints(
                    negated: false, left: left, right: first),
                membershipConstraints(
                    negated: false, left: left, right: second),
            ]) ?? [([], [:])]
        case .binary(.setMinus, let first, let second):
            if negated {
                return membershipConstraints(
                        negated: true, left: left, right: first)
                    + membershipConstraints(
                        negated: false, left: left, right: second)
            }
            return crossAlternatives([
                membershipConstraints(
                    negated: false, left: left, right: first),
                membershipConstraints(
                    negated: true, left: left, right: second),
            ]) ?? [([], [:])]
        default:
            break
        }
        guard let form = linearForm(left) else { return [([], [:])] }
        func withSide(
            _ alternatives: [[LinearConstraint]]
        ) -> [(constraints: [LinearConstraint],
               variables: [String: ProofVariable])] {
            guard let crossed = crossSide(form.side, alternatives)
            else { return [([], [:])] }
            return crossed.map { ($0, form.variables) }
        }
        switch right.kind {
        case .binary(.range, let low, let high):
            // Linear bounds, not just constants: the
            // range premise an element reading needs is
            // `i \in 1..Len(s)`, whose high bound is a
            // length form.
            guard let lowForm = linearForm(low),
                  let highForm = linearForm(high),
                  let aboveLow = combined(form, lowForm, sign: -1),
                  let belowHigh = combined(
                    form, highForm, sign: -1)
            else { return [([], [:])] }
            func alternative(
                _ constraints: [LinearConstraint],
                _ sides: [[[LinearConstraint]]]
            ) -> [(constraints: [LinearConstraint],
                   variables: [String: ProofVariable])] {
                var crossed: [[LinearConstraint]]? = [[]]
                for side in sides {
                    crossed = crossed.flatMap {
                        crossSide($0, side)
                    }
                }
                guard let crossed else { return [([], [:])] }
                let variables = form.variables
                    .merging(lowForm.variables) {
                        first, _ in first
                    }
                    .merging(highForm.variables) {
                        first, _ in first
                    }
                return crossed.map {
                    ($0 + constraints, variables)
                }
            }
            if negated {
                // form < low  or  form > high
                return alternative(
                    [LinearConstraint(
                        coefficients: aboveLow.form.coefficients,
                        rhs: -1 - aboveLow.form.constant)],
                    [form.side, lowForm.side])
                    + alternative(
                        [LinearConstraint(
                            coefficients:
                                belowHigh.form.coefficients
                                .mapValues { -$0 },
                            rhs: belowHigh.form.constant - 1)],
                        [form.side, highForm.side])
            }
            return alternative(
                [
                    LinearConstraint(
                        coefficients: belowHigh.form.coefficients,
                        rhs: -belowHigh.form.constant),
                    LinearConstraint(
                        coefficients: aboveLow.form.coefficients
                            .mapValues { -$0 },
                        rhs: aboveLow.form.constant),
                ],
                [form.side, lowForm.side, highForm.side])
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
                return withSide([
                    [LinearConstraint(
                        coefficients: form.form.coefficients,
                        rhs: value - 1 - form.form.constant)],
                    [LinearConstraint(
                        coefficients: form.form.coefficients
                            .mapValues { -$0 },
                        rhs: form.form.constant - value - 1)],
                ])
            }
            return withSide(values.map { value in
                [
                    LinearConstraint(
                        coefficients: form.form.coefficients,
                        rhs: value - form.form.constant),
                    LinearConstraint(
                        coefficients: form.form.coefficients
                            .mapValues { -$0 },
                        rhs: form.form.constant - value),
                ]
            })
        case .identifier(let name)
            where ["Nat", "Int"].contains(name):
            // An integer form is in Int; Nat adds
            // form >= 0. The negated forms are what a
            // membership goal (`x \in Nat` under
            // `x >= 3`, a WITNESS membership) negates
            // to: form <= -1, and infeasible for Int.
            if name == "Nat" {
                if negated {
                    return withSide([[LinearConstraint(
                        coefficients: form.form.coefficients,
                        rhs: -1 - form.form.constant)]])
                }
                return withSide([[LinearConstraint(
                    coefficients: form.form.coefficients
                        .mapValues { -$0 },
                    rhs: form.form.constant)]])
            }
            if negated {
                return withSide([[LinearConstraint(
                    coefficients: [:], rhs: -1)]])
            }
            return withSide([[]])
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
        for action: AnalyzedAction,
        onlyArguments: [[Value]]? = nil
    ) -> ProofCounterexample? {
        let operatorsByName = model.operatorsByName
        // Invariant branches are shared across paths,
        // parameter combinations, and actions.
        if invariantBranchCache == nil {
            var branches: [[Expr]] = [[]]
            var failure: String?
            for predicate in predicates {
                guard let predicateBranches = dnf(
                    predicate.expanded, negated: false)
                else {
                    failure = "invariant '\(predicate.name)' has "
                        + "too many disjunctive branches"
                    break
                }
                branches = branches.flatMap { existing in
                    predicateBranches.map { existing + $0 }
                }
                if branches.count > 256 {
                    failure = "the invariant conjunction has too "
                        + "many disjunctive branches"
                    break
                }
            }
            invariantBranchCache = (
                branches,
                branchSyntacticFacts(branches),
                failure)
        }
        let invariantBranches = invariantBranchCache!.branches
        let invariantBranchFacts = invariantBranchCache!.facts
        if let failure = invariantBranchCache!.failure {
            recordUndecided(failure, obligation: action.name)
            return nil
        }
        for arguments in onlyArguments
            ?? argumentCombinations(action.parameters) {
            let parameterValues = Dictionary(
                uniqueKeysWithValues: zip(
                    action.parameters.map(\.name), arguments))
            for path in action.paths {
                if let counterexample = branchCounterexample(
                    action: action, path: path, arguments: arguments,
                    parameterValues: parameterValues,
                    invariantBranches: invariantBranches,
                    invariantBranchFacts: invariantBranchFacts,
                    operatorsByName: operatorsByName)
                {
                    return counterexample
                }
                if provedOnly || workBudgetExceeded,
                   undecided != nil {
                    return nil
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
        invariantBranchFacts: [(
            facts: [FormKey: FormInterval], contradictory: Bool
        )],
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
                        Expr(.literal($0), line: expression.line, column: expression.column)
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

        // A path whose every guard branch already
        // contradicts itself has no step (the unrolled
        // `while let` depths past the first guard on
        // `nil != nil`): skip preparing its after-state
        // and negated branches entirely.
        let guardBranchFacts = branchSyntacticFacts(
            guardBranches)
        if guardBranchFacts.allSatisfy(\.contradictory) {
            return nil
        }

        // The after-state reading of each predicate: substitute
        // assignments (non-relational) or prime the variables
        // (relational, with assignment equalities added below).
        // A step goal replaces the preserved predicates: the
        // before predicates are assumptions, and only the
        // goal must hold after the step.
        var afterPredicates: [Expr] = []
        for predicate in stepGoal.map({ [$0] }) ?? predicates {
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

        // The negated goal branches depend only on the
        // after predicates; computing them inside the
        // branch loops repeated the same DNF per
        // combination. A failure is still reported at the
        // point the loop first reaches it.
        let negatedBranchSets = afterPredicates.map {
            dnf($0, negated: true)
        }
        // Charge this path's branch combinations against
        // the work budget before preparing their facts.
        let combinations = invariantBranches.count
            * guardBranches.count
            * negatedBranchSets.reduce(0) {
                $0 + ($1?.count ?? 0)
            }
        remainingWork -= combinations
        if remainingWork < 0 {
            workBudgetExceeded = true
            undecided = (
                reason: "the proof search exceeded its work "
                    + "budget of \(Self.workBudget) branch "
                    + "combinations "
                    + "(a while-unrolled invariant multiplies "
                    + "branches by paths); the obligation is "
                    + "neither proved nor refuted",
                obligation: action.name)
            return nil
        }
        // Interval facts per branch group, computed once:
        // the combination loops below merge these instead
        // of rescanning every conjunct per combination.
        let relationalFacts = syntacticFacts(
            assumptions: relationalConjuncts)
        let negatedBranchFactSets = negatedBranchSets.map {
            $0.map { branchSyntacticFacts($0) }
        }
        for (invariantIndex, invariantBranch)
            in invariantBranches.enumerated() {
            for (guardIndex, guardBranch)
                in guardBranches.enumerated() {
                let baseFacts = mergedSyntacticFacts([
                    invariantBranchFacts[invariantIndex],
                    guardBranchFacts[guardIndex],
                    relationalFacts,
                ])
                for (index, negatedBranches)
                    in negatedBranchSets.enumerated() {
                    guard let negatedBranches,
                          let negatedBranchFacts =
                            negatedBranchFactSets[index]
                    else {
                        recordUndecided(
                            "the negated invariant has too many "
                                + "disjunctive branches",
                            obligation: action.name)
                        return nil
                    }
                    // Syntactic fast path: the after-state
                    // predicate already follows from the
                    // invariant/guard conjuncts (an unchanged
                    // variable, a guard's monotonicity, a
                    // variant bound against its binding), so
                    // no negated branch of it can hold.
                    if syntacticallyImplies(
                        facts: baseFacts.facts,
                        contradictory: baseFacts.contradictory,
                        goal: afterPredicates[index])
                    {
                        continue
                    }
                    for (negatedIndex, negatedBranch)
                        in negatedBranches.enumerated() {
                        // A combination whose interval facts
                        // already contradict each other is
                        // infeasible -- no step satisfies the
                        // invariant branch, the guards, and
                        // this negated branch together (the
                        // unrolled invariant's branch fixes
                        // the loop count, and only the
                        // matching negated branch agrees).
                        // Extraction would find the same
                        // contradiction constraint by
                        // constraint; merging the precomputed
                        // facts finds it without extracting
                        // a hundred conjuncts per combination.
                        if mergedSyntacticFacts([
                            baseFacts,
                            negatedBranchFacts[negatedIndex],
                        ]).contradictory {
                            continue
                        }
                        let conjuncts = invariantBranch + guardBranch
                            + relationalConjuncts + negatedBranch
                        if let counterexample = solveBranch(
                            conjuncts: conjuncts, action: action,
                            arguments: arguments)
                        {
                            return counterexample
                        }
                        if provedOnly, undecided != nil {
                            return nil
                        }
                    }
                }
            }
        }
        return nil
    }

    // MARK: - All-elements bounds

    /// The product of two extraction alternative lists:
    /// every pairing, constraints concatenated. Past the
    /// cap the whole conjunct is dropped to one
    /// unconstrained alternative, which only enlarges
    /// the system (sound for a hypothesis and for a
    /// negated goal alike).
    func crossAlternatives(
        _ left: [(constraints: [LinearConstraint],
                  variables: [String: ProofVariable])],
        _ right: [(constraints: [LinearConstraint],
                   variables: [String: ProofVariable])]
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        guard left.count * right.count <= 1024
        else { return [([], [:])] }
        return left.flatMap { first in
            right.map { second in
                (
                    first.constraints + second.constraints,
                    first.variables.merging(second.variables) {
                        existing, _ in existing
                    })
            }
        }
    }

    /// The linear bound an `allSatisfy` predicate states
    /// about one element: `coefficient * element + rest`
    /// compared against zero by `op`, where `rest` is
    /// the predicate's difference with the element read
    /// as zero. Nil outside the fragment (a non-linear
    /// or non-comparison predicate, or a rest the linear
    /// fragment cannot read): the conjunct is then
    /// dropped, which only enlarges the system.
    func allSatisfyShape(
        predicate: Expr
    ) -> (op: BinaryOperator, coefficient: Int,
          rest: LinearResult)? {
        guard let bound = allSatisfyBoundShape(predicate)
        else { return nil }
        let (coefficient, op, left, right) = bound
        let zero = Expr(.literal(.int(0)), line: predicate.line)
        guard let leftForm = linearForm(substituting(
                left, assignments: [("$0", zero)])),
              let rightForm = linearForm(substituting(
                right, assignments: [("$0", zero)])),
              let rest = combined(leftForm, rightForm, sign: -1)
        else { return nil }
        return (op, coefficient, rest)
    }

    /// A structural key for an expression, ignoring
    /// source lines: the hypothesis
    /// `balances.values.allSatisfy { $0 >= 0 }` and the
    /// negated goal over an updated dictionary recurse
    /// to the same `balances.values` reading written on
    /// different lines, and their generic elements must
    /// be the same proof variable.
    func canonicalExpressionKey(_ expression: Expr) -> String {
        func key(_ expr: Expr) -> String {
            canonicalExpressionKey(expr)
        }
        switch expression.kind {
        case .literal(let value):
            return "literal(\(value))"
        case .identifier(let name):
            return "identifier(\(name))"
        case .memberAccess(let typeName, let caseName):
            return "memberAccess(\(typeName ?? ""),\(caseName))"
        case .unary(let op, let inner):
            return "unary(\(op),\(key(inner)))"
        case .binary(let op, let left, let right):
            return "binary(\(op),\(key(left)),\(key(right)))"
        case .dictionaryLiteral(let entries):
            return "dictionaryLiteral("
                + entries.map {
                    "\(key($0.key)):\(key($0.value))"
                }.joined(separator: ",") + ")"
        case .index(let base, let index):
            return "index(\(key(base)),\(key(index)))"
        case .dictionaryUpdate(let base, let index, let value):
            return "dictionaryUpdate(\(key(base)),"
                + "\(key(index)),\(key(value)))"
        case .nilLiteral:
            return "nil"
        case .coalesce(let left, let right):
            return "coalesce(\(key(left)),\(key(right)))"
        case .unwrap(let inner):
            return "unwrap(\(key(inner)))"
        case .arrayLiteral(let elements):
            return "arrayLiteral("
                + elements.map(key).joined(separator: ",")
                + ")"
        case .setLiteral(let elements):
            return "setLiteral("
                + elements.map(key).joined(separator: ",")
                + ")"
        case .member(let base, let name):
            return "member(\(key(base)),\(name))"
        case .call(let base, let method, let arguments):
            return "call(\(key(base)),\(method),"
                + arguments.map(key).joined(separator: ",")
                + ")"
        case .allSatisfy(let base, let predicate):
            return "allSatisfy(\(key(base)),\(key(predicate)))"
        case .append(let base, let element):
            return "append(\(key(base)),\(key(element)))"
        case .tail(let base):
            return "tail(\(key(base)))"
        case .arrayUpdate(let base, let index, let value):
            return "arrayUpdate(\(key(base)),"
                + "\(key(index)),\(key(value)))"
        case .setInsert(let base, let element):
            return "setInsert(\(key(base)),\(key(element)))"
        case .setRemove(let base, let element):
            return "setRemove(\(key(base)),\(key(element)))"
        case .conditional(let condition, let then, let otherwise):
            return "conditional(\(key(condition)),"
                + "\(key(then)),\(key(otherwise)))"
        case .functionCall(let name, let arguments):
            return "functionCall(\(name),"
                + arguments.map { key($0.value) }
                    .joined(separator: ",") + ")"
        case .prime(let inner):
            return "prime(\(key(inner)))"
        case .label(let name, let body):
            return "label(\(name),\(key(body)))"
        default:
            // TLA+ constructs: the kind description with
            // source positions stripped.
            return strippingLineAndNameIDAnnotations(
                "\(expression.kind)")
        }
    }

    /// The generic element of a collection expression
    /// under one predicate: an abstract proof variable
    /// keyed by both, so the hypothesis
    /// `queue.allSatisfy { $0 >= 0 }` bounds exactly the
    /// variable the negated goal's "some old element
    /// violates" case reads. A different predicate keys
    /// a different variable (sharing one across bounds
    /// would be unsound); the branch post-processing
    /// bounds it from the hypothesis instead.
    func genericElementForm(
        base: Expr, predicate: Expr
    ) -> LinearResult {
        let key = "allSatisfyElement\u{3}"
            + canonicalExpressionKey(base)
            + "\u{3}" + canonicalExpressionKey(predicate)
        return (
            LinearForm(coefficients: [key: 1]),
            [key: ProofVariable(
                stateName: "", dictionaryKey: nil,
                after: false, kind: .abstract)],
            [[]])
    }

    /// Constraints stating one element form satisfies
    /// (or, negated, violates) an `allSatisfy` bound.
    func allSatisfyBoundAlternatives(
        shape: (op: BinaryOperator, coefficient: Int,
                rest: LinearResult),
        element: LinearResult, negated: Bool
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        guard let scaled = element.form.scaled(
                by: shape.coefficient),
              let form = scaled.adding(shape.rest.form, sign: 1),
              let side = crossSide(element.side, shape.rest.side)
        else { return [([], [:])] }
        let combinedForm: LinearResult = (
            form,
            element.variables.merging(shape.rest.variables) {
                first, _ in first
            },
            side)
        let zero: LinearResult = (LinearForm(), [:], [[]])
        let op: BinaryOperator
        if !negated {
            op = shape.op
        } else {
            // The violation is the flipped comparison;
            // equality and disequality flip to each other.
            switch shape.op {
            case .less: op = .greaterOrEqual
            case .lessOrEqual: op = .greater
            case .greater: op = .lessOrEqual
            case .greaterOrEqual: op = .less
            case .equal: op = .notEqual
            case .notEqual: op = .equal
            default: return [([], [:])]
            }
        }
        return formComparisonConstraints(
            op: op, leftForm: combinedForm, rightForm: zero)
    }

    /// An `allSatisfy` conjunct, holding or negated.
    ///
    /// Holding, it bounds the collection's generic
    /// element, each known dictionary entry, and (for a
    /// constant bound) the element sum against the
    /// count; over a derived collection it recurses to
    /// the parts every element comes from (an append's
    /// old elements and new element, a concat's sides),
    /// so an invariant carried through an action closes
    /// against the before-state hypothesis.
    ///
    /// Negated, some element violates: the alternatives
    /// are the places that element can come from (an old
    /// element, the appended or inserted value, a
    /// literal's element, an updated entry), each
    /// carrying the flipped bound. A case the fragment
    /// cannot read stays as an unconstrained alternative
    /// rather than being dropped, which would invent a
    /// proof.
    func allSatisfyConstraints(
        base: Expr, predicate: Expr, negated: Bool
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        guard let shape = allSatisfyShape(predicate: predicate)
        else { return [([], [:])] }
        func bound(
            _ element: LinearResult
        ) -> [(constraints: [LinearConstraint],
               variables: [String: ProofVariable])] {
            allSatisfyBoundAlternatives(
                shape: shape, element: element,
                negated: negated)
        }
        func generic(
            _ collection: Expr
        ) -> [(constraints: [LinearConstraint],
               variables: [String: ProofVariable])] {
            bound(genericElementForm(
                base: collection, predicate: predicate))
        }
        func recurse(
            _ collection: Expr
        ) -> [(constraints: [LinearConstraint],
               variables: [String: ProofVariable])] {
            allSatisfyConstraints(
                base: collection, predicate: predicate,
                negated: negated)
        }
        switch base.kind {
        case .append(let inner, let element),
             .setInsert(let inner, let element):
            // Every element is an old element or the new
            // one.
            if negated {
                var alternatives = generic(inner)
                if let form = linearForm(element) {
                    alternatives += bound(form)
                } else {
                    alternatives.append(([], [:]))
                }
                return alternatives
            }
            guard let form = linearForm(element)
            else { return recurse(inner) }
            return crossAlternatives(recurse(inner), bound(form))
        case .tail(let inner), .setRemove(let inner, _):
            // A subset: holding bounds only its own
            // generic element, but a violating element
            // was already there.
            return negated ? generic(inner) : generic(base)
        case .arrayUpdate(let inner, _, let value):
            // The violating element is an old element or
            // the written value; holding bounds the
            // written value and the updated generic
            // element (the overwritten old element may
            // have violated).
            if negated {
                var alternatives = generic(inner)
                if let form = linearForm(value) {
                    alternatives += bound(form)
                } else {
                    alternatives.append(([], [:]))
                }
                return alternatives
            }
            guard let form = linearForm(value)
            else { return generic(base) }
            return crossAlternatives(generic(base), bound(form))
        case .binary(.concat, let left, let right):
            // A concat: every element comes from a side.
            if negated {
                return recurse(left) + recurse(right)
            }
            return crossAlternatives(
                recurse(left), recurse(right))
        case .conditional(let condition, let then, let otherwise):
            // Either way the chosen side carries the
            // bound (or the violation).
            return crossAlternatives(
                    extractConstraints(condition), recurse(then))
                + crossAlternatives(
                    extractNegated(condition), recurse(otherwise))
        case .arrayLiteral(let elements),
             .setLiteral(let elements):
            if negated {
                if elements.isEmpty {
                    // No element can violate: infeasible.
                    return [([LinearConstraint(
                        coefficients: [:], rhs: -1)], [:])]
                }
                var alternatives: [(
                    constraints: [LinearConstraint],
                    variables: [String: ProofVariable]
                )] = []
                for element in elements {
                    if let form = linearForm(element) {
                        alternatives += bound(form)
                    } else {
                        alternatives.append(([], [:]))
                    }
                }
                return alternatives
            }
            var alternatives: [(
                constraints: [LinearConstraint],
                variables: [String: ProofVariable]
            )] = [([], [:])]
            for element in elements {
                guard let form = linearForm(element)
                else { continue }
                alternatives = crossAlternatives(
                    alternatives, bound(form))
            }
            return alternatives
        case .member(let inner, "values"):
            if negated {
                if case .dictionaryUpdate(
                        let dictionary, _, let value) = inner.kind {
                    var alternatives = recurse(Expr(
                        .member(base: dictionary, name: "values"),
                        line: base.line, column: base.column))
                    if let form = linearForm(value) {
                        alternatives += bound(form)
                    } else {
                        alternatives.append(([], [:]))
                    }
                    return alternatives
                }
                return generic(base)
            }
            return allSatisfyValuesConstraints(
                base: base, inner: inner,
                predicate: predicate, shape: shape)
        default:
            break
        }
        if negated {
            return generic(base)
        }
        return allSatisfyCollectionConstraints(
            base: base, predicate: predicate, shape: shape)
    }

    /// A holding `allSatisfy` over a collection the
    /// recursion does not decompose: the generic element
    /// bound, plus the element-sum-against-count
    /// relation for a constant bound.
    func allSatisfyCollectionConstraints(
        base: Expr, predicate: Expr,
        shape: (op: BinaryOperator, coefficient: Int,
                rest: LinearResult)
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        let generic = allSatisfyBoundAlternatives(
            shape: shape,
            element: genericElementForm(
                base: base, predicate: predicate),
            negated: false)
        guard let sumRelation = allSatisfySumRelation(
            base: base, shape: shape)
        else { return generic }
        return crossAlternatives(generic, sumRelation)
    }

    /// A holding `balances.values.allSatisfy { ... }`:
    /// the generic value bound, every known entry's
    /// bound, and the total-against-count relation.
    func allSatisfyValuesConstraints(
        base: Expr, inner: Expr, predicate: Expr,
        shape: (op: BinaryOperator, coefficient: Int,
                rest: LinearResult)
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])] {
        var alternatives = allSatisfyBoundAlternatives(
            shape: shape,
            element: genericElementForm(
                base: base, predicate: predicate),
            negated: false)
        if let keys = dictionaryKeys(of: inner),
           keys.count <= 64 {
            for key in keys {
                let entry = Expr(
                    .index(
                        base: inner,
                        key: Expr(.literal(key), line: base.line, column: base.column)),
                    line: base.line, column: base.column)
                guard let form = linearForm(entry)
                else { continue }
                alternatives = crossAlternatives(
                    alternatives,
                    allSatisfyBoundAlternatives(
                        shape: shape, element: form,
                        negated: false))
            }
        }
        if let sumRelation = allSatisfySumRelation(
            base: base, shape: shape) {
            alternatives = crossAlternatives(
                alternatives, sumRelation)
        }
        return alternatives
    }

    /// The element-sum-against-count consequence of a
    /// constant all-elements bound: `a * e + r >= 0` for
    /// every element sums to `a * sum + r * count >= 0`
    /// (strict comparisons keep their unit per element).
    /// Nil when the bound reads state, the sum or count
    /// is outside the fragment, or the comparison is a
    /// disequality.
    func allSatisfySumRelation(
        base: Expr,
        shape: (op: BinaryOperator, coefficient: Int,
                rest: LinearResult)
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])]? {
        guard shape.rest.form.isConstant,
              let sum = elementSumForm(base, after: false)
        else { return nil }
        let count: LinearResult
        if let length = lengthForm(base, after: false) {
            count = length
        } else if case .member(let inner, "values") = base.kind,
                  let keys = dictionaryKeys(of: inner) {
            count = (LinearForm(constant: keys.count), [:], [[]])
        } else {
            return nil
        }
        let rest = shape.rest.form.constant
        // The relation is `a * sum + (r + adjust) * count
        // >= 0`, or the mirrored `<= 0`, or both for
        // equality.
        let relations: [(adjust: Int, greaterOrEqual: Bool)]
        switch shape.op {
        case .greaterOrEqual:
            relations = [(0, true)]
        case .greater:
            relations = [(-1, true)]
        case .lessOrEqual:
            relations = [(0, false)]
        case .less:
            relations = [(1, false)]
        case .equal:
            relations = [(0, true), (0, false)]
        default:
            return nil
        }
        var alternatives: [(
            constraints: [LinearConstraint],
            variables: [String: ProofVariable]
        )] = [([], [:])]
        for relation in relations {
            guard let scaledSum = sum.form.scaled(
                    by: shape.coefficient),
                  let scaledCount = count.form.scaled(
                    by: rest + relation.adjust),
                  let form = scaledSum.adding(
                    scaledCount, sign: 1),
                  let side = crossSide(sum.side, count.side)
            else { return nil }
            let constraint = relation.greaterOrEqual
                ? LinearConstraint(
                    coefficients: form.coefficients
                        .mapValues { -$0 },
                    rhs: form.constant)
                : LinearConstraint(
                    coefficients: form.coefficients,
                    rhs: -form.constant)
            let variables = sum.variables.merging(
                count.variables) { first, _ in first }
            alternatives = crossAlternatives(
                alternatives,
                side.map { ($0 + [constraint], variables) })
        }
        return alternatives
    }

    /// Bounds the branch's other readings of a
    /// collection from its holding `allSatisfy`
    /// conjuncts: element-index variables (a tail's
    /// head, an update's old element), dictionary entry
    /// variables under a values bound, generic elements
    /// keyed by a different predicate, and contained
    /// elements (`queue.contains(x)`, `x \in pending`).
    /// Extraction is conjunct-local, so without this
    /// pass a consume step could not use
    /// `queue.allSatisfy { $0 >= 0 }` to bound the head
    /// it adds to `received`. Every added constraint
    /// holds of the real elements, so infeasibility
    /// stays a proof; a disequality bound splits the
    /// alternatives, capped like the branch product.
    func boundingAllSatisfyElements(
        conjuncts: [Expr],
        alternatives: [(constraints: [LinearConstraint],
                        variables: [String: ProofVariable])]
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])]? {
        struct Bound {
            var base: Expr
            var shape: (op: BinaryOperator, coefficient: Int,
                        rest: LinearResult)
            var name: String
            var after: Bool
            var dictionaryKey: Value?
            var values: Bool
        }
        var bounds: [Bound] = []
        for conjunct in conjuncts {
            var leaf = conjunct
            while case .label(_, let body) = leaf.kind {
                leaf = body
            }
            guard case .allSatisfy(let base, let predicate) =
                    leaf.kind,
                  let shape = allSatisfyShape(
                    predicate: predicate)
            else { continue }
            // The state variable (and entry, for a
            // dictionary of collections) the bound is
            // over, when it is a plain reading.
            var target = base
            var after = false
            if case .prime(let inner) = target.kind {
                target = inner
                after = true
            }
            switch target.kind {
            case .identifier(let name):
                bounds.append(Bound(
                    base: base, shape: shape, name: name,
                    after: after, dictionaryKey: nil,
                    values: false))
            case .member(let inner, "values"):
                var dictionary = inner
                var dictionaryAfter = after
                if case .prime(let primed) = dictionary.kind {
                    dictionary = primed
                    dictionaryAfter = true
                }
                if case .identifier(let name) = dictionary.kind {
                    bounds.append(Bound(
                        base: base, shape: shape, name: name,
                        after: dictionaryAfter,
                        dictionaryKey: nil, values: true))
                }
            case .index(let inner, let key):
                if case .identifier(let name) = inner.kind,
                   case .literal(let value) = key.kind {
                    bounds.append(Bound(
                        base: base, shape: shape, name: name,
                        after: after, dictionaryKey: value,
                        values: false))
                }
            default:
                break
            }
        }
        guard !bounds.isEmpty else { return alternatives }
        // Contained elements of a bounded collection.
        var contained: [(name: String, after: Bool,
                         form: LinearResult)] = []
        for conjunct in conjuncts {
            var leaf = conjunct
            while case .label(_, let body) = leaf.kind {
                leaf = body
            }
            let element: Expr?
            let collection: Expr?
            switch leaf.kind {
            case .call(let base, "contains", let arguments)
                where arguments.count == 1:
                collection = base
                element = arguments[0]
            case .binary(.membership, let item, let set):
                collection = set
                element = item
            default:
                collection = nil
                element = nil
            }
            guard let collection, let element else { continue }
            var target = collection
            var after = false
            if case .prime(let inner) = target.kind {
                target = inner
                after = true
            }
            guard case .identifier(let name) = target.kind,
                  let form = linearForm(element)
            else { continue }
            contained.append((name, after, form))
        }
        var result = alternatives
        for bound in bounds {
            var next: [(
                constraints: [LinearConstraint],
                variables: [String: ProofVariable]
            )] = []
            let genericPrefix = "allSatisfyElement\u{3}"
                + canonicalExpressionKey(bound.base) + "\u{3}"
            for alternative in result {
                var elementForms: [LinearResult] = []
                for (key, variable) in alternative.variables {
                    let isElementReading: Bool
                    if bound.values {
                        isElementReading =
                            variable.kind == .integer
                            && variable.stateName == bound.name
                            && variable.after == bound.after
                            && variable.dictionaryKey != nil
                    } else {
                        isElementReading =
                            variable.kind == .element
                            && variable.stateName == bound.name
                            && variable.after == bound.after
                            && variable.dictionaryKey
                                == bound.dictionaryKey
                    }
                    if isElementReading
                        || key.hasPrefix(genericPrefix) {
                        elementForms.append((
                            LinearForm(coefficients: [key: 1]),
                            [key: variable], [[]]))
                    }
                }
                for entry in contained
                where !bound.values
                    && entry.name == bound.name
                    && entry.after == bound.after {
                    elementForms.append(entry.form)
                }
                var crossed = [alternative]
                for form in elementForms {
                    crossed = crossAlternatives(
                        crossed,
                        allSatisfyBoundAlternatives(
                            shape: bound.shape, element: form,
                            negated: false))
                }
                next += crossed
                if next.count > 256 { return nil }
            }
            result = next
        }
        return result
    }

    /// Bounds element readings (`Head(s)`, `s[i]`) from
    /// a holding `Seq(S)` membership of their sequence.
    /// Extraction is conjunct-local, so without this
    /// pass `s \in Seq(Nat)` beside `Len(s) >= 1` could
    /// not bound the head a consume step adds to a
    /// total, and `i \in 1..Len(s)` could not bound
    /// `s[i]`. The bound enters as a split -- the index
    /// is below the sequence, past its end, or the
    /// element is in `S` -- so it is only usable under
    /// a range premise the branch actually carries:
    /// without one the out-of-range alternatives stay
    /// feasible and nothing is claimed, which is the
    /// honest reading of TLA+'s unspecified out-of-range
    /// element. The membership may be a conjunct
    /// outright, transferred across an equality, widened
    /// along the element sets the fragment orders, or
    /// derived through a closure shape (tail, append
    /// with its element in `S`, concat, SubSeq,
    /// conditional, tuple literal) from memberships the
    /// branch carries. A concat/SubSeq reading also
    /// records the component readings it decomposes
    /// into, each bounded under its own range split, so
    /// `Head(SubSeq(s, 2, 3))` is bounded through `s[2]`
    /// only when the branch puts 2 inside `s`. Past the
    /// alternative cap, contradictory combinations are
    /// pruned instead of giving up.
    func boundingSeqElements(
        conjuncts: [Expr],
        alternatives: [(constraints: [LinearConstraint],
                        variables: [String: ProofVariable])]
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])]? {
        func unwrapped(_ expression: Expr) -> Expr {
            var result = expression
            while case .label(_, let body) = result.kind {
                result = body
            }
            return result
        }
        // Holding memberships: sequence memberships for
        // the bound, every membership for an append's
        // element premise, and equalities for transfer.
        var seqMemberships: [(base: Expr, elementSet: Expr)] = []
        var memberships: [(value: Expr, set: Expr)] = []
        var equalities: [(Expr, Expr)] = []
        for conjunct in conjuncts {
            let leaf = unwrapped(conjunct)
            switch leaf.kind {
            case .binary(.equal, let left, let right):
                equalities.append((left, right))
            case .binary(.membership, let left, let right):
                memberships.append((left, right))
                let domain = unwrapped(right)
                if case .functionCall("Seq", let arguments)
                        = domain.kind,
                   arguments.count == 1 {
                    seqMemberships.append(
                        (left, arguments[0].value))
                }
            default:
                break
            }
        }
        guard !seqMemberships.isEmpty else { return alternatives }
        // Element readings anywhere in the conjuncts,
        // outside a binder that could shadow their names.
        var readings: [(reading: Expr, base: Expr, index: Expr)] = []
        var seenReadings: Set<String> = []
        // Record a reading, plus the component readings
        // a concat/SubSeq reading decomposes into
        // (`seqElementForm`): the bound for `s[2]` is
        // what bounds `Head(SubSeq(s, 2, 3))` once the
        // decomposition equates them, and it enters
        // under its own range split, so a base index
        // past `Len(s)` still claims nothing.
        func addReading(
            _ reading: Expr, _ base: Expr, _ index: Expr
        ) {
            let key = canonicalExpressionKey(base)
                + "\u{3}" + canonicalExpressionKey(index)
            guard seenReadings.insert(key).inserted else {
                return
            }
            readings.append((reading, base, index))
            var sequence = unwrapped(base)
            var primed = false
            if case .prime(let inner) = sequence.kind {
                sequence = unwrapped(inner)
                primed = true
            }
            func wrapped(_ component: Expr) -> Expr {
                primed
                    ? Expr(.prime(component), line: component.line)
                    : component
            }
            func synthetic(_ component: Expr, _ at: Expr) {
                let componentBase = wrapped(component)
                addReading(
                    Expr(
                        .tlaIndex(base: componentBase, key: at),
                        line: index.line),
                    componentBase, at)
            }
            switch sequence.kind {
            case .binary(.concat, let first, let second):
                if case .literal(.int(let position)) = index.kind {
                    guard position >= 1, position <= 8
                    else { return }
                    synthetic(first, index)
                    for firstLength in 0..<position {
                        synthetic(
                            second,
                            Expr(
                                .literal(.int(
                                    position - firstLength)),
                                line: index.line))
                    }
                } else {
                    synthetic(first, index)
                    let length = Expr(
                        .functionCall(
                            name: "Len",
                            arguments: [CallArgument(
                                label: nil,
                                value: wrapped(first))]),
                        line: index.line)
                    synthetic(
                        second,
                        Expr(
                            .binary(.subtract, index, length),
                            line: index.line))
                }
            case .functionCall("SubSeq", let arguments)
                where arguments.count == 3:
                synthetic(
                    arguments[0].value,
                    subSeqBaseIndex(
                        from: wrapped(arguments[1].value),
                        index: index))
            default:
                break
            }
        }
        func collect(_ expression: Expr, bound: Set<String>) {
            let expr = unwrapped(expression)
            switch expr.kind {
            case .quantified(_, let binders, let body),
                 .functionConstructor(let binders, let body):
                for binder in binders {
                    collect(binder.domain, bound: bound)
                }
                collect(
                    body,
                    bound: bound.union(
                        binders.flatMap(\.boundNames)))
                return
            case .setBuilder(let element, let binders, let predicate):
                for binder in binders {
                    collect(binder.domain, bound: bound)
                }
                let inner = bound.union(
                    binders.flatMap(\.boundNames))
                collect(element, bound: inner)
                if let predicate { collect(predicate, bound: inner) }
                return
            case .choose(let binder, let body):
                collect(binder.domain, bound: bound)
                collect(
                    body,
                    bound: bound.union(binder.boundNames))
                return
            case .lambda(let parameters, let body):
                collect(body, bound: bound.union(parameters))
                return
            case .letIn(let bindings, let body):
                for binding in bindings {
                    collect(
                        binding.value,
                        bound: bound.union(binding.parameters))
                }
                collect(
                    body,
                    bound: bound.union(bindings.map(\.name)))
                return
            case .allSatisfy(let base, let predicate):
                collect(base, bound: bound)
                collect(predicate, bound: bound.union(["$0"]))
                return
            case .functionCall("Head", let arguments)
                where arguments.count == 1:
                let base = arguments[0].value
                let index = Expr(
                    .literal(.int(1)), line: expr.line, column: expr.column)
                if freeIdentifiers(base).isDisjoint(with: bound) {
                    addReading(expr, base, index)
                }
            case .tlaIndex(let base, let index):
                var isElementIndex = true
                if case .literal(let keyValue) = index.kind {
                    if case .int = keyValue {} else {
                        isElementIndex = false
                    }
                }
                if isElementIndex,
                   freeIdentifiers(base).isDisjoint(with: bound),
                   freeIdentifiers(index).isDisjoint(with: bound) {
                    addReading(expr, base, index)
                }
            default:
                break
            }
            for child in expressionChildren(of: expr) {
                collect(child, bound: bound)
            }
        }
        for conjunct in conjuncts { collect(conjunct, bound: []) }
        guard !readings.isEmpty else { return alternatives }

        func elementInSet(_ value: Expr, _ set: Expr) -> Bool {
            for membership in memberships
            where canonicalExpressionKey(membership.value)
                    == canonicalExpressionKey(value) {
                if canonicalExpressionKey(membership.set)
                        == canonicalExpressionKey(set) {
                    return true
                }
                if seqElementSupersets(membership.set).contains(
                    where: {
                        canonicalExpressionKey($0)
                            == canonicalExpressionKey(set)
                    }) {
                    return true
                }
            }
            // A constant element in a set the fragment
            // can decide outright.
            guard let form = linearForm(value),
                  form.form.isConstant
            else { return false }
            let constant = form.form.constant
            switch unwrapped(set).kind {
            case .identifier("Nat"):
                return constant >= 0
            case .identifier("Int"):
                return true
            case .binary(.range, let low, let high):
                guard let lowForm = linearForm(low),
                      lowForm.form.isConstant,
                      let highForm = linearForm(high),
                      highForm.form.isConstant
                else { return false }
                return constant >= lowForm.form.constant
                    && constant <= highForm.form.constant
            case .setLiteral(let elements):
                return elements.contains {
                    if case .literal(.int(let element)) = $0.kind {
                        return element == constant
                    }
                    return false
                }
            default:
                return false
            }
        }
        func derived(
            _ base: Expr, _ set: Expr, depth: Int
        ) -> Bool {
            guard depth <= 6 else { return false }
            let sequence = unwrapped(base)
            for membership in seqMemberships
            where canonicalExpressionKey(membership.base)
                    == canonicalExpressionKey(sequence) {
                if canonicalExpressionKey(membership.elementSet)
                        == canonicalExpressionKey(set) {
                    return true
                }
                if seqElementSupersets(membership.elementSet)
                    .contains(where: {
                        canonicalExpressionKey($0)
                            == canonicalExpressionKey(set)
                    }) {
                    return true
                }
            }
            for (left, right) in equalities {
                if canonicalExpressionKey(left)
                        == canonicalExpressionKey(sequence),
                   derived(right, set, depth: depth + 1) {
                    return true
                }
                if canonicalExpressionKey(right)
                        == canonicalExpressionKey(sequence),
                   derived(left, set, depth: depth + 1) {
                    return true
                }
            }
            switch sequence.kind {
            case .functionCall("Tail", let arguments)
                where arguments.count == 1:
                return derived(
                    arguments[0].value, set, depth: depth + 1)
            case .tail(let inner):
                return derived(inner, set, depth: depth + 1)
            case .functionCall("Append", let arguments)
                where arguments.count == 2:
                return derived(
                        arguments[0].value, set,
                        depth: depth + 1)
                    && elementInSet(arguments[1].value, set)
            case .append(let inner, let value):
                return derived(inner, set, depth: depth + 1)
                    && elementInSet(value, set)
            case .binary(.concat, let first, let second):
                return derived(first, set, depth: depth + 1)
                    && derived(second, set, depth: depth + 1)
            case .functionCall("SubSeq", let arguments)
                where arguments.count == 3:
                return derived(
                        arguments[0].value, set,
                        depth: depth + 1)
                    && linearForm(arguments[1].value) != nil
                    && linearForm(arguments[2].value) != nil
            case .conditional(_, let then, let other):
                return derived(then, set, depth: depth + 1)
                    && derived(other, set, depth: depth + 1)
            case .arrayLiteral(let elements):
                return elements.allSatisfy {
                    elementInSet($0, set)
                }
            case .arrayUpdate(let inner, _, let value):
                return derived(inner, set, depth: depth + 1)
                    && elementInSet(value, set)
            default:
                return false
            }
        }
        func readable(_ set: Expr) -> Bool {
            switch unwrapped(set).kind {
            case .identifier(let name):
                return ["Nat", "Int"].contains(name)
            case .binary(.range, let low, let high):
                return linearForm(low) != nil
                    && linearForm(high) != nil
            case .setLiteral(let elements):
                return elements.allSatisfy {
                    if case .literal(.int) = $0.kind {
                        return true
                    }
                    return false
                }
            case .binary(.union, let first, let second),
                 .binary(.intersect, let first, let second),
                 .binary(.setMinus, let first, let second):
                return readable(first) && readable(second)
            default:
                return false
            }
        }
        var elementSets: [Expr] = []
        var seenSets: Set<String> = []
        for membership in seqMemberships
        where seenSets.insert(
            canonicalExpressionKey(membership.elementSet)).inserted {
            elementSets.append(membership.elementSet)
        }
        var result = alternatives
        for reading in readings {
            for set in elementSets where readable(set)
                && derived(reading.base, set, depth: 0) {
                guard let indexForm = linearForm(reading.index),
                      let length = lengthForm(
                        reading.base, after: false),
                      let pastEnd = combined(
                        indexForm, length, sign: -1)
                else { continue }
                func splitAlternative(
                    _ constraint: LinearConstraint,
                    _ form: LinearResult
                ) -> [(constraints: [LinearConstraint],
                       variables: [String: ProofVariable])] {
                    form.side.map {
                        ($0 + [constraint], form.variables)
                    }
                }
                let split = splitAlternative(
                        LinearConstraint(
                            coefficients:
                                indexForm.form.coefficients,
                            rhs: -indexForm.form.constant),
                        indexForm)
                    + splitAlternative(
                        LinearConstraint(
                            coefficients: pastEnd.form.coefficients
                                .mapValues { -$0 },
                            rhs: pastEnd.form.constant - 1),
                        pastEnd)
                    + membershipConstraints(
                        negated: false, left: reading.reading,
                        right: set)
                if result.count * split.count > 256 {
                    // Past the cap, contradictory
                    // combinations -- a decomposition case
                    // the branch premises already exclude,
                    // crossed with the bound split of the
                    // same reading -- are pruned instead of
                    // giving up: they are infeasible
                    // branches, so dropping them changes
                    // no outcome.
                    var pruned: [(
                        constraints: [LinearConstraint],
                        variables: [String: ProofVariable]
                    )] = []
                    for existing in result
                    where !constraintsContradictory(
                        existing.constraints) {
                        for option in split
                        where !constraintsContradict(
                            existing.constraints,
                            option.constraints) {
                            let combined = (
                                constraints: existing.constraints
                                    + option.constraints,
                                variables: existing.variables
                                    .merging(option.variables) {
                                        first, _ in first
                                    })
                            if !constraintsContradictory(
                                combined.constraints) {
                                pruned.append(combined)
                            }
                            if pruned.count > 256 {
                                return nil
                            }
                        }
                    }
                    result = pruned
                } else {
                    result = crossAlternatives(result, split)
                }
            }
        }
        return result
    }

    /// Links `Seq(S)` readings across an equality
    /// conjunct: extraction is conjunct-local, so
    /// `queue = <<>>` beside the negated goal
    /// `queue \notin Seq(Int)`, or a relational step
    /// `queue' = Append(queue, 1)` beside
    /// `queue' \notin Seq(Int)`, would otherwise never
    /// meet. Equal values have the same membership, so
    /// each reading is re-extracted on the other side of
    /// every equality that mentions it (chained through
    /// further equalities), crossed into the branch
    /// alternatives under the usual cap.
    func linkingSeqMembershipEqualities(
        conjuncts: [Expr],
        alternatives: [(constraints: [LinearConstraint],
                        variables: [String: ProofVariable])]
    ) -> [(constraints: [LinearConstraint],
           variables: [String: ProofVariable])]? {
        func unwrapped(_ expression: Expr) -> Expr {
            var result = expression
            while case .label(_, let body) = result.kind {
                result = body
            }
            return result
        }
        var equalities: [(Expr, Expr)] = []
        // A reading is the sequence expression, the
        // `Seq(...)` domain, and its polarity.
        var readings: [(Expr, Expr, Bool)] = []
        for conjunct in conjuncts {
            let leaf = unwrapped(conjunct)
            switch leaf.kind {
            case .binary(.equal, let left, let right):
                equalities.append((left, right))
            case .binary(.membership, let left, let right),
                 .binary(.notMembership, let left, let right):
                if seqMembershipConstraints(
                    negated: false, left: left,
                    right: right) != nil {
                    let negated: Bool
                    if case .binary(.notMembership, _, _)
                        = leaf.kind {
                        negated = true
                    } else {
                        negated = false
                    }
                    readings.append((left, right, negated))
                }
            case .unary(.not, let inner):
                let inner = unwrapped(inner)
                if case .binary(
                    .membership, let left, let right)
                    = inner.kind,
                   seqMembershipConstraints(
                    negated: false, left: left,
                    right: right) != nil {
                    readings.append((left, right, true))
                }
            default:
                break
            }
        }
        guard !equalities.isEmpty, !readings.isEmpty
        else { return alternatives }
        func readingKey(_ reading: (Expr, Expr, Bool)) -> String {
            canonicalExpressionKey(reading.0) + "\u{3}"
                + canonicalExpressionKey(reading.1)
                + "\u{3}\(reading.2)"
        }
        var known = Set(readings.map(readingKey))
        var result = alternatives
        var frontier = readings
        while !frontier.isEmpty {
            var derived: [(Expr, Expr, Bool)] = []
            for reading in frontier {
                for (left, right) in equalities {
                    let other: Expr?
                    if canonicalExpressionKey(left)
                        == canonicalExpressionKey(reading.0) {
                        other = right
                    } else if canonicalExpressionKey(right)
                        == canonicalExpressionKey(reading.0) {
                        other = left
                    } else {
                        other = nil
                    }
                    guard let other else { continue }
                    let candidate = (other, reading.1, reading.2)
                    if known.insert(readingKey(candidate))
                        .inserted {
                        derived.append(candidate)
                    }
                }
            }
            for reading in derived {
                guard let extracted = seqMembershipConstraints(
                    negated: reading.2, left: reading.0,
                    right: reading.1)
                else { continue }
                guard result.count * extracted.count <= 256
                else { return nil }
                result = crossAlternatives(result, extracted)
            }
            frontier = derived
        }
        return result
    }

    /// The extraction alternatives of one branch's
    /// conjuncts, or nil past the product cap. Duplicate
    /// conjuncts (an assumption repeated as a guard, say)
    /// are extracted once: they constrain nothing twice,
    /// and a splitting extraction would otherwise multiply
    /// the alternatives for no information. The common
    /// all-single-alternative branch is built directly
    /// instead of by repeated product copying.
    mutating func branchAlternatives(
        conjuncts: [Expr]
    ) -> [(
        constraints: [LinearConstraint],
        variables: [String: ProofVariable]
    )]? {
        var seen: Set<Expr> = []
        var unique: [Expr] = []
        for conjunct in conjuncts
        where seen.insert(conjunct).inserted {
            unique.append(conjunct)
        }
        let extracted = unique.map { extractedConstraints($0) }
        if extracted.allSatisfy({ $0.count == 1 }) {
            var constraints: [LinearConstraint] = []
            var variables: [String: ProofVariable] = [:]
            for option in extracted {
                constraints += option[0].constraints
                variables.merge(option[0].variables) {
                    first, _ in first
                }
            }
            guard let bounded = boundingAllSatisfyElements(
                    conjuncts: unique,
                    alternatives: [(constraints, variables)]),
                  let seqBounded = boundingSeqElements(
                    conjuncts: unique, alternatives: bounded)
            else { return nil }
            return linkingSeqMembershipEqualities(
                conjuncts: unique, alternatives: seqBounded)
        }
        var alternatives: [(
            constraints: [LinearConstraint],
            variables: [String: ProofVariable]
        )] = [([], [:])]
        for options in extracted {
            // Past the cap, contradictory combinations --
            // mismatched sign cases of one division pair
            // across conjuncts, or a case the hypotheses
            // already exclude -- are pruned instead of
            // giving up: they are infeasible branches, so
            // dropping them changes no outcome.
            let prune = alternatives.count * options.count > 256
            var next: [(
                constraints: [LinearConstraint],
                variables: [String: ProofVariable]
            )] = []
            for existing in alternatives {
                if prune,
                   constraintsContradictory(
                    existing.constraints) {
                    continue
                }
                for option in options {
                    if prune,
                       constraintsContradict(
                        existing.constraints,
                        option.constraints) {
                        continue
                    }
                    next.append((
                        existing.constraints + option.constraints,
                        existing.variables.merging(option.variables) {
                            first, _ in first
                        }))
                }
            }
            alternatives = next
            if alternatives.count > 256 { return nil }
        }
        guard let bounded = boundingAllSatisfyElements(
                conjuncts: unique, alternatives: alternatives),
              let seqBounded = boundingSeqElements(
                conjuncts: unique, alternatives: bounded)
        else { return nil }
        return linkingSeqMembershipEqualities(
            conjuncts: unique, alternatives: seqBounded)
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
        guard let alternatives = branchAlternatives(
            conjuncts: conjuncts)
        else {
            recordUndecided(
                "the step constraints of '\(action.name)' split "
                    + "into too many alternatives",
                obligation: action.name)
            return nil
        }
        let undecidedBefore = undecided
        var branchProved = true
        for alternative in alternatives {
            // A same-form contradiction among the extracted
            // constraints is infeasible without elimination.
            if constraintsContradictory(alternative.constraints) {
                continue
            }
            let variables = alternative.variables.keys.sorted()
            switch solveLinear(alternative.constraints, variables: variables) {
            case .infeasible:
                continue
            case .undecided(let reason):
                branchProved = false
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
                branchProved = false
            }
            // Without an SMT fallback the branch is
            // decided not-proved; the remaining
            // alternatives could only refute it.
            if provedOnly, smt == nil, !branchProved {
                return nil
            }
        }
        if branchProved {
            return nil
        }
        // SMT fallback: the whole branch conjunction, with
        // untranslatable conjuncts dropped (enlarging the
        // system). `unsat` proves the branch; a `sat` model
        // refutes only after exact verification.
        guard let smt else { return nil }
        switch smtAttempt(
            conjuncts: conjuncts, model: model,
            extraIntegerNames: extraIntegerNames, options: smt)
        {
        case .proved:
            undecided = undecidedBefore
        case .sat(let witness, let variables):
            let undecidedBeforeVerify = undecided
            if let counterexample = verifyWitness(
                witness: witness, proofVariables: variables,
                conjuncts: conjuncts,
                action: action, arguments: arguments)
            {
                return counterexample
            }
            undecided = undecidedBeforeVerify
            recordUndecided(
                "the SMT solver found a model for a step of "
                    + "'\(action.name)' that exact evaluation "
                    + "does not confirm, so the obligation is "
                    + "neither proved nor refuted",
                obligation: action.name)
        case .unproven(let reason):
            recordUndecided(reason, obligation: action.name)
        }
        return nil
    }

    /// One disjunctive branch of `assumptions /\ ~goal` for a
    /// THEOREM/PROOF obligation: infeasible in every
    /// extraction alternative is a proof; a feasible witness
    /// is a refutation only after exact verification
    /// (assumptions hold, goal fails) in a concrete state.
    mutating func implicationBranch(
        conjuncts: [Expr],
        assumptions: [Expr],
        goal: Expr,
        extraIntegerNames: Set<String>
    ) -> ImplicationOutcome {
        guard let alternatives = branchAlternatives(
            conjuncts: conjuncts)
        else {
            return .unproven(
                reason: "the obligation constraints split into "
                    + "too many alternatives")
        }
        var unprovenReason: String?
        for alternative in alternatives {
            if constraintsContradictory(alternative.constraints) {
                continue
            }
            let variables = alternative.variables.keys.sorted()
            switch solveLinear(alternative.constraints, variables: variables) {
            case .infeasible:
                continue
            case .undecided(let reason):
                if unprovenReason == nil {
                    unprovenReason = reason
                }
            case .witness(let witness):
                if let state = verifyImplicationWitness(
                    witness: witness,
                    proofVariables: alternative.variables,
                    conjuncts: conjuncts,
                    assumptions: assumptions,
                    goal: goal,
                    extraIntegerNames: extraIntegerNames)
                {
                    return .refutedState(state)
                }
                if unprovenReason == nil {
                    unprovenReason = "outside the linear fragment: "
                        + "a constraint witness did not verify "
                        + "exactly, so the obligation is neither "
                        + "proved nor refuted"
                }
            }
            if provedOnly, smt == nil,
               let unprovenReason {
                return .unproven(reason: unprovenReason)
            }
        }
        guard let unprovenReason else {
            return .proved
        }
        // SMT fallback on the whole branch, as in
        // `solveBranch`: `unsat` proves, a `sat` model
        // refutes only after exact verification.
        guard let smt else {
            return .unproven(reason: unprovenReason)
        }
        switch smtAttempt(
            conjuncts: conjuncts, model: model,
            extraIntegerNames: extraIntegerNames, options: smt)
        {
        case .proved:
            return .proved
        case .sat(let witness, let variables):
            if let state = verifyImplicationWitness(
                witness: witness, proofVariables: variables,
                conjuncts: conjuncts,
                assumptions: assumptions, goal: goal,
                extraIntegerNames: extraIntegerNames)
            {
                return .refutedState(state)
            }
            return .unproven(
                reason: unprovenReason
                    + "; the SMT solver found a model that "
                    + "exact evaluation does not confirm")
        case .unproven(let reason):
            return .unproven(
                reason: unprovenReason + "; " + reason)
        }
    }

    /// Exact verification of an implication witness: build
    /// concrete states (finite variables enumerated, the rest
    /// from the witness or initial values) and check the
    /// assumptions hold and the goal fails in one of them.
    mutating func verifyImplicationWitness(
        witness: [String: Int],
        proofVariables: [String: ProofVariable],
        conjuncts: [Expr],
        assumptions: [Expr],
        goal: Expr,
        extraIntegerNames: Set<String>
    ) -> [VariableValue]? {
        let finiteVariables = relevantFiniteVariables(in: conjuncts)
        var combinations: [[String: Value]] = [[:]]
        for finite in finiteVariables {
            combinations = combinations.flatMap { existing in
                finite.domain.map { value in
                    var next = existing
                    next[finite.name] = value
                    return next
                }
            }
            if combinations.count > 4096 { return nil }
        }
        for finiteValues in combinations {
            let state = concreteState(
                witness: witness,
                proofVariables: proofVariables,
                finiteValues: finiteValues,
                after: false)
            var environment = environment(for: state, model: model)
            for name in extraIntegerNames {
                let key = proofKey(stateName: name)
                environment.set(
                    .int(witness[key] ?? 0),
                    forID: NameInterner.id(for: name))
            }
            func holds(_ expression: Expr) -> Bool? {
                let operators = self.operators
                do throws(TLAError) {
                    let value = try evaluate(
                        expression, environment: environment,
                        operators: operators,
                        variables: variableNames)
                    guard case .bool(let result) = value else {
                        return nil
                    }
                    return result
                } catch {
                    return nil
                }
            }
            guard assumptions.allSatisfy({ holds($0) == true }),
                  holds(goal) == false
            else { continue }
            var values = variableValues(state)
            for name in extraIntegerNames.sorted() {
                let key = proofKey(stateName: name)
                values.append(VariableValue(
                    name: name, value: .int(witness[key] ?? 0)))
            }
            return values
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
            switch evaluatePredicates(
                in: before, skipBoundAssumptions: stepGoal != nil)
            {
            case .holds:
                break
            case .fails:
                continue
            case .crashed(let message):
                sawCrash = message
                continue
            }
            // Bound names take their before-state values, so
            // the goal can compare against them exactly.
            var bindingValues: [String: Value] = [:]
            var bindingCrash: String?
            for binding in stepGoalBindings {
                var bindingEnvironment = environment(
                    for: before, model: model)
                do throws(TLAError) {
                    bindingValues[binding.name] = try evaluate(
                        binding.before,
                        environment: &bindingEnvironment,
                        operators: &operators,
                        variables: variableNames)
                } catch {
                    bindingCrash = crashMessage(error)
                }
            }
            if let bindingCrash {
                sawCrash = bindingCrash
                continue
            }
            var expansionEnvironment = environment(
                for: before, model: model)
            var operators = self.operators
            let results = successors(
                of: before, action: action, model: model,
                combinations: [arguments],
                environment: &expansionEnvironment,
                operators: &operators,
                variableIndexByName: variableIndexByName,
                variableNames: variableNames)
            for result in results {
                if let crash = result.crash {
                    sawCrash = crash
                    continue
                }
                guard let after = result.state else { continue }
                let afterOutcome: PredicateOutcome
                if let stepGoal {
                    afterOutcome = evaluatePredicateList(
                        [stepGoal], in: after,
                        extraBindings: bindingValues)
                } else {
                    afterOutcome = evaluatePredicates(in: after)
                }
                switch afterOutcome {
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
    /// dictionary entries from the witness, collections
    /// rebuilt to the witnessed length/cardinality, element
    /// sum, and elements together, finite variables from the
    /// combination, everything else at its initial value.
    /// Lengths are capped; a witness beyond the cap (or one
    /// no concrete collection satisfies, an empty array with
    /// a nonzero sum) simply fails exact verification and
    /// the branch is undecided.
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
        func place(
            _ concrete: Value, at index: Int,
            dictionaryKey: Value?
        ) {
            if let dictionaryKey {
                var entries: [DictionaryEntry] = []
                if case .dictionary(let existing) = state[index] {
                    entries = existing
                }
                if let entryIndex = entries.firstIndex(
                    where: { $0.key == dictionaryKey }) {
                    entries[entryIndex] = DictionaryEntry(
                        key: dictionaryKey, value: concrete)
                } else {
                    entries.append(DictionaryEntry(
                        key: dictionaryKey, value: concrete))
                }
                state[index] = .dictionary(entries)
            } else {
                state[index] = concrete
            }
        }
        // Collection readings of one variable (or entry),
        // grouped so length, sum, and elements are rebuilt
        // together instead of overwriting each other.
        struct CollectionReadings {
            var index: Int
            var dictionaryKey: Value?
            var length: Int?
            var cardinality: Int?
            var elementSum: Int?
            var elements: [Int: Int] = [:]
        }
        var collections: [String: CollectionReadings] = [:]
        var collectionOrder: [String] = []
        for (key, value) in witness {
            guard let proofVariable = proofVariables[key],
                  proofVariable.after == after,
                  proofVariable.kind != .abstract,
                  let index = variableIndexByName[
                      proofVariable.stateName]
            else { continue }
            if proofVariable.kind == .integer {
                place(
                    .int(value), at: index,
                    dictionaryKey: proofVariable.dictionaryKey)
                continue
            }
            let groupKey = "\(index)\u{1}"
                + "\(String(describing: proofVariable.dictionaryKey))"
            if collections[groupKey] == nil {
                collections[groupKey] = CollectionReadings(
                    index: index,
                    dictionaryKey: proofVariable.dictionaryKey)
                collectionOrder.append(groupKey)
            }
            switch proofVariable.kind {
            case .length:
                collections[groupKey]?.length = value
            case .cardinality:
                collections[groupKey]?.cardinality = value
            case .elementSum:
                collections[groupKey]?.elementSum = value
            case .element:
                if let position = proofVariable.elementIndex {
                    collections[groupKey]?.elements[position] = value
                }
            case .integer, .abstract:
                break
            }
        }
        for groupKey in collectionOrder {
            guard let readings = collections[groupKey] else {
                continue
            }
            let index = readings.index
            let stateName = model.variables[index].name
            // The element type and the existing collection,
            // for filler elements.
            let elementType: ValueType?
            if readings.dictionaryKey != nil {
                if case .dictionary(_, let valueType, _) =
                    model.variableTypes[stateName] {
                    switch valueType {
                    case .array(let element), .set(let element):
                        elementType = element
                    default:
                        elementType = nil
                    }
                } else {
                    elementType = nil
                }
            } else {
                switch model.variableTypes[stateName] {
                case .array(let element), .set(let element):
                    elementType = element
                default:
                    elementType = nil
                }
            }
            let existingValue: Value?
            if let dictionaryKey = readings.dictionaryKey {
                if case .dictionary(let entries) = state[index] {
                    existingValue = entries.first {
                        $0.key == dictionaryKey
                    }?.value
                } else {
                    existingValue = nil
                }
            } else {
                existingValue = state[index]
            }
            let isSet = readings.cardinality != nil
                || {
                    if case .set = existingValue { return true }
                    if case .set = model.variableTypes[stateName] {
                        return readings.dictionaryKey == nil
                    }
                    return false
                }()
            if isSet {
                let existingCount: Int
                if case .set(let elements) = existingValue {
                    existingCount = elements.count
                } else {
                    existingCount = 0
                }
                var count = readings.cardinality ?? existingCount
                if readings.elementSum != nil, count == 0 {
                    count = 1
                }
                count = min(max(count, 0), 4096)
                if let sum = readings.elementSum {
                    // Distinct integers summing to the
                    // witnessed total: a shifted run plus a
                    // balancing element far below it.
                    if count == 0 {
                        place(
                            .set([]), at: index,
                            dictionaryKey: readings.dictionaryKey)
                    } else if count == 1 {
                        place(
                            .set([.int(sum)]), at: index,
                            dictionaryKey: readings.dictionaryKey)
                    } else {
                        let shift = count + 1
                        let run = (0..<(count - 1)).map {
                            shift + $0
                        }
                        guard let runTotal = checkedSum(
                                run.map { (1, $0) }),
                              let balancing = checkedSum(
                                [(1, sum), (-1, runTotal)])
                        else { continue }
                        let elements = run + [balancing]
                        if Set(elements).count == count {
                            place(
                                .set(canonicalSetElements(
                                    elements.map(Value.int))),
                                at: index,
                                dictionaryKey:
                                    readings.dictionaryKey)
                        }
                    }
                } else {
                    place(
                        .set(canonicalSetElements(
                            distinctElements(
                                count: count, of: elementType))),
                        at: index,
                        dictionaryKey: readings.dictionaryKey)
                }
                continue
            }
            let existing: [Value]
            if case .array(let elements) = existingValue {
                existing = elements
            } else {
                existing = []
            }
            var count = readings.length ?? existing.count
            if let highest = readings.elements.keys.max() {
                count = max(count, highest + 1)
            }
            if readings.elementSum != nil, count == 0 {
                count = 1
            }
            count = min(max(count, 0), 4096)
            var elements: [Value] = (0..<count).map { position in
                existing.isEmpty
                    ? defaultElement(of: elementType)
                    : existing[position % existing.count]
            }
            for (position, value) in readings.elements
            where elements.indices.contains(position) {
                elements[position] = .int(value)
            }
            if let sum = readings.elementSum {
                // Adjust one unspecified position so the
                // elements sum to the witnessed total; the
                // rest become zero.
                guard let specified = checkedSum(
                    readings.elements.values.map { (1, $0) })
                else { continue }
                var adjusted = false
                for position in elements.indices
                where readings.elements[position] == nil {
                    guard let adjustment = checkedSum(
                        [(1, sum), (-1, specified)])
                    else { continue }
                    elements[position] = .int(
                        adjusted ? 0 : adjustment)
                    adjusted = true
                }
                if !adjusted, specified != sum {
                    continue
                }
            }
            place(
                .array(elements), at: index,
                dictionaryKey: readings.dictionaryKey)
        }
        for (name, value) in finiteValues {
            if let index = variableIndexByName[name] {
                state[index] = value
            }
        }
        return state
    }
}

/// A filler element of a type, for reconstructing an array
/// of a witnessed length.
private func defaultElement(of type: ValueType?) -> Value {
    switch type {
    case .bool:
        return .bool(true)
    case .string:
        return .string("")
    case .enumeration(let name, let cases):
        guard let first = cases.first else {
            return .enumeration(typeName: name, caseName: "")
        }
        return .enumeration(
            typeName: name, caseName: first.name,
            payloads: first.payloads.map {
                EnumPayloadValue(
                    label: $0.label,
                    value: defaultElement(of: $0.type))
            })
    case .optional:
        return .optional(nil)
    case .array:
        return .array([])
    case .set:
        return .set([])
    case .dictionary(_, _, let keys):
        return .dictionary(keys.map {
            DictionaryEntry(key: $0, value: .int(0))
        })
    case .record(let fields):
        return .dictionary(fields.map {
            DictionaryEntry(
                key: .string($0.name),
                value: defaultElement(of: $0.type))
        })
    case .int, nil:
        return .int(0)
    }
}

/// Distinct elements of a type, for reconstructing a set of
/// a witnessed cardinality. Finite element types run out;
/// the shorter set then fails exact verification.
private func distinctElements(count: Int, of type: ValueType?) -> [Value] {
    switch type {
    case .bool, .enumeration, .optional(.bool),
         .optional(.enumeration):
        return Array((type?.domain ?? []).prefix(count))
    case .string:
        return (0..<count).map { .string("e\($0)") }
    case .optional:
        return [.optional(nil)]
            + (0..<max(count - 1, 0)).map { .optional(.int($0)) }
    default:
        return (0..<count).map(Value.int)
    }
}
