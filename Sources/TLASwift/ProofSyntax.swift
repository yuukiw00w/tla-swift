/// THEOREM/PROOF proof syntax: the TLAPM surface, scoped to
/// what the existing prover can discharge.
///
/// The parser accepts `THEOREM` / `LEMMA` / `PROPOSITION` /
/// `COROLLARY` declarations (named or bare), `ASSUME ... PROVE
/// ...` statements, and structured proofs: `PROOF OBVIOUS`,
/// `PROOF OMITTED`, `PROOF BY [ONLY] facts [DEF defs]`, and
/// step proofs (`<1>1. ... <1> QED`) whose steps may carry
/// nested proofs and the TLAPM step forms `SUFFICES`, `CASE`,
/// `HAVE`, `PICK`, `TAKE`, `WITNESS`, `DEFINE`, and the
/// context steps `USE` / `HIDE` (named `<1>1. USE ...`,
/// anonymous `<1>. USE ...`, or unnamed `<1> USE ...`),
/// and ASSUME/PROVE in the nested positions SANY allows:
/// as an assumption item inside another ASSUME list
/// (labelled or not) and as a `SUFFICES` step. It is
/// not a general expression -- a definition body stays
/// a parse error -- but this prover also accepts it as
/// a `BY`/`USE`/`HIDE` expression fact. A nested
/// ASSUME/PROVE states the implication (and, for
/// `NEW CONSTANT n \in S`, the universal
/// quantification) it reads as, so its assumptions and
/// introduced names stay inside it; a SUFFICES
/// ASSUME/PROVE must imply the goal as that statement,
/// and its assumptions then enter the context for the
/// remaining steps of the proof sequence only.
///
/// `proveTheoremsTLA` decomposes each proof into obligations
/// and discharges what it can with the existing prover:
/// `Spec => []Inv` by induction (`Init => Inv` and
/// `Inv /\ Next => Inv'`), `Spec => P ~> Q` and the
/// eventually forms by WF1/variant temporal obligations
/// (TemporalProver.swift, fairness checked against the
/// antecedent), state-predicate implications by the linear
/// fragment, and a QED step from the steps before it. A
/// `BY` fact may be an arbitrary expression (the TLAPM
/// form): it is proved from the context -- ASSUME items,
/// discharged steps, and earlier BY facts in the same list
/// -- before it may be assumed for the goal, and a fact
/// that is refuted or undecided keeps the obligation
/// unproven with the fact named, never assumed. A `USE`
/// step adds facts and definitions to the context for
/// the rest of the proof sequence under the same
/// contract (an expression fact is discharged first, a
/// named fact must already be proved), and a `HIDE`
/// step removes facts and definitions from it, which
/// only narrows the search: a narrowed obligation that
/// is not discharged is unproven, never refuted, and an
/// explicit `BY` citation brings a hidden fact or
/// definition back for that leaf. Definitions start
/// usable here (the prover unfolds operators by
/// default, unlike TLAPM), so `USE DEF` is what undoes
/// a `HIDE DEF`; but `BY ONLY` / `USE ONLY` restrict
/// the obligation (or the rest of the sequence) to
/// exactly the cited facts and definitions, as in
/// TLAPM -- context facts do not carry in and uncited
/// definitions stay folded. An expression fact under
/// ONLY is still discharged from the full context
/// before it may be cited. A `BY SMTT(...)` step
/// requests the SMT
/// backend (SMTBackend.swift), discovering a solver when
/// none was configured, and `BY Isabelle` / `BY Isa("blast")`
/// / `BY Zenon` request those external backends
/// (ProofBackends.swift) the same way. A `BY`/`USE`/`HIDE`
/// name may also
/// cite a library lemma of an `EXTENDS`-ed standard
/// module (LibraryLemmas.swift): its statement is
/// discharged from no context before it may be assumed,
/// and a universal fact in context -- lemma or not -- is
/// instantiated at the terms the context gives
/// memberships for. A bare `BY PTL` on a temporal
/// goal is attempted by the built-in temporal rules
/// (WF1/SF1/variant obligations and leads-to chains
/// through discharged steps), which is the part of PTL
/// implemented here. Everything else -- `OMITTED`, a
/// `BY` naming another backend (Isabelle/Zenon/LS4,
/// reported unproven with the built-in attempt's
/// reason appended, never substituted silently) or an
/// unknown fact, a step form outside the fragment --
/// is reported as an unproven obligation with a
/// reason, never as proved. This is deliberately far
/// from TLAPM: the Isabelle/Zenon backends encode the
/// obligation directly (no Isabelle/TLA+ object logic,
/// no extended Zenon), there is no general PTL
/// calculus, and no proof checking of the step
/// structure beyond the obligations each step
/// generates.

/// One obligation generated from a theorem proof.
public struct TheoremObligation: Equatable, Sendable {
    public enum Status: Equatable, Sendable {
        case proved
        /// Not discharged; the reason says why (OMITTED,
        /// outside the fragment, unknown BY fact, ...).
        case unproven(reason: String)
        /// Refuted by a verified counterexample step or
        /// initial state (induction obligations).
        case refuted(ProofCounterexample)
        /// Refuted by a verified state satisfying the
        /// assumptions and falsifying the goal.
        case refutedState([VariableValue])
    }

    /// Where the obligation came from: the theorem name, or
    /// `Theorem <1>2` for a proof step.
    public let name: String
    public let line: Int
    public let status: Status

    public init(name: String, line: Int, status: Status) {
        self.name = name
        self.line = line
        self.status = status
    }

    public var isProved: Bool { status == .proved }
}

/// The outcome of attempting one theorem's proof.
public struct TheoremProofResult: Equatable, Sendable {
    /// `THEOREM`, `LEMMA`, `PROPOSITION`, or `COROLLARY`.
    public let kind: String
    /// The declared name, or a positional name
    /// (`theorem at line N`) for a bare theorem.
    public let name: String
    public let line: Int
    public let obligations: [TheoremObligation]

    public init(
        kind: String, name: String, line: Int,
        obligations: [TheoremObligation]
    ) {
        self.kind = kind
        self.name = name
        self.line = line
        self.obligations = obligations
    }

    /// Proved only when every obligation was discharged;
    /// an OMITTED or otherwise unproven obligation anywhere
    /// in the proof keeps the theorem unproved.
    public var isProved: Bool {
        !obligations.isEmpty && obligations.allSatisfy(\.isProved)
    }

    public var isRefuted: Bool {
        obligations.contains {
            switch $0.status {
            case .refuted, .refutedState: return true
            case .proved, .unproven: return false
            }
        }
    }
}

/// Attempts every theorem in a TLA+ module, decomposing each
/// proof into obligations. Returns an empty array when the
/// module declares no theorems. The checker ignores theorems
/// (as TLC does); this is the `tla prove` path for them.
/// `variant` is a ranking expression in TLA+ syntax and
/// `via` names intermediate predicates in chain order, for
/// the temporal obligations (`Spec => P ~> Q` and kin):
/// they apply to every theorem and override any
/// `\* @variant` / `\* @via` annotations in the module, as
/// `proveTemporalTLA`'s arguments override `@variant` /
/// `@via` tags. A ranking that names nothing or is not an
/// integer, and a non-Bool intermediate, throw.
public func proveTheoremsTLA(
    source: String,
    config: String? = nil,
    modules: [String: String] = [:],
    variant: String? = nil,
    via: [String] = [],
    smt: SMTBackendOptions? = nil,
    isabelle: IsabelleBackendOptions? = nil,
    zenon: ZenonBackendOptions? = nil
) throws(TLAError) -> [TheoremProofResult] {
    try runWithLargeStack { () throws(TLAError) -> [TheoremProofResult] in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        let parsedConfig: TLAConfig?
        if let config {
            parsedConfig = try parseTLAConfig(source: config)
        } else {
            parsedConfig = nil
        }
        TLCRuntime.shared.reset()
        let (module, model) = try lowerTLAModule(
            source: source, config: parsedConfig, modules: modules)
        var engine = TheoremEngine(
            model: model, smt: smt,
            isabelle: isabelle, zenon: zenon)
        engine.namedAssumptions = Dictionary(
            module.namedAssumptions.map { ($0.name, $0.body) },
            uniquingKeysWith: { first, _ in first })
        engine.extendedModules = libraryModulesInScope(
            extends: module.extends)
        engine.variantOverride = try variant.map {
            text throws(TLAError) in
            try resolveAPIVariant(text, model: model, tla: true)
        }
        if !via.isEmpty {
            engine.viaOverride = try via.map {
                text throws(TLAError) in
                try resolveAPIVia(text, model: model, tla: true)
            }
        }
        return module.theorems.map { engine.prove($0) }
    }
}

// MARK: - Parsed proof syntax

struct TLATheorem {
    let kind: String
    let name: String?
    let statement: TLAProofStatement
    let proof: TLAProof?
    let line: Int
    /// `\* @variant EXPR` in the comment block above the
    /// theorem: the ranking for its temporal obligations.
    var variantHint: String? = nil
    /// `\* @via EXPR` annotations above the theorem, in
    /// chain order: intermediate predicates for its
    /// temporal obligations.
    var viaHints: [String] = []
}

/// A theorem or step statement. `goal` is the asserted
/// expression (the PROVE part for ASSUME/PROVE); the form
/// records how the step introduces it.
struct TLAProofStatement {
    enum Form {
        case plain
        case assumeProve
        case suffices
        case caseStep
        case have
        case pick(binders: [TLABinder])
        case take(binders: [TLABinder])
        case witness([Expr])
        case define([(name: String, parameters: [String], body: Expr)])
        /// `USE [ONLY] facts [DEF defs]`: add to the
        /// context, or with ONLY replace the context by
        /// exactly the cited facts and definitions.
        case use(
            facts: [TLAProofFact], defs: [String],
            only: Bool)
        /// `HIDE facts [DEF defs]`: remove from the context.
        case hide(facts: [TLAProofFact], defs: [String])
        case qed
    }

    let form: Form
    /// ASSUME items (state predicates), for ASSUME/PROVE.
    let assumptions: [Expr]
    /// Names introduced by `NEW ...` in an ASSUME.
    let newNames: [String]
    let goal: Expr?
    let line: Int
}

/// One `BY` fact. A bare name keeps its established
/// meaning -- a discharged step, an earlier proved
/// theorem, a definition (unfolding is already how the
/// prover reads operators), or a backend -- while an
/// arbitrary expression is a fact to prove from the
/// context before it may be assumed. A definition used
/// as a fact is therefore written parenthesised,
/// `BY (Inv)`, which parses as an expression.
enum TLAProofFact {
    case step(String)
    case name(String)
    /// The expression and its source text, for reasons.
    case expression(Expr, text: String)
}

enum TLAProof {
    case obvious(line: Int)
    case omitted(line: Int)
    /// `BY [ONLY] facts [DEF defs]`.
    case by(
        facts: [TLAProofFact], defs: [String],
        only: Bool, line: Int)
    case steps([TLAProofStep])
}

struct TLAProofStep {
    /// The `<n>` level; nil for the wildcard `<*>`.
    let level: Int?
    /// The step label; nil for an anonymous (`<1>.`) or
    /// unnamed (`<1> USE ...`) step, which no `BY` fact
    /// can reference.
    let label: String?
    let statement: TLAProofStatement
    let proof: TLAProof?
    let line: Int
    /// `\* @variant` / `\* @via` annotations above the
    /// step, applying to the temporal obligations of this
    /// step (and its nested proof), over the theorem's.
    var variantHint: String? = nil
    var viaHints: [String] = []

    var reference: String {
        let levelText = level.map(String.init) ?? "*"
        if let label {
            return "<\(levelText)>\(label)"
        }
        switch statement.form {
        case .use: return "<\(levelText)>USE"
        case .hide: return "<\(levelText)>HIDE"
        case .suffices: return "<\(levelText)>SUFFICES"
        default: return "<\(levelText)>"
        }
    }
}

// MARK: - Parsing

extension TLAParser {
    /// Infix operator symbols a BY/DEF fact may cite by
    /// name (`BY DEF **`): the definable symbols plus the
    /// backslash definables, mirroring the use table.
    static let proofOperatorSymbols: Set<String> =
        definableInfixUseSymbols.union(definableInfixSymbols)

    /// Step-form keywords that may stand unnamed after
    /// the level: `<1> SUFFICES ...`, `<*> ASSUME ...`.
    static let unnamedStepKeywords: Set<String> = [
        "QED", "USE", "HIDE", "SUFFICES", "CASE", "HAVE",
        "PICK", "TAKE", "WITNESS", "DEFINE", "ASSUME",
    ]

    /// Whether the tokens at `offset` start a proof step
    /// `<1>2.` / `<*>QED` / `<2>foo.` / `<1> USE ...` /
    /// `<1>. HIDE ...` / `<1> SUFFICES ...`.
    func isProofStepStart(at offset: Int) -> Bool {
        guard isSymbol("<", at: offset) else { return false }
        var index = offset + 1
        if case .number = peek(index).kind {
            index += 1
        } else if isSymbol("*", at: index) {
            index += 1
        } else {
            return false
        }
        guard isSymbol(">", at: index) else { return false }
        index += 1
        // Anonymous step: `<1>. USE ...`, `<1>. DEFINE ...`.
        if isSymbol(".", at: index) {
            return true
        }
        switch peek(index).kind {
        case .number:
            // `<1>1.` and sums_even's dotless `<1>1 \A ...`
            // and `<1>1 n + n >= 0`: a label followed by a
            // statement start. (A BY fact `<1>1` is followed
            // by a comma or DEF, never a statement; and a
            // step reference used as an expression operand,
            // VoteProof's `SafeAt(e, w)' <=> <4>4` followed
            // by BY, is not a step start either.)
            if ["BY", "OBVIOUS", "OMITTED", "PROOF", "DEF"]
                .contains(peek(index + 1).text) {
                return false
            }
            return isSymbol(".", at: index + 1)
                || isSymbol("\\A", at: index + 1)
                || isSymbol("\\E", at: index + 1)
                || isSymbol("(", at: index + 1)
                || isSymbol("<<", at: index + 1)
                || isSymbol("[", at: index + 1)
                || isSymbol("{", at: index + 1)
                || isSymbol("~", at: index + 1)
                || peek(index + 1).isNumberOrIdentifier
        case .identifier(let name):
            // `<1>a.`, `<1> USE ...`, and sums_even's
            // `<1>a TAKE x \in Nat` (a lettered label with
            // no dot, before a step-form keyword). A
            // lettered reference followed by BY/OBVIOUS/
            // OMITTED/PROOF/DEF is an expression operand,
            // not a step start, as for numbered labels.
            if ["BY", "OBVIOUS", "OMITTED", "PROOF", "DEF"]
                .contains(peek(index + 1).text),
               !Self.unnamedStepKeywords.contains(name) {
                return false
            }
            if isSymbol(".", at: index + 1)
                || Self.unnamedStepKeywords.contains(name)
                || Self.unnamedStepKeywords.contains(
                    peek(index + 1).text)
                || peek(index + 1).isNumberOrIdentifier {
                return true
            }
            // An anonymous step stating an assertion about a
            // name: sums_even's `<2> A = 0 => ...`,
            // bcastByz's `<4>1 FCConstraints'`.
            switch peek(index + 1).kind {
            case .symbol(let symbol):
                return ["=", "#", "'", "(", "==", "\\in", "\\subseteq",
                        "<", ">", "<=", ">=", "=>", "<=>",
                        "/\\", "\\/"].contains(symbol)
            default:
                return false
            }
        case .symbol(let symbol):
            // An anonymous step stating a parenthesised or
            // quantified assertion: sums_even's
            // `<2> ((x % 2) + (x % 2)) % 2 = ...`.
            return symbol == "(" || symbol == "\\A"
                || symbol == "\\E" || symbol == "/\\"
                || symbol == "\\/" || symbol == "<<"
        default:
            return false
        }
    }

    /// The level of the proof step at the cursor, when it is
    /// a numbered level (`<2>...`); nil for `<*>` or no step.
    func proofStepLevelAtCursor() -> Int? {
        guard isSymbol("<"), case .number(let value) = peek(1).kind
        else { return nil }
        return value
    }

    mutating func parseTheorem() throws(TLAError) -> TLATheorem {
        let kind = current.text
        let line = current.line
        advance()
        var name: String?
        if case .identifier(let candidate) = current.kind,
           !tlaKeywords.contains(candidate),
           isSymbol("==", at: 1) {
            name = candidate
            advance()
            advance()
        }
        let statement = try parseProofStatement(
            allowStepForms: false)
        var proof: TLAProof?
        if isKeyword("PROOF") || isProofStepStart(at: 0)
            || isKeyword("OBVIOUS") || isKeyword("OMITTED")
            || isKeyword("BY") {
            // TLAPS style omits the PROOF keyword: steps (or
            // OBVIOUS / BY) follow the theorem directly.
            proof = try parseProof()
        }
        let annotations = proofAnnotations(aboveLine: line)
        return TLATheorem(
            kind: kind, name: name, statement: statement,
            proof: proof, line: line,
            variantHint: annotations.variant,
            viaHints: annotations.via)
    }

    /// A theorem/step statement: ASSUME/PROVE, a step form
    /// (SUFFICES/CASE/HAVE/PICK/TAKE/WITNESS/DEFINE, and
    /// USE/HIDE inside a proof), or a plain asserted
    /// expression.
    mutating func parseProofStatement(
        allowContextSteps: Bool = false,
        allowStepForms: Bool = true
    ) throws(TLAError) -> TLAProofStatement {
        // SUFFICES/CASE/HAVE/PICK/TAKE/WITNESS/DEFINE are
        // proof steps, not theorem statements (SANY): a
        // theorem states a plain expression or an
        // ASSUME/PROVE.
        func requireStepForm(
            _ keyword: String
        ) throws(TLAError) {
            guard allowStepForms else {
                throw error(
                    "\(keyword) is a proof step, not a "
                        + "theorem statement")
            }
        }
        let line = current.line
        if isKeyword("USE") || isKeyword("HIDE") {
            let keyword = current.text
            guard allowContextSteps else {
                throw error(
                    "\(keyword) is a proof step, not a theorem "
                        + "statement")
            }
            advance()
            var only = false
            if isKeyword("ONLY") {
                guard keyword == "USE" else {
                    throw error(
                        "HIDE ONLY is not a proof step; "
                            + "ONLY belongs to USE and BY")
                }
                advance()
                only = true
            }
            let (facts, defs) = try parseProofFactList(
                what: keyword)
            return TLAProofStatement(
                form: keyword == "USE"
                    ? .use(
                        facts: facts, defs: defs,
                        only: only)
                    : .hide(facts: facts, defs: defs),
                assumptions: [], newNames: [], goal: nil,
                line: line)
        }
        if isKeyword("ASSUME") {
            let parts = try parseAssumeProveParts()
            return TLAProofStatement(
                form: .assumeProve,
                assumptions: parts.assumptions,
                newNames: parts.newNames, goal: parts.goal,
                line: line)
        }
        if isKeyword("SUFFICES") {
            try requireStepForm("SUFFICES")
            advance()
            // `SUFFICES ASSUME ... PROVE ...`: the
            // ASSUME/PROVE statement is what must imply
            // the goal, and the remaining steps prove its
            // PROVE part under its assumptions, scoped to
            // this proof sequence.
            if isKeyword("ASSUME") {
                let parts = try parseAssumeProveParts()
                return TLAProofStatement(
                    form: .suffices,
                    assumptions: parts.assumptions,
                    newNames: parts.newNames,
                    goal: parts.goal, line: line)
            }
            let goal = try parseExpr(minPrecedence: 0, bullet: nil)
            return TLAProofStatement(
                form: .suffices, assumptions: [], newNames: [],
                goal: goal, line: line)
        }
        if isKeyword("CASE") || isKeyword("HAVE") {
            let keyword = current.text
            try requireStepForm(keyword)
            advance()
            let goal = try parseExpr(minPrecedence: 0, bullet: nil)
            return TLAProofStatement(
                form: keyword == "CASE" ? .caseStep : .have,
                assumptions: [], newNames: [],
                goal: goal, line: line)
        }
        if isKeyword("PICK") {
            try requireStepForm("PICK")
            advance()
            let binders = try parseBinders()
            try expectSymbol(":")
            let goal = try parseExpr(minPrecedence: 0, bullet: nil)
            return TLAProofStatement(
                form: .pick(binders: binders), assumptions: [],
                newNames: binders.flatMap(\.boundNames),
                goal: goal, line: line)
        }
        if isKeyword("TAKE") {
            try requireStepForm("TAKE")
            advance()
            let binders = try parseBinders()
            return TLAProofStatement(
                form: .take(binders: binders), assumptions: [],
                newNames: binders.flatMap(\.boundNames),
                goal: nil, line: line)
        }
        if isKeyword("WITNESS") {
            try requireStepForm("WITNESS")
            advance()
            var witnesses = [try parseExpr(minPrecedence: 0, bullet: nil)]
            while isSymbol(",") {
                advance()
                witnesses.append(
                    try parseExpr(minPrecedence: 0, bullet: nil))
            }
            return TLAProofStatement(
                form: .witness(witnesses), assumptions: [],
                newNames: [], goal: nil, line: line)
        }
        if isKeyword("DEFINE") {
            try requireStepForm("DEFINE")
            advance()
            return TLAProofStatement(
                form: .define(try parseProofDefinitions()),
                assumptions: [], newNames: [], goal: nil,
                line: line)
        }
        if allowStepForms, isProofDefinitionStart() {
            // A bare definition step, without the DEFINE
            // keyword (byzpaxos' `<1> P(b) == ...`): the
            // same local definition DEFINE introduces.
            return TLAProofStatement(
                form: .define(try parseProofDefinitions()),
                assumptions: [], newNames: [], goal: nil,
                line: line)
        }
        let goal = try parseExpr(minPrecedence: 0, bullet: nil)
        return TLAProofStatement(
            form: .plain, assumptions: [], newNames: [],
            goal: goal, line: line)
    }

    /// Whether the cursor starts a proof-local
    /// definition: `P == ...`, `P(b) == ...`, or
    /// `R[n \in Nat] == ...`. `==` is definition, never
    /// equality, so this cannot be a plain assertion.
    func isProofDefinitionStart() -> Bool {
        guard case .identifier(let name) = current.kind,
              !tlaKeywords.contains(name) else { return false }
        if isSymbol("==", at: 1) { return true }
        guard isSymbol("(", at: 1) || isSymbol("[", at: 1)
        else { return false }
        // Scan to the matching close bracket; a
        // definition has `==` right after it, a call or
        // index assertion does not.
        var depth = 0
        var index = 1
        while index < 200 {
            let text = peek(index).text
            if text == "(" || text == "[" || text == "{"
                || text == "<<" {
                depth += 1
            } else if text == ")" || text == "]" || text == "}"
                || text == ">>" {
                depth -= 1
                if depth == 0 {
                    return isSymbol("==", at: index + 1)
                }
            } else if peek(index).kind == .end {
                return false
            }
            index += 1
        }
        return false
    }

    /// The definitions of a DEFINE step (or a bare
    /// definition step): comma-separated, or comma-less
    /// one per line (byzpaxos' `DEFINE P == ... Q == ...`).
    mutating func parseProofDefinitions()
        throws(TLAError) -> [(String, [String], Expr)]
    {
        let line = current.line
        var definitions: [(String, [String], Expr)] = []
        while true {
            let name = try expectIdentifier().name
            var parameters: [String] = []
            var functionBinders: [TLABinder]?
            if isSymbol("(") {
                advance()
                while !isSymbol(")") {
                    parameters.append(
                        try expectIdentifier().name)
                    if isSymbol(",") { advance() }
                }
                advance()
            } else if isSymbol("[") {
                // A recursive function definition:
                // locks' `R[n \in Nat] == ...`.
                advance()
                functionBinders = try parseBinders()
                try expectSymbol("]")
            }
            try expectSymbol("==")
            var body = try parseExpr(minPrecedence: 0, bullet: nil)
            if let functionBinders {
                body = Expr(
                    .functionConstructor(
                        binders: functionBinders, body: body),
                    line: line)
            }
            definitions.append((name, parameters, body))
            if isSymbol(",") {
                advance()
                continue
            }
            guard isProofDefinitionStart() else { break }
        }
        return definitions
    }

    /// One item of an ASSUME list: a plain assumption
    /// (a nested ASSUME/PROVE item is already desugared
    /// to the implication/quantification it states), or
    /// a `NEW [kind] name [\in domain]` introduction
    /// (the kind keyword may also stand alone, as in
    /// SANY's `ASSUME CONSTANT x \in S PROVE ...`).
    enum TLAAssumeItem {
        case assumption(Expr)
        case introduced(
            name: String, kind: String?, domain: Expr?,
            line: Int)
    }

    static let assumeKindKeywords: Set<String> = [
        "CONSTANT", "VARIABLE", "STATE", "ACTION",
        "TEMPORAL",
    ]

    /// The items of an ASSUME list, up to the PROVE
    /// keyword (not consumed). An item may itself be an
    /// ASSUME/PROVE, labelled or not -- the nested
    /// position SANY allows -- whose assumptions and
    /// introduced names stay inside it.
    mutating func parseAssumeItems()
        throws(TLAError) -> [TLAAssumeItem]
    {
        var items: [TLAAssumeItem] = []
        while !isKeyword("PROVE") {
            let line = current.line
            if isKeyword("NEW")
                || Self.assumeKindKeywords.contains(current.text)
                    && peek(0).kind == .identifier(current.text)
            {
                var kind: String?
                if isKeyword("NEW") {
                    advance()
                    if Self.assumeKindKeywords
                        .contains(current.text),
                       case .identifier = current.kind {
                        kind = current.text
                        advance()
                    }
                } else {
                    kind = current.text
                    advance()
                }
                let introduced = try expectIdentifier().name
                if isSymbol("(") {
                    throw error(
                        "introducing a new operator "
                            + "'\(introduced)(...)' in an "
                            + "ASSUME list is not supported")
                }
                var domain: Expr?
                if isSymbol("\\in") {
                    advance()
                    domain = try parseExpr(
                        minPrecedence: 5, bullet: nil)
                }
                items.append(.introduced(
                    name: introduced, kind: kind,
                    domain: domain, line: line))
            } else if isKeyword("ASSUME") {
                items.append(.assumption(
                    try parseNestedAssumeProve()))
            } else if case .identifier(let label) = current.kind,
                      !tlaKeywords.contains(label),
                      isSymbol(":", at: 1),
                      isSymbol(":", at: 2),
                      isKeyword("ASSUME", at: 3) {
                advance()
                advance()
                advance()
                items.append(.assumption(Expr(
                    .label(
                        name: label,
                        body: try parseNestedAssumeProve()),
                    line: line)))
            } else {
                items.append(.assumption(
                    try parseExpr(minPrecedence: 0, bullet: nil)))
            }
            if isSymbol(",") {
                advance()
            } else {
                break
            }
        }
        return items
    }

    /// `ASSUME items PROVE goal` as a statement: the
    /// assumptions (introduced names carry their domain
    /// membership), the introduced names, and the goal.
    /// The ASSUME keyword is current.
    mutating func parseAssumeProveParts() throws(TLAError) -> (
        assumptions: [Expr], newNames: [String], goal: Expr
    ) {
        try expectKeyword("ASSUME")
        let items = try parseAssumeItems()
        try expectKeyword("PROVE")
        let goal = try parseExpr(minPrecedence: 0, bullet: nil)
        var assumptions: [Expr] = []
        var newNames: [String] = []
        for item in items {
            switch item {
            case .assumption(let expression):
                assumptions.append(expression)
            case .introduced(let name, _, let domain, let line):
                newNames.append(name)
                if let domain {
                    assumptions.append(Expr(
                        .binary(
                            .membership,
                            Expr(.identifier(name), line: line),
                            domain),
                        line: line))
                }
            }
        }
        return (assumptions, newNames, goal)
    }

    /// `ASSUME items PROVE goal` in nested position (an
    /// assumption item, or a BY/USE/HIDE expression
    /// fact), desugared to the statement it makes:
    /// consecutive plain assumptions conjoin as one
    /// antecedent -- so a nested preservation shape
    /// keeps the `Inv /\ [Next]_vars => Inv'` form the
    /// QED recognition reads -- and a `NEW CONSTANT`
    /// introduction quantifies over its domain (the
    /// unbounded `Any` when none is given, as for an
    /// unbounded binder). Introduced names are bound by
    /// the quantification and cannot leak into the
    /// enclosing context. A new VARIABLE/STATE/ACTION/
    /// TEMPORAL has no such reading and is a parse
    /// error naming the limitation. ASSUME/PROVE is not
    /// a general expression (a definition body stays a
    /// parse error, as in SANY); only these nested
    /// proof positions accept it. The ASSUME keyword is
    /// current.
    mutating func parseNestedAssumeProve()
        throws(TLAError) -> Expr
    {
        let line = current.line
        try expectKeyword("ASSUME")
        let items = try parseAssumeItems()
        try expectKeyword("PROVE")
        var result = try parseExpr(minPrecedence: 0, bullet: nil)
        var index = items.count - 1
        while index >= 0 {
            switch items[index] {
            case .introduced(let name, let kind, let domain, _):
                guard kind == nil || kind == "CONSTANT" else {
                    throw error(
                        "NEW \(kind ?? "") \(name) in a "
                            + "nested ASSUME/PROVE is not "
                            + "supported (only NEW CONSTANT "
                            + "quantifies there)",
                        at: peek(0))
                }
                result = Expr(
                    .quantified(
                        isUniversal: true,
                        binders: [TLABinder(
                            name: name,
                            domain: domain ?? Expr(
                                .identifier("Any"),
                                line: line))],
                        body: result),
                    line: line)
                index -= 1
            case .assumption:
                var conjuncts: [Expr] = []
                while index >= 0,
                      case .assumption(let expression)
                        = items[index] {
                    conjuncts.append(expression)
                    index -= 1
                }
                let ordered = Array(conjuncts.reversed())
                let antecedent = ordered.dropFirst()
                    .reduce(ordered[0]) {
                        Expr(
                            .binary(.and, $0, $1),
                            line: line)
                    }
                result = Expr(
                    .binary(.implies, antecedent, result),
                    line: line)
            }
        }
        return result
    }

    /// A proof body, with or without the PROOF keyword
    /// (TLAPS style omits it): OBVIOUS, OMITTED, BY ..., or
    /// a sequence of steps.
    mutating func parseProof() throws(TLAError) -> TLAProof {
        let line = current.line
        if isKeyword("PROOF") {
            advance()
        }
        if isKeyword("OBVIOUS") {
            advance()
            return .obvious(line: line)
        }
        if isKeyword("OMITTED") {
            advance()
            return .omitted(line: line)
        }
        if isKeyword("BY") {
            advance()
            var only = false
            if isKeyword("ONLY") {
                advance()
                only = true
            }
            let (facts, defs) = try parseProofFactList(
                what: "PROOF BY")
            return .by(facts: facts, defs: defs, only: only, line: line)
        }
        if isProofStepStart(at: 0) {
            return .steps(try parseProofSteps())
        }
        throw error(
            "expected OBVIOUS, OMITTED, BY, or proof steps "
                + "after PROOF, found '\(current.text)'")
    }

    /// A fact list shared by `BY`, `USE`, and `HIDE`:
    /// `facts [DEF defs]`, or `DEF defs` alone. At least
    /// one fact or DEF name is required.
    mutating func parseProofFactList(
        what: String
    ) throws(TLAError) -> (facts: [TLAProofFact], defs: [String]) {
        var facts: [TLAProofFact] = []
        var defs: [String] = []
        if !isKeyword("DEF") && !isKeyword("DEFS") {
            facts.append(try parseProofFact())
            while isSymbol(",") {
                advance()
                facts.append(try parseProofFact())
            }
        }
        // DEFS is TLAPS's spelling of DEF (LearnProofs'
        // `BY DEFS Init, TypeOK`).
        if isKeyword("DEF") || isKeyword("DEFS") {
            advance()
            defs.append(try parseProofNameFact())
            while isSymbol(",") {
                advance()
                defs.append(try parseProofNameFact())
            }
        }
        guard !facts.isEmpty || !defs.isEmpty else {
            throw error(
                "\(what) needs at least one fact or DEF name",
                at: peek(0))
        }
        return (facts, defs)
    }

    /// Backend names a BY fact may invoke. `SMTT`/`SMT`
    /// request the SMT backend, `Isabelle`/`Isa`/`Zenon`
    /// those external backends, and `PTL` the built-in
    /// temporal rules; `LS4` is reported unproven. An
    /// operator application with any other name is an
    /// expression fact, not a backend invocation.
    static let proofBackendNames: Set<String> = [
        "SMTT", "SMT", "Isa", "Isabelle", "Zenon", "PTL",
        "LS4",
    ]

    /// Whether the tokens at `offset` end a BY fact list
    /// item: the comma separator, the DEF section, the
    /// next proof step or declaration, or the module end.
    func isProofFactTerminator(at offset: Int) -> Bool {
        if isSymbol(",", at: offset) || isSymbol("====", at: offset)
            || isSymbol("----", at: offset)
        {
            return true
        }
        if peek(offset).kind == .end { return true }
        // An identifier cannot continue an expression that
        // is a single name, so it starts whatever follows
        // the proof (a definition, a declaration).
        if case .identifier = peek(offset).kind { return true }
        for keyword in [
            "DEF", "DEFS", "THEOREM", "LEMMA", "PROPOSITION",
            "COROLLARY", "ASSUME", "AXIOM", "CONSTANTS",
            "CONSTANT", "VARIABLES", "VARIABLE", "EXTENDS",
            "INSTANCE", "LOCAL", "RECURSIVE",
        ] where isKeyword(keyword, at: offset) {
            return true
        }
        return isProofStepStart(at: offset)
    }

    /// One BY fact: a step reference `<1>1`, a bare name
    /// (possibly qualified `M!Op`, or a backend invocation
    /// `SMTT(...)` kept verbatim), or an arbitrary
    /// expression. A single identifier followed by a fact
    /// terminator is a name; anything else -- a comparison,
    /// an application, a parenthesised definition, a
    /// temporal formula -- is an expression fact, parsed
    /// with the ordinary expression parser, which stops
    /// at the comma separator and before a proof step.
    mutating func parseProofFact() throws(TLAError) -> TLAProofFact {
        // A nested ASSUME/PROVE fact, desugared to the
        // implication/quantification it states and
        // discharged from the context before it may be
        // assumed, like any expression fact.
        if isKeyword("ASSUME") {
            let start = position
            let expression = try parseNestedAssumeProve()
            return .expression(
                expression,
                text: proofFactText(tokens[start..<position]))
        }
        // `<1>1` is a step reference; `<>P` and `<<x, y>>`
        // start expressions.
        if isSymbol("<"),
           peek(1).isNumberOrIdentifier
               || isSymbol("*", at: 1),
           isSymbol(">", at: 2),
           peek(3).isNumberOrIdentifier
        {
            return .step(try parseProofNameFact())
        }
        if case .identifier(let name) = current.kind,
           !tlaKeywords.contains(name)
        {
            if Self.proofBackendNames.contains(name),
               isSymbol("(", at: 1)
            {
                return .name(try parseProofNameFact())
            }
            // Bare name, possibly qualified, ending at a
            // fact terminator.
            var width = 1
            if isSymbol("!", at: 1),
               case .identifier = peek(2).kind
            {
                width = 3
            }
            if isProofFactTerminator(at: width) {
                return .name(try parseProofNameFact())
            }
        }
        let start = position
        let expression = try parseExpr(
            minPrecedence: 0, bullet: nil)
        guard position > start else {
            throw error(
                "expected a BY fact, found '\(current.text)'")
        }
        return .expression(
            expression,
            text: proofFactText(tokens[start..<position]))
    }

    /// A BY fact's source text from its tokens, for
    /// unproven reasons: `x >= 1`, `Foo(x) >= 0`.
    func proofFactText(_ slice: ArraySlice<TLAToken>) -> String {
        var text = ""
        for token in slice {
            let piece = token.text
            if text.isEmpty || piece == ")" || piece == "]"
                || piece == "," || piece == "." || piece == "'"
                || piece.hasPrefix("_")
                || text.hasSuffix("(") || text.hasSuffix("[")
                || text.hasSuffix(".")
                || ((piece == "(" || piece == "[")
                    && (text.last?.isLetter == true
                        || text.last?.isNumber == true
                        || text.hasSuffix("_")
                        || text.hasSuffix("]")
                        || text.hasSuffix(")")))
            {
                text += piece
            } else {
                text += " " + piece
            }
        }
        return text
    }

    /// A BY name fact or DEF name: a step reference
    /// `<1>1`, a name (possibly qualified `M!Op`), or a
    /// backend invocation `SMTT(...)` kept verbatim so the
    /// obligation can report it.
    mutating func parseProofNameFact() throws(TLAError) -> String {
        if isProofStepStart(at: 0) || isSymbol("<") {
            // `<1>1` without the trailing period of a step.
            let line = current.line
            advance()
            let level: String
            if case .number(let value) = current.kind {
                level = String(value)
                advance()
            } else if isSymbol("*") {
                level = "*"
                advance()
            } else {
                throw error(
                    "expected a step level in BY fact", at: peek(0))
            }
            try expectSymbol(">")
            let label: String
            switch current.kind {
            case .number(let value):
                label = String(value)
                advance()
            case .identifier(let name):
                label = name
                advance()
            default:
                throw error(
                    "expected a step label in BY fact", at: peek(0))
            }
            _ = line
            return "<\(level)>\(label)"
        }
        // An infix operator definition cited by its symbol
        // (`BY DEF Automorphisms, **`, MCQuicksort): the
        // definition is stored under the symbol, and the
        // prover's DEF unfolding keys on it.
        if case .symbol(let symbol) = current.kind,
           Self.proofOperatorSymbols.contains(symbol) {
            advance()
            return symbol
        }
        let name = try expectIdentifier().name
        var fact = name
        if isSymbol("!") {
            advance()
            fact += "!" + (try expectIdentifier().name)
        }
        if isSymbol("(") {
            // Backend invocation arguments: kept verbatim,
            // balanced parentheses.
            var depth = 0
            var text = ""
            while current.kind != .end {
                if isSymbol("(") { depth += 1 }
                if isSymbol(")") { depth -= 1 }
                text += current.text
                advance()
                if depth == 0 { break }
            }
            guard depth == 0 else {
                throw error("unterminated '(' in BY fact")
            }
            fact += text
        }
        return fact
    }

    /// A sequence of steps at one level, ending with QED.
    /// Steps after QED, duplicate labels, and mixed levels
    /// are parse errors, as in SANY.
    mutating func parseProofSteps() throws(TLAError) -> [TLAProofStep] {
        var steps: [TLAProofStep] = []
        var level: Int?
        var labels: Set<String> = []
        var sawQED = false
        while isProofStepStart(at: 0) {
            // A step at another level belongs to an enclosing
            // proof (this sequence was nested under a step).
            if let level, let nextLevel = proofStepLevelAtCursor(),
               nextLevel != level {
                break
            }
            if sawQED {
                throw error("proof steps after the QED step")
            }
            let line = current.line
            advance() // <
            let stepLevel: Int?
            if case .number(let value) = current.kind {
                stepLevel = value
                advance()
            } else {
                try expectSymbol("*")
                stepLevel = nil
            }
            try expectSymbol(">")
            // A step is named (`<1>1. ...`), anonymous
            // (`<1>. USE ...`), or unnamed (`<1> USE ...`,
            // `<1> SUFFICES ...`, `<1> QED`); only a named
            // step can be cited by a BY/USE/HIDE fact.
            let label: String?
            var isQED = false
            if isSymbol(".") {
                advance()
                label = nil
            } else if Self.unnamedStepKeywords
                .contains(current.text),
                      case .identifier = current.kind,
                      !isSymbol(".", at: 1) {
                label = nil
            } else if isSymbol("(") || isSymbol("\\A")
                || isSymbol("\\E") || isSymbol("/\\")
                || isSymbol("\\/") || isSymbol("<<")
                || isSymbol("[") || isSymbol("{")
                || isSymbol("~")
                || (current.isIdentifierToken
                    && ["=", "#", "'", "(", "==", "\\in",
                        "\\subseteq", "<", ">", "<=", ">=",
                        "=>", "<=>", "/\\", "\\/"]
                        .contains(peek(1).text)) {
                // Anonymous assertion step (`<2> ((x % 2)...)`,
                // `<2> A = 0 => ...`, `<6>2 <<i, "ECHO">> ...`
                // is the numbered form below).
                label = nil
            } else {
                switch current.kind {
                case .number(let value):
                    label = String(value)
                    advance()
                case .identifier(let name):
                    label = name
                    advance()
                default:
                    throw error(
                        "expected a step label", at: peek(0))
                }
                if label == "QED" {
                    isQED = true
                }
                // The dot after a label is optional in TLAPS
                // style (`<1>a TAKE ...`, `<1>1 \A ...`).
                if isSymbol(".") { advance() }
            }
            if let stepLevel {
                if let level, level != stepLevel {
                    throw error(
                        "proof step level <\(stepLevel)> inside "
                            + "a <\(level)> proof; nest it under "
                            + "the step it proves")
                }
                level = stepLevel
            }
            if let label {
                guard labels.insert(label).inserted else {
                    throw error(
                        "duplicate proof step label '\(label)'")
                }
            }
            if !isQED, isKeyword("QED") {
                // `<1> QED`, `<1>. QED`, and the named form
                // `<1>3. QED` all close the proof.
                advance()
                if isSymbol(".") { advance() }
                isQED = true
            }
            let statement: TLAProofStatement
            if isQED {
                sawQED = true
                statement = TLAProofStatement(
                    form: .qed, assumptions: [], newNames: [],
                    goal: nil, line: line)
            } else {
                statement = try parseProofStatement(
                    allowContextSteps: true)
            }
            var proof: TLAProof?
            if isKeyword("PROOF") || isKeyword("OBVIOUS")
                || isKeyword("OMITTED") || isKeyword("BY")
                || (isProofStepStart(at: 0)
                    && stepLevel != nil
                    && (proofStepLevelAtCursor() ?? 0)
                        > (stepLevel ?? 0)) {
                // TLAPS style: the step's proof (OBVIOUS, BY,
                // or deeper steps) follows without PROOF.
                proof = try parseProof()
            }
            let annotations = proofAnnotations(aboveLine: line)
            steps.append(TLAProofStep(
                level: stepLevel, label: label,
                statement: statement, proof: proof, line: line,
                variantHint: annotations.variant,
                viaHints: annotations.via))
        }
        guard !steps.isEmpty else {
            throw error("expected proof steps after PROOF")
        }
        return steps
    }
}

// MARK: - Obligation engine

/// What a proof context knows: facts established by earlier
/// steps and ASSUME items, names the proof introduced, and
/// local DEFINEs. Obligations are discharged against it.
private struct ProofContext {
    var facts: [Expr] = []
    var extraNames: Set<String> = []
    /// Step references (`<1>1`) to the statement they
    /// established, for BY facts and QED recognition.
    var stepStatements: [String: TLAProofStatement] = [:]
    /// Step references whose obligation was discharged.
    var provedSteps: Set<String> = []
    /// The fact a discharged step established, when the
    /// statement alone does not state it: a SUFFICES or
    /// CASE step establishes `assumption => goal` for
    /// the goal it stood against, a PICK step the body
    /// it introduced. TAKE/WITNESS/DEFINE/USE/HIDE steps
    /// establish no fact and have no entry.
    var stepFacts: [String: Expr] = [:]
    /// `assumption => goal` for every discharged CASE
    /// step in scope. A goal closes from these only
    /// when the assumptions are exhaustive (their
    /// disjunction is discharged), never from one case
    /// alone.
    var caseImplications: [Expr] = []
    /// Local DEFINEs: name to body (parameterless only;
    /// parameterised defines stay unexpanded).
    var definitions: [String: Expr] = [:]
    /// Definitions folded by `HIDE DEF` (module operators
    /// and local DEFINEs alike): they do not unfold in
    /// obligations discharged against this context until
    /// `USE DEF` or a `BY DEF` citation unfolds them.
    /// Definitions start usable, unlike TLAPM.
    var hiddenDefinitions: Set<String> = []
    /// Facts removed by `HIDE` and not yet brought back
    /// by `USE` or an explicit `BY` citation. While any
    /// fact or definition is hidden, a narrowed
    /// obligation that is not discharged is unproven,
    /// never refuted: hiding only narrows the search.
    var hiddenFacts: [Expr] = []
    /// The context was reset by `USE ONLY`: only the
    /// cited facts are in it and uncited definitions
    /// stay folded. A narrowed obligation that is not
    /// discharged is unproven, never refuted, exactly
    /// as with HIDE.
    var onlyRestricted = false
    /// The `@variant` annotation in scope for temporal
    /// obligations: the theorem's, replaced by a step's
    /// own annotation for that step's subtree. Raw text,
    /// resolved against the model (and the DEFINEs in
    /// scope, which an annotation may name) when a temporal
    /// obligation is discharged.
    var variantHint: String?
    /// The `@via` annotations in scope, in chain order.
    var viaHints: [String] = []
}

private struct TheoremEngine {
    let model: AnalyzedModel
    /// The SMT backend for obligations the linear fragment
    /// cannot decide, when configured. A `BY SMTT(...)`
    /// step requests the backend explicitly and discovers
    /// a solver even when this is nil.
    let smt: SMTBackendOptions?
    /// The Isabelle/Zenon backends a `BY Isabelle` /
    /// `BY Zenon` step requests, when configured; a step
    /// discovers an executable when these are nil.
    let isabelle: IsabelleBackendOptions?
    let zenon: ZenonBackendOptions?
    /// Statements of theorems proved earlier in the module,
    /// by name, usable as BY facts.
    var provedTheorems: [String: Expr] = [:]
    /// Named ASSUME statements, usable as BY/USE facts.
    var namedAssumptions: [String: Expr] = [:]
    /// The temporal proof engine, built on first use: its
    /// invariant hypothesis is proved once per module.
    var temporalEngine: TemporalProver?
    /// The antecedent fairness the cached engine was built
    /// with, as a signature; a theorem assuming different
    /// fairness gets a fresh engine.
    var temporalEngineFairness: String?
    /// The API/CLI ranking and intermediates, applied to
    /// every theorem's temporal obligations and overriding
    /// `@variant` / `@via` annotations, as the API
    /// arguments override source tags.
    var variantOverride: (name: String, expression: Expr)?
    var viaOverride: [ViaPredicate]?
    /// The standard modules in scope for library lemmas:
    /// the module's `EXTENDS` list (as lowering augmented
    /// it with what sibling modules bring) plus the
    /// standard hierarchy. See LibraryLemmas.swift.
    var extendedModules: Set<String> = []
    /// Library lemma statements already discharged in
    /// this module, by lemma name: a citation discharges
    /// the statement from no context once, then reuses it.
    var dischargedLemmas: [String: Expr] = [:]

    mutating func prove(_ theorem: TLATheorem) -> TheoremProofResult {
        let name = theorem.name
            ?? "theorem at line \(theorem.line)"
        var context = ProofContext()
        context.extraNames.formUnion(theorem.statement.newNames)
        context.facts += theorem.statement.assumptions
        context.variantHint = theorem.variantHint
        context.viaHints = theorem.viaHints
        let goal = theorem.statement.goal
        var obligations: [TheoremObligation] = []
        discharge(
            goal: goal, proof: theorem.proof, context: &context,
            name: name, line: theorem.line, into: &obligations)
        let result = TheoremProofResult(
            kind: theorem.kind, name: name, line: theorem.line,
            obligations: obligations)
        if result.isProved, let declared = theorem.name,
           let established = establishedFact(theorem.statement) {
            provedTheorems[declared] = established
        }
        return result
    }

    /// Discharges one goal under one proof (or none),
    /// appending obligations. A structured proof's steps
    /// become obligations of their own; the QED step closes
    /// the goal from the steps before it.
    mutating func discharge(
        goal: Expr?,
        proof: TLAProof?,
        context: inout ProofContext,
        name: String,
        line: Int,
        into obligations: inout [TheoremObligation]
    ) {
        guard let proof else {
            obligations.append(obligation(
                goal: goal, context: context, name: name,
                line: line, byFacts: nil))
            return
        }
        switch proof {
        case .omitted(let proofLine):
            obligations.append(TheoremObligation(
                name: name, line: proofLine,
                status: .unproven(
                    reason: "proof OMITTED: the obligation is "
                        + "reported, not discharged")))
        case .obvious:
            obligations.append(obligation(
                goal: goal, context: context, name: name,
                line: line, byFacts: nil))
        case .by(let facts, let defs, let only, _):
            obligations.append(obligation(
                goal: goal, context: context, name: name,
                line: line,
                byFacts: (facts, defs, only)))
        case .steps(let steps):
            dischargeSteps(
                steps, goal: goal, context: &context,
                name: name, into: &obligations)
        }
    }

    mutating func dischargeSteps(
        _ steps: [TLAProofStep],
        goal: Expr?,
        context: inout ProofContext,
        name: String,
        into obligations: inout [TheoremObligation]
    ) {
        var currentGoal = goal
        var sawQED = false
        for step in steps {
            let stepName = "\(name) \(step.reference)"
            // A step's own @variant/@via annotations replace
            // the enclosing scope's for this step's subtree
            // (nested steps included), then restore.
            let savedVariantHint = context.variantHint
            let savedViaHints = context.viaHints
            if let hint = step.variantHint {
                context.variantHint = hint
            }
            if !step.viaHints.isEmpty {
                context.viaHints = step.viaHints
            }
            switch step.statement.form {
            case .qed:
                sawQED = true
                let before = obligations.count
                discharge(
                    goal: currentGoal, proof: step.proof,
                    context: &context, name: stepName,
                    line: step.line, into: &obligations)
                if obligations[before...].allSatisfy(\.isProved) {
                    context.provedSteps.insert(step.reference)
                }
            case .suffices:
                // SUFFICES P: P must imply the goal, and P
                // becomes the goal of the remaining steps.
                // SUFFICES ASSUME A PROVE B: the statement
                // `A => B` must imply the goal, B becomes
                // the goal, and A (with any introduced
                // names) enters the context for the
                // remaining steps of this proof sequence
                // only -- the enclosing sequence's context
                // is a copy this one cannot reach.
                let before = obligations.count
                var sufficesImplication: Expr?
                if let sufficesGoal = step.statement.goal,
                   let currentGoal {
                    let suffices: Expr
                    if step.statement.assumptions.isEmpty {
                        suffices = sufficesGoal
                    } else {
                        let antecedent = step.statement
                            .assumptions.dropFirst()
                            .reduce(
                                step.statement.assumptions[0]
                            ) {
                                Expr(
                                    .binary(.and, $0, $1),
                                    line: step.line)
                            }
                        suffices = Expr(
                            .binary(
                                .implies, antecedent,
                                sufficesGoal),
                            line: step.line)
                    }
                    let implication = Expr(
                        .binary(.implies, suffices, currentGoal),
                        line: step.line)
                    sufficesImplication = implication
                    // The step's own proof gets a copy:
                    // context steps inside it (USE/HIDE, a
                    // nested SUFFICES ASSUME) scope to that
                    // proof and must not leak assumptions
                    // into the remaining steps here.
                    var proofContext = context
                    discharge(
                        goal: implication, proof: step.proof,
                        context: &proofContext, name: stepName,
                        line: step.line, into: &obligations)
                } else {
                    obligations.append(TheoremObligation(
                        name: stepName, line: step.line,
                        status: .unproven(
                            reason: "SUFFICES without a goal")))
                }
                if obligations[before...].allSatisfy(\.isProved) {
                    context.provedSteps.insert(step.reference)
                    if let sufficesImplication {
                        context.stepFacts[step.reference] =
                            sufficesImplication
                    }
                }
                context.facts += step.statement.assumptions
                context.extraNames.formUnion(
                    step.statement.newNames)
                currentGoal = step.statement.goal
                context.stepStatements[step.reference] =
                    step.statement
            case .caseStep:
                // CASE P: the goal under the extra assumption
                // P; P does not leak into the outer context.
                // A discharged CASE establishes `P => goal`
                // for the goal it stood against; the goal
                // itself closes from CASE steps only when
                // their assumptions are exhaustive (see
                // `caseSplitCloses`), never from one case
                // whose assumption is not itself discharged.
                var caseContext = context
                if let assumption = step.statement.goal {
                    caseContext.facts.append(assumption)
                    // sums_even's `<2> USE <1>2` inside the
                    // CASE step <1>2 itself: within the case
                    // proof the step reference names the case
                    // assumption, which holds there. The
                    // outer context records only the
                    // implication, after discharge.
                    caseContext.stepStatements[step.reference] =
                        step.statement
                    caseContext.stepFacts[step.reference] =
                        assumption
                    caseContext.provedSteps.insert(step.reference)
                }
                let before = obligations.count
                discharge(
                    goal: currentGoal, proof: step.proof,
                    context: &caseContext, name: stepName,
                    line: step.line, into: &obligations)
                if obligations[before...].allSatisfy(\.isProved),
                   let assumption = step.statement.goal,
                   let currentGoal {
                    let implication = Expr(
                        .binary(
                            .implies, assumption, currentGoal),
                        line: step.line)
                    context.provedSteps.insert(step.reference)
                    context.stepFacts[step.reference] =
                        implication
                    if !context.caseImplications.contains(
                        where: { exprsEqual($0, implication) }
                    ) {
                        context.caseImplications
                            .append(implication)
                    }
                }
                context.stepStatements[step.reference] =
                    step.statement
            case .define:
                obligations.append(applyDefine(
                    step, goal: currentGoal,
                    context: &context, name: stepName))
                context.stepStatements[step.reference] =
                    step.statement
            case .take:
                let (outcome, newGoal) = applyTake(
                    step, goal: currentGoal,
                    context: &context, name: stepName)
                obligations.append(outcome)
                if outcome.isProved {
                    currentGoal = newGoal
                }
                context.stepStatements[step.reference] =
                    step.statement
            case .pick:
                applyPick(
                    step, goal: currentGoal,
                    context: &context, name: stepName,
                    into: &obligations)
                context.stepStatements[step.reference] =
                    step.statement
            case .witness:
                if let newGoal = applyWitness(
                    step, goal: currentGoal,
                    context: &context, name: stepName,
                    into: &obligations) {
                    currentGoal = newGoal
                }
                context.stepStatements[step.reference] =
                    step.statement
            case .use, .hide:
                // USE/HIDE adjust the context for the rest
                // of this proof sequence. They take no
                // proof of their own; the step obligation
                // records whether every named fact and
                // definition could be brought in (USE) or
                // taken out (HIDE).
                let outcome: TheoremObligation
                if step.proof != nil {
                    let keyword =
                        if case .use = step.statement.form {
                            "USE"
                        } else {
                            "HIDE"
                        }
                    outcome = TheoremObligation(
                        name: stepName, line: step.line,
                        status: .unproven(
                            reason: "\(keyword) steps take "
                                + "no proof"))
                } else {
                    outcome = applyContextStep(
                        step, context: &context, name: stepName)
                }
                obligations.append(outcome)
                if step.label != nil {
                    context.stepStatements[step.reference] =
                        step.statement
                    if outcome.isProved {
                        context.provedSteps.insert(step.reference)
                    }
                }
            case .plain, .have, .assumeProve:
                var stepContext = context
                stepContext.extraNames.formUnion(
                    step.statement.newNames)
                stepContext.facts += step.statement.assumptions
                let before = obligations.count
                discharge(
                    goal: step.statement.goal, proof: step.proof,
                    context: &stepContext, name: stepName,
                    line: step.line, into: &obligations)
                context.stepStatements[step.reference] =
                    step.statement
                if obligations[before...].allSatisfy(\.isProved),
                   let established = establishedFact(
                       step.statement) {
                    context.provedSteps.insert(step.reference)
                    addFact(established, to: &context)
                    context.extraNames.formUnion(
                        step.statement.newNames)
                }
            }
            context.variantHint = savedVariantHint
            context.viaHints = savedViaHints
        }
        if !sawQED {
            obligations.append(TheoremObligation(
                name: name, line: steps.last?.line ?? 0,
                status: .unproven(
                    reason: "structured proof has no QED step")))
        }
    }

    /// The fact a proved statement establishes from its
    /// statement alone: the goal itself, or
    /// `assumptions => goal` for ASSUME/PROVE, so citing
    /// the statement where its assumptions do not hold
    /// proves nothing. SUFFICES, CASE, and PICK steps
    /// establish the fact recorded in `stepFacts` when
    /// they were discharged; TAKE, WITNESS, DEFINE, USE,
    /// and HIDE steps transform the goal or the context
    /// and establish no fact a citation could use.
    func establishedFact(
        _ statement: TLAProofStatement
    ) -> Expr? {
        switch statement.form {
        case .plain, .have, .assumeProve:
            break
        default:
            return nil
        }
        guard let goal = statement.goal else { return nil }
        guard !statement.assumptions.isEmpty else {
            return goal
        }
        let antecedent = statement.assumptions.dropFirst()
            .reduce(statement.assumptions[0]) {
                Expr(
                    .binary(.and, $0, $1), line: statement.line)
            }
        return Expr(
            .binary(.implies, antecedent, goal),
            line: statement.line)
    }

    /// The fact a discharged step established, by
    /// reference: the recorded `stepFacts` entry when
    /// there is one, else what its statement states.
    func establishedFact(
        for reference: String, context: ProofContext
    ) -> Expr? {
        if let recorded = context.stepFacts[reference] {
            return recorded
        }
        guard let statement =
            context.stepStatements[reference]
        else { return nil }
        return establishedFact(statement)
    }

    // MARK: - Step-structure checking

    /// An expression with local DEFINEs substituted and
    /// module operators expanded (hidden definitions
    /// stay folded), for comparing a step against the
    /// goal or a fact it claims to match.
    func normalized(
        _ expression: Expr, context: ProofContext
    ) -> Expr {
        expandOperators(
            substitutingDefinitions(
                expression,
                definitions: effectiveDefinitions(context)),
            operators: usableOperators(context))
    }

    /// Why an introduced name is not fresh, or nil when
    /// every name may be introduced: it must not already
    /// name a variable, constant, operator, definition,
    /// or earlier introduced name, and must not be read
    /// free by the context facts or the goal (facts
    /// about an outer name must not leak onto the
    /// introduced one).
    func introductionProblem(
        _ names: [String], context: ProofContext,
        goal: Expr?
    ) -> String? {
        if Set(names).count != names.count {
            return "duplicate introduced name"
        }
        let taken = Set(model.variables.map(\.name))
            .union(model.constants.map(\.name))
            .union(model.operatorsByName.keys)
            .union(context.extraNames)
            .union(context.definitions.keys)
            .union(provedTheorems.keys)
            .union(context.facts.flatMap {
                freeIdentifiers($0)
            })
            .union(goal.map { freeIdentifiers($0) } ?? [])
        return names.first { taken.contains($0) }
    }

    func membershipFact(
        _ name: String, domain: Expr, line: Int
    ) -> Expr {
        Expr(
            .binary(
                .membership,
                Expr(.identifier(name), line: line), domain),
            line: line)
    }

    /// The membership a binder introduction records: a
    /// plain binder's `n \in S`, or a tuple binder's
    /// `<<a, b>> \in S` over its component names. The
    /// fragment decomposes the tuple form over a
    /// product set or a set of tuples, so the
    /// components' facts are usable at QED.
    func binderMembershipFact(
        _ binder: TLABinder, domain: Expr, line: Int
    ) -> Expr {
        guard let tupleNames = binder.tupleNames else {
            return membershipFact(
                binder.name, domain: domain, line: line)
        }
        return Expr(
            .binary(
                .membership,
                Expr(
                    .arrayLiteral(tupleNames.map {
                        Expr(.identifier($0), line: line)
                    }),
                    line: line),
                domain),
            line: line)
    }

    /// Whether two binders have the same shape: both
    /// plain, or both tuple binders of the same arity.
    /// A TAKE/PICK binder must match the shape of the
    /// goal/fact binder it introduces, component by
    /// component (renaming is allowed).
    func binderShapesMatch(
        _ left: TLABinder, _ right: TLABinder
    ) -> Bool {
        left.tupleNames?.count == right.tupleNames?.count
    }

    func conjunction(
        _ parts: [Expr], line: Int
    ) -> Expr {
        parts.dropFirst().reduce(parts[0]) {
            Expr(.binary(.and, $0, $1), line: line)
        }
    }

    /// Substitutes binder names through a mapping;
    /// nil when a binder inside would capture a name a
    /// replacement mentions.
    func substitutingNames(
        _ expression: Expr, mapping: [String: Expr]
    ) -> Expr? {
        guard !mapping.isEmpty else { return expression }
        return substituting(
            expression,
            replacementFreeNames: Set(
                mapping.values.flatMap {
                    freeIdentifiers($0)
                }),
            replace: { mapping[$0] })
    }

    /// DEFINE: every definition must be parameterless
    /// (parameterised defines are outside the fragment)
    /// and introduce a fresh name. Shadowing a variable
    /// or operator would rewrite the goal and facts
    /// that read the outer name, so it is unproven and
    /// records nothing; the step is atomic.
    mutating func applyDefine(
        _ step: TLAProofStep, goal: Expr?,
        context: inout ProofContext, name: String
    ) -> TheoremObligation {
        func unproven(_ reason: String) -> TheoremObligation {
            TheoremObligation(
                name: name, line: step.line,
                status: .unproven(reason: reason))
        }
        guard case .define(let definitions) =
            step.statement.form
        else { return unproven("not a DEFINE step") }
        if step.proof != nil {
            return unproven("DEFINE steps take no proof")
        }
        let definedNames = definitions.map(\.name)
        for definition in definitions {
            if !definition.parameters.isEmpty {
                return unproven(
                    "DEFINE \(definition.name): "
                        + "parameterised definitions are "
                        + "outside the prover fragment; "
                        + "nothing was defined")
            }
            if let problem = introductionProblem(
                [definition.name], context: context,
                goal: goal) {
                return unproven(
                    "DEFINE \(problem): the name would "
                        + "shadow a name already in scope; "
                        + "nothing was defined")
            }
            if definedNames.filter({
                $0 == definition.name
            }).count > 1 {
                return unproven(
                    "DEFINE \(definition.name): defined "
                        + "twice in one step; nothing was "
                        + "defined")
            }
            let sibling = freeIdentifiers(definition.body)
                .intersection(definedNames)
            if !sibling.isEmpty {
                return unproven(
                    "DEFINE \(definition.name): the body "
                        + "mentions "
                        + sibling.sorted()
                            .joined(separator: ", ")
                        + ", defined in the same step; "
                        + "nothing was defined")
            }
        }
        for definition in definitions {
            context.definitions[definition.name] =
                definition.body
        }
        context.provedSteps.insert(step.reference)
        return TheoremObligation(
            name: name, line: step.line, status: .proved)
    }

    /// TAKE: introduces binders of a universal goal.
    /// The goal must be universally quantified, the
    /// TAKE binders must match its first binders'
    /// domains (renaming is allowed), and the introduced
    /// names must be fresh. The remaining goal is the
    /// body under the introduced names, still quantified
    /// over any binders not taken. An invalid TAKE is
    /// unproven and introduces nothing: the goal and
    /// context are unchanged.
    mutating func applyTake(
        _ step: TLAProofStep, goal: Expr?,
        context: inout ProofContext, name: String
    ) -> (TheoremObligation, Expr?) {
        func unproven(
            _ reason: String
        ) -> (TheoremObligation, Expr?) {
            (TheoremObligation(
                name: name, line: step.line,
                status: .unproven(reason: reason)), goal)
        }
        guard case .take(let binders) = step.statement.form
        else { return unproven("not a TAKE step") }
        if step.proof != nil {
            return unproven("TAKE steps take no proof")
        }
        guard let goal,
              case .quantified(
                let isUniversal, let goalBinders, let body)
                = normalized(goal, context: context).kind,
              isUniversal
        else {
            return unproven(
                "TAKE: the current goal is not universally "
                    + "quantified; TAKE introduces nothing")
        }
        guard binders.count <= goalBinders.count else {
            return unproven(
                "TAKE: more binders than the universal "
                    + "goal has; TAKE introduces nothing")
        }
        for (binder, goalBinder) in zip(
            binders, goalBinders) {
            guard binderShapesMatch(binder, goalBinder)
            else {
                return unproven(
                    "TAKE \(binder.name): the binder "
                        + "does not match the goal "
                        + "binder's tuple shape (plain "
                        + "versus tuple, or tuple arity); "
                        + "TAKE introduces nothing")
            }
            guard exprsEqual(
                normalized(binder.domain, context: context),
                normalized(
                    goalBinder.domain, context: context))
            else {
                return unproven(
                    "TAKE \(binder.name): the domain does "
                        + "not match the goal binder's "
                        + "domain; TAKE introduces nothing")
            }
        }
        let names = binders.flatMap(\.boundNames)
        if let problem = introductionProblem(
            names, context: context, goal: goal) {
            return unproven(
                "TAKE \(problem): the introduced name is "
                    + "not fresh (it already names a "
                    + "variable, constant, operator, or "
                    + "definition, or the context reads "
                    + "it); TAKE introduces nothing")
        }
        var mapping: [String: Expr] = [:]
        for (binder, goalBinder) in zip(
            binders, goalBinders) {
            for (name, goalName) in zip(
                binder.boundNames, goalBinder.boundNames) {
                mapping[goalName] = Expr(
                    .identifier(name), line: step.line)
            }
        }
        guard let newBody = substitutingNames(
            body, mapping: mapping)
        else {
            return unproven(
                "TAKE: an introduced name would be "
                    + "captured by a binder in the goal "
                    + "body; TAKE introduces nothing")
        }
        var remaining: [TLABinder] = []
        for goalBinder in goalBinders.dropFirst(
            binders.count) {
            guard let domain = substitutingNames(
                goalBinder.domain, mapping: mapping)
            else {
                return unproven(
                    "TAKE: an introduced name would be "
                        + "captured by a remaining binder's "
                        + "domain; TAKE introduces nothing")
            }
            remaining.append(TLABinder(
                name: goalBinder.name, domain: domain,
                tupleNames: goalBinder.tupleNames))
        }
        context.extraNames.formUnion(names)
        for (binder, goalBinder) in zip(
            binders, goalBinders) {
            context.facts.append(binderMembershipFact(
                binder, domain: goalBinder.domain,
                line: step.line))
        }
        context.provedSteps.insert(step.reference)
        let newGoal = remaining.isEmpty
            ? newBody
            : Expr(
                .quantified(
                    isUniversal: true, binders: remaining,
                    body: newBody),
                line: step.line)
        return (TheoremObligation(
            name: name, line: step.line, status: .proved),
            newGoal)
    }

    /// PICK: introduces names from an existential. The
    /// existential must already be in context (assumed
    /// or discharged as a step, matching binders and
    /// body up to renaming), or the step's own proof
    /// must discharge it. The introduced names must be
    /// fresh; their memberships and the body enter the
    /// context. Otherwise the step is unproven and
    /// introduces nothing.
    mutating func applyPick(
        _ step: TLAProofStep, goal: Expr?,
        context: inout ProofContext, name: String,
        into obligations: inout [TheoremObligation]
    ) {
        func unproven(_ reason: String) {
            obligations.append(TheoremObligation(
                name: name, line: step.line,
                status: .unproven(reason: reason)))
        }
        guard case .pick(let binders) = step.statement.form,
              let body = step.statement.goal
        else {
            unproven("not a PICK step")
            return
        }
        let names = binders.flatMap(\.boundNames)
        if let problem = introductionProblem(
            names, context: context, goal: goal) {
            unproven(
                "PICK \(problem): the introduced name is "
                    + "not fresh (it already names a "
                    + "variable, constant, operator, or "
                    + "definition, or the context reads "
                    + "it); PICK introduces nothing")
            return
        }
        let known = context.facts.contains { fact in
            guard case .quantified(
                let isUniversal, let factBinders, let factBody)
                = normalized(fact, context: context).kind,
                !isUniversal,
                factBinders.count == binders.count
            else { return false }
            for (binder, factBinder) in zip(
                binders, factBinders) {
                guard binderShapesMatch(binder, factBinder),
                      exprsEqual(
                        normalized(
                            binder.domain, context: context),
                        normalized(
                            factBinder.domain,
                            context: context))
                else { return false }
            }
            var mapping: [String: Expr] = [:]
            for (binder, factBinder) in zip(
                binders, factBinders) {
                for (name, factName) in zip(
                    binder.boundNames,
                    factBinder.boundNames) {
                    mapping[factName] = Expr(
                        .identifier(name), line: step.line)
                }
            }
            guard let renamed = substitutingNames(
                factBody, mapping: mapping)
            else { return false }
            return exprsEqual(
                normalized(renamed, context: context),
                normalized(body, context: context))
        }
        if let proof = step.proof {
            // The step's own proof discharges the
            // existential it picks from, in a context
            // copy so nothing inside it leaks out.
            let existential = Expr(
                .quantified(
                    isUniversal: false, binders: binders,
                    body: body),
                line: step.line)
            var proofContext = context
            let before = obligations.count
            discharge(
                goal: existential, proof: proof,
                context: &proofContext, name: name,
                line: step.line, into: &obligations)
            guard obligations[before...]
                .allSatisfy(\.isProved)
            else { return }
        } else if !known {
            unproven(
                "PICK: no matching existential fact is in "
                    + "context (assumed or discharged), "
                    + "and the step has no proof of one; "
                    + "PICK introduces nothing")
            return
        } else {
            obligations.append(TheoremObligation(
                name: name, line: step.line,
                status: .proved))
        }
        context.extraNames.formUnion(names)
        for binder in binders {
            context.facts.append(binderMembershipFact(
                binder, domain: binder.domain,
                line: step.line))
        }
        addFact(body, to: &context)
        context.stepFacts[step.reference] = body
        context.provedSteps.insert(step.reference)
    }

    /// WITNESS: supplies witnesses for an existential
    /// goal. Each witness may be annotated with its
    /// domain (`WITNESS e \\in S`), which must match the
    /// goal binder's; the memberships are discharged
    /// (by the step's proof when it has one) before the
    /// goal becomes the body under the witnesses, still
    /// quantified over any binders not witnessed. An
    /// invalid WITNESS is unproven and leaves the goal
    /// unchanged; a membership that does not hold is
    /// unproven, never a refutation of the theorem.
    /// Returns the new goal when the step discharged.
    mutating func applyWitness(
        _ step: TLAProofStep, goal: Expr?,
        context: inout ProofContext, name: String,
        into obligations: inout [TheoremObligation]
    ) -> Expr? {
        func unproven(_ reason: String) -> Expr? {
            obligations.append(TheoremObligation(
                name: name, line: step.line,
                status: .unproven(reason: reason)))
            return nil
        }
        guard case .witness(let witnesses) =
            step.statement.form
        else { return unproven("not a WITNESS step") }
        guard let goal,
              case .quantified(
                let isUniversal, let goalBinders, let body)
                = normalized(goal, context: context).kind,
              !isUniversal
        else {
            return unproven(
                "WITNESS: the current goal is not "
                    + "existentially quantified; WITNESS "
                    + "supplies nothing")
        }
        guard witnesses.count <= goalBinders.count else {
            return unproven(
                "WITNESS: more witnesses than the "
                    + "existential goal has binders; "
                    + "WITNESS supplies nothing")
        }
        var values: [Expr] = []
        for (witness, goalBinder) in zip(
            witnesses, goalBinders) {
            if case .binary(
                .membership, let value, let domain)
                = witness.kind {
                guard exprsEqual(
                    normalized(domain, context: context),
                    normalized(
                        goalBinder.domain,
                        context: context))
                else {
                    return unproven(
                        "WITNESS: the annotated domain "
                            + "does not match the goal "
                            + "binder's domain; WITNESS "
                            + "supplies nothing")
                }
                values.append(value)
            } else {
                values.append(witness)
            }
        }
        var mapping: [String: Expr] = [:]
        var memberships: [Expr] = []
        for (value, goalBinder) in zip(
            values, goalBinders) {
            guard let domain = substitutingNames(
                goalBinder.domain, mapping: mapping)
            else {
                return unproven(
                    "WITNESS: a witness would be captured "
                        + "by a binder domain; WITNESS "
                        + "supplies nothing")
            }
            memberships.append(Expr(
                .binary(.membership, value, domain),
                line: step.line))
            if let tupleNames = goalBinder.tupleNames {
                // A tuple binder's witness is read
                // componentwise: a tuple literal's
                // elements (whose arity must match),
                // or `value[1]`, `value[2]`, ... for
                // any other expression. The membership
                // above is still the whole witness in
                // the binder's domain.
                let components: [Expr]
                if case .arrayLiteral(let elements) =
                    value.kind {
                    guard elements.count
                        == tupleNames.count
                    else {
                        return unproven(
                            "WITNESS: the tuple witness "
                                + "has \(elements.count) "
                                + "components for a "
                                + "\(tupleNames.count)"
                                + "-component tuple "
                                + "binder; WITNESS "
                                + "supplies nothing")
                    }
                    components = elements
                } else {
                    components = tupleNames.indices.map {
                        Expr(
                            .tlaIndex(
                                base: value,
                                key: Expr(
                                    .literal(.int($0 + 1)),
                                    line: step.line)),
                            line: step.line)
                    }
                }
                for (name, component) in zip(
                    tupleNames, components) {
                    mapping[name] = component
                }
            } else {
                mapping[goalBinder.name] = value
            }
        }
        guard let newBody = substitutingNames(
            body, mapping: mapping)
        else {
            return unproven(
                "WITNESS: a witness would be captured by "
                    + "a binder in the goal body; WITNESS "
                    + "supplies nothing")
        }
        var remaining: [TLABinder] = []
        for goalBinder in goalBinders.dropFirst(
            witnesses.count) {
            guard let domain = substitutingNames(
                goalBinder.domain, mapping: mapping)
            else {
                return unproven(
                    "WITNESS: a witness would be captured "
                        + "by a remaining binder's domain; "
                        + "WITNESS supplies nothing")
            }
            remaining.append(TLABinder(
                name: goalBinder.name, domain: domain,
                tupleNames: goalBinder.tupleNames))
        }
        let membershipGoal = conjunction(
            memberships, line: step.line)
        let before = obligations.count
        if let proof = step.proof {
            var proofContext = context
            discharge(
                goal: membershipGoal, proof: proof,
                context: &proofContext, name: name,
                line: step.line, into: &obligations)
        } else {
            obligations.append(obligation(
                goal: membershipGoal, context: context,
                name: name, line: step.line, byFacts: nil))
        }
        // A membership that does not hold refutes the
        // witness, not the theorem: report it unproven.
        for index in before..<obligations.count {
            switch obligations[index].status {
            case .refuted, .refutedState:
                obligations[index] = TheoremObligation(
                    name: obligations[index].name,
                    line: obligations[index].line,
                    status: .unproven(
                        reason: "WITNESS: the witness "
                            + "membership does not hold; "
                            + "WITNESS supplies nothing"))
            case .proved, .unproven:
                break
            }
        }
        guard obligations[before...]
            .allSatisfy(\.isProved)
        else { return nil }
        context.provedSteps.insert(step.reference)
        return remaining.isEmpty
            ? newBody
            : Expr(
                .quantified(
                    isUniversal: false, binders: remaining,
                    body: newBody),
                line: step.line)
    }

    /// Whether discharged CASE steps close a goal: some
    /// `assumption => goal` implications (recorded CASE
    /// steps, or cited into the facts by BY/USE) whose
    /// assumptions are exhaustive -- a complementary
    /// pair, an assumption already in context, or a
    /// disjunction the fragment discharges from the
    /// facts. One case alone closes the goal only when
    /// its assumption is itself discharged.
    mutating func caseSplitCloses(
        goal: Expr, facts: [Expr], context: ProofContext
    ) -> Bool {
        let definitions = effectiveDefinitions(context)
        var antecedents: [Expr] = []
        let implications = facts
            + context.caseImplications.map {
                substitutingDefinitions(
                    $0, definitions: definitions)
            }
        for implication in implications {
            guard case .binary(
                .implies, let antecedent, let consequent)
                = implication.kind,
                exprsEqual(consequent, goal),
                !antecedents.contains(where: {
                    exprsEqual($0, antecedent)
                })
            else { continue }
            antecedents.append(antecedent)
        }
        guard !antecedents.isEmpty else { return false }
        for antecedent in antecedents {
            if case .literal(.bool(true)) =
                antecedent.kind {
                return true
            }
            if facts.contains(where: {
                exprsEqual($0, antecedent)
            }) {
                return true
            }
            if case .unary(.not, let inner) =
                antecedent.kind,
               antecedents.contains(where: {
                   exprsEqual($0, inner)
               }) {
                return true
            }
        }
        let disjunction = antecedents.dropFirst().reduce(
            antecedents[0]) {
            Expr(.binary(.or, $0, $1), line: goal.line)
        }
        return dischargeGoal(
            disjunction, facts: facts, context: context,
            name: "", line: goal.line).isProved
    }

    /// Whether two expressions are the same fact, modulo
    /// local DEFINE unfolding.
    func factsMatch(
        _ left: Expr, _ right: Expr, context: ProofContext
    ) -> Bool {
        exprsEqual(left, right)
            || exprsEqual(
                substitutingDefinitions(
                    left, definitions: context.definitions),
                substitutingDefinitions(
                    right, definitions: context.definitions))
    }

    /// Adds a fact to the context (once), bringing it
    /// back from the hidden list if it was there.
    func addFact(_ fact: Expr, to context: inout ProofContext) {
        if !context.facts.contains(where: {
            factsMatch($0, fact, context: context)
        }) {
            context.facts.append(fact)
        }
        let snapshot = context
        context.hiddenFacts.removeAll {
            factsMatch($0, fact, context: snapshot)
        }
    }

    /// Removes every matching fact from the context,
    /// recording it as hidden. Returns whether anything
    /// was removed.
    @discardableResult
    func removeFact(
        _ fact: Expr, from context: inout ProofContext
    ) -> Bool {
        let before = context.facts.count
        let snapshot = context
        context.facts.removeAll {
            factsMatch($0, fact, context: snapshot)
        }
        guard context.facts.count != before else {
            return false
        }
        if !context.hiddenFacts.contains(where: {
            factsMatch($0, fact, context: context)
        }) {
            context.hiddenFacts.append(fact)
        }
        return true
    }

    func isDefinition(
        _ name: String, context: ProofContext
    ) -> Bool {
        model.operatorsByName[name] != nil
            || context.definitions[name] != nil
    }

    /// The local DEFINEs that unfold in this context:
    /// all of them except the hidden ones.
    func effectiveDefinitions(
        _ context: ProofContext
    ) -> [String: Expr] {
        context.definitions.filter {
            !context.hiddenDefinitions.contains($0.key)
        }
    }

    /// The module operators that unfold in this context:
    /// all of them except the hidden ones. A hidden
    /// definition stays folded -- an opaque proposition
    /// -- however it is reached, including through
    /// another definition that mentions it.
    func usableOperators(
        _ context: ProofContext
    ) -> [String: AnalyzedOperator] {
        model.operatorsByName.filter {
            !context.hiddenDefinitions.contains($0.key)
        }
    }

    /// The hidden definitions an expression mentions, by
    /// identifier or operator application.
    func hiddenMentions(
        in expression: Expr, context: ProofContext
    ) -> [String] {
        guard !context.hiddenDefinitions.isEmpty else {
            return []
        }
        var mentioned: Set<String> = []
        func visit(_ expr: Expr) {
            switch expr.kind {
            case .identifier(let name),
                 .functionCall(let name, _):
                if context.hiddenDefinitions.contains(name) {
                    mentioned.insert(name)
                }
            default:
                break
            }
            for child in expressionChildren(of: expr) {
                visit(child)
            }
        }
        visit(expression)
        return mentioned.sorted()
    }

    func hiddenDefinitionReason(
        _ names: [String], only: Bool = false
    ) -> String {
        if only {
            return "the goal mentions definition(s) "
                + names.joined(separator: ", ")
                + " not cited under BY ONLY / USE ONLY; "
                + "cite them in the DEF list or drop "
                + "ONLY -- the narrowed obligation is "
                + "unproven, not refuted"
        }
        return "the goal mentions hidden definition(s) "
            + names.joined(separator: ", ")
            + " (HIDE DEF); USE DEF or BY DEF unfolds "
            + "them -- the narrowed obligation is "
            + "unproven, not refuted"
    }

    /// Every definition name a context could unfold:
    /// module operators and local DEFINEs. Under
    /// `BY ONLY` / `USE ONLY` all of them stay folded
    /// except the cited ones, as in TLAPM, where
    /// definitions are not usable by default.
    func allDefinitionNames(
        _ context: ProofContext
    ) -> Set<String> {
        Set(model.operatorsByName.keys)
            .union(context.definitions.keys)
    }

    /// Whether a BY name invokes the PTL backend.
    func isPTLInvocation(_ factName: String) -> Bool {
        factName == "PTL" || factName.hasPrefix("PTL(")
    }

    /// Whether an expression mentions a temporal
    /// operator anywhere (leads-to, eventually, always),
    /// so a bare `BY PTL` is attempted by the built-in
    /// temporal rules rather than reported unavailable
    /// outright.
    func mentionsTemporal(_ expression: Expr) -> Bool {
        switch expression.kind {
        case .leadsTo, .eventually, .always:
            return true
        default:
            return expressionChildren(of: expression)
                .contains { mentionsTemporal($0) }
        }
    }

    /// Definition names cited bare in a fact list.
    func citedDefinitionNames(
        _ facts: [TLAProofFact], context: ProofContext
    ) -> Set<String> {
        var names: Set<String> = []
        for fact in facts {
            if case .name(let factName) = fact,
               isDefinition(factName, context: context) {
                names.insert(factName)
            }
        }
        return names
    }

    /// Resolves a `BY`/`USE`/`HIDE` name citation against
    /// the library lemmas (LibraryLemmas.swift), after the
    /// caller has given a proved theorem and a definition
    /// of the same name their precedence. Nil when the
    /// citation names no library lemma at all. A lemma
    /// whose module is not `EXTENDS`-ed fails naming the
    /// module to add. An in-scope lemma's statement is
    /// discharged from no context -- the citation is not
    /// trusted -- and only then returned as a fact; a
    /// statement the engine cannot discharge fails with
    /// the lemma named, never assumed. Discharged
    /// statements are cached for the module.
    mutating func libraryLemmaFact(
        _ citation: String,
        keyword: String,
        name: String,
        line: Int
    ) -> (fact: Expr?, failure: String?)? {
        guard let resolved = resolveLibraryLemma(
            citation, extendedModules: extendedModules)
        else { return nil }
        let lemma = resolved.lemma
        guard resolved.inScope else {
            return (nil, "\(keyword) \(citation): library "
                + "lemma of \(lemma.module), which is not "
                + "EXTENDS-ed; add EXTENDS \(lemma.module) "
                + "to cite it")
        }
        if let cached = dischargedLemmas[lemma.name] {
            return (cached, nil)
        }
        let statement: Expr
        do {
            statement = try parseHintExpression(
                lemma.statement, tla: true,
                what: "library lemma")
        } catch {
            return (nil, "\(keyword) \(citation): library "
                + "lemma statement did not parse (\(error)); "
                + "it is not assumed")
        }
        let obligation = dischargeGoal(
            statement, facts: [], context: ProofContext(),
            name: name, line: line, smt: smt)
        switch obligation.status {
        case .proved:
            dischargedLemmas[lemma.name] = statement
            return (statement, nil)
        case .unproven(let reason):
            return (nil, "\(keyword) \(citation): library "
                + "lemma was not discharged (\(reason)); "
                + "it is not assumed")
        case .refuted, .refutedState:
            return (nil, "\(keyword) \(citation): library "
                + "lemma was refuted; it is not assumed")
        }
    }

    /// Applies one USE or HIDE step to the context,
    /// atomically: if any named fact or definition
    /// cannot be brought in or taken out, the context is
    /// unchanged and the step obligation is unproven
    /// naming the item. USE expression facts are
    /// discharged from the context (and earlier facts in
    /// the same list, with the step's DEF part already
    /// unfolded) before they may be assumed, exactly as
    /// BY expression facts are; a named USE fact must
    /// already be proved. HIDE only narrows: it removes
    /// facts and folds definitions, and a later USE or
    /// explicit BY citation brings them back.
    mutating func applyContextStep(
        _ step: TLAProofStep,
        context: inout ProofContext,
        name: String
    ) -> TheoremObligation {
        let isUse: Bool
        let facts: [TLAProofFact]
        let defs: [String]
        var only = false
        switch step.statement.form {
        case .use(let useFacts, let useDefs, let useOnly):
            isUse = true
            facts = useFacts
            defs = useDefs
            only = useOnly
        case .hide(let hideFacts, let hideDefs):
            isUse = false
            facts = hideFacts
            defs = hideDefs
        default:
            return TheoremObligation(
                name: name, line: step.line,
                status: .unproven(
                    reason: "not a USE/HIDE step"))
        }
        let keyword = isUse ? "USE" : "HIDE"
        func unproven(_ reason: String) -> TheoremObligation {
            TheoremObligation(
                name: name, line: step.line,
                status: .unproven(reason: reason))
        }
        for definition in defs {
            guard isDefinition(definition, context: context)
            else {
                return unproven(
                    "\(keyword) DEF \(definition): "
                        + "unknown definition")
            }
        }
        var tentative = context
        if isUse {
            // The DEF part unfolds before the step's own
            // expression facts are discharged.
            tentative.hiddenDefinitions.subtract(defs)
            var additions: [Expr] = []
            for fact in facts {
                switch fact {
                case .step(let reference):
                    guard context.stepStatements[reference]
                        != nil
                    else {
                        return unproven(
                            "USE \(reference): unknown step")
                    }
                    guard context.provedSteps
                        .contains(reference)
                    else {
                        return unproven(
                            "USE \(reference): that step was "
                                + "not discharged")
                    }
                    guard let established = establishedFact(
                        for: reference, context: context)
                    else {
                        return unproven(
                            "USE \(reference): that step "
                                + "established no fact "
                                + "(TAKE/WITNESS/DEFINE/USE/"
                                + "HIDE steps transform the "
                                + "goal or context)")
                    }
                    additions.append(established)
                case .name(let factName):
                    if let statement =
                        provedTheorems[factName]
                        ?? namedAssumptions[factName] {
                        additions.append(statement)
                    } else if isDefinition(
                        factName, context: context) {
                        // A bare definition name unfolds the
                        // definition, as `USE DEF` does; it
                        // asserts nothing. A definition used
                        // as a fact is written parenthesised.
                        tentative.hiddenDefinitions
                            .remove(factName)
                    } else if let lemma = libraryLemmaFact(
                        factName, keyword: "USE", name: name,
                        line: step.line) {
                        if let failure = lemma.failure {
                            return unproven(failure)
                        }
                        if let fact = lemma.fact {
                            additions.append(fact)
                        }
                    } else if TLAParser.proofBackendNames
                        .contains(
                            String(
                                factName.prefix(
                                    while: { $0 != "(" }))) {
                        return unproven(
                            "USE \(factName): USE does not "
                                + "invoke a proof backend "
                                + "(BY SMTT does)")
                    } else {
                        return unproven(
                            "USE \(factName): unknown fact "
                                + "(not a proved step, "
                                + "theorem, definition, or "
                                + "library lemma)")
                    }
                case .expression(let expression, let text):
                    let definitions =
                        effectiveDefinitions(tentative)
                    let factObligation = dischargeGoal(
                        substitutingDefinitions(
                            expression,
                            definitions: definitions),
                        facts: (tentative.facts + additions)
                            .map {
                                substitutingDefinitions(
                                    $0,
                                    definitions: definitions)
                            },
                        context: tentative, name: name,
                        line: expression.line, smt: smt)
                    switch factObligation.status {
                    case .proved:
                        additions.append(expression)
                    case .unproven(let reason):
                        return unproven(
                            "USE \(text): fact was not "
                                + "discharged (\(reason)); "
                                + "it is not assumed")
                    case .refuted, .refutedState:
                        return unproven(
                            "USE \(text): fact was refuted; "
                                + "it is not assumed")
                    }
                }
            }
            if only {
                // USE ONLY replaces the context: the
                // cited facts are all of it, uncited
                // definitions stay folded, and CASE
                // implications do not carry over unless
                // cited as steps above.
                tentative.facts = []
                tentative.caseImplications = []
                tentative.hiddenFacts = []
                tentative.hiddenDefinitions =
                    allDefinitionNames(context)
                    .subtracting(defs)
                    .subtracting(citedDefinitionNames(
                        facts, context: context))
                tentative.onlyRestricted = true
            }
            context = tentative
            for addition in additions {
                addFact(addition, to: &context)
            }
        } else {
            var removals: [Expr] = []
            for fact in facts {
                switch fact {
                case .step(let reference):
                    guard context.stepStatements[reference]
                        != nil
                    else {
                        return unproven(
                            "HIDE \(reference): unknown step")
                    }
                    guard let established = establishedFact(
                        for: reference, context: context)
                    else {
                        return unproven(
                            "HIDE \(reference): that step "
                                + "established no fact to "
                                + "hide (TAKE/WITNESS/DEFINE/"
                                + "USE/HIDE steps transform "
                                + "the goal or context)")
                    }
                    removals.append(established)
                case .name(let factName):
                    if let statement =
                        provedTheorems[factName] {
                        removals.append(statement)
                    } else if isDefinition(
                        factName, context: context) {
                        tentative.hiddenDefinitions
                            .insert(factName)
                    } else if let lemma = libraryLemmaFact(
                        factName, keyword: "HIDE", name: name,
                        line: step.line) {
                        if let failure = lemma.failure {
                            return unproven(failure)
                        }
                        guard let fact = lemma.fact,
                              context.facts.contains(where: {
                                  factsMatch(
                                      $0, fact, context: context)
                              }) || context.hiddenFacts
                                .contains(where: {
                                    factsMatch(
                                        $0, fact,
                                        context: context)
                                })
                        else {
                            return unproven(
                                "HIDE \(factName): no such "
                                    + "fact in context (the "
                                    + "library lemma was not "
                                    + "USEd)")
                        }
                        removals.append(fact)
                    } else if TLAParser.proofBackendNames
                        .contains(
                            String(
                                factName.prefix(
                                    while: { $0 != "(" }))) {
                        return unproven(
                            "HIDE \(factName): a proof "
                                + "backend is not a fact "
                                + "in context")
                    } else {
                        return unproven(
                            "HIDE \(factName): unknown fact "
                                + "(not a step, theorem, "
                                + "definition, or library "
                                + "lemma)")
                    }
                case .expression(let expression, let text):
                    let known = context.facts.contains {
                        factsMatch(
                            $0, expression, context: context)
                    } || context.hiddenFacts.contains {
                        factsMatch(
                            $0, expression, context: context)
                    }
                    guard known else {
                        return unproven(
                            "HIDE \(text): no such fact "
                                + "in context")
                    }
                    removals.append(expression)
                }
            }
            context = tentative
            context.hiddenDefinitions.formUnion(defs)
            for removal in removals {
                removeFact(removal, from: &context)
                // A hidden CASE step's implication must
                // not keep closing the goal; a BY citation
                // brings it back for that leaf.
                let snapshot = context
                let beforeCount =
                    context.caseImplications.count
                context.caseImplications.removeAll {
                    factsMatch(
                        $0, removal, context: snapshot)
                }
                if context.caseImplications.count
                    != beforeCount,
                   !context.hiddenFacts.contains(where: {
                       factsMatch(
                           $0, removal, context: context)
                   }) {
                    context.hiddenFacts.append(removal)
                }
            }
        }
        return TheoremObligation(
            name: name, line: step.line, status: .proved)
    }

    /// One leaf obligation: a goal under a context, with
    /// optional BY facts/defs restricting or extending what
    /// may be used. An expression fact is discharged from
    /// the context and the BY facts before it, and only
    /// then assumed for the goal; a fact that is refuted
    /// or undecided keeps the obligation unproven.
    mutating func obligation(
        goal: Expr?,
        context: ProofContext,
        name: String,
        line: Int,
        byFacts: (
            facts: [TLAProofFact], defs: [String],
            only: Bool
        )?
    ) -> TheoremObligation {
        func unproven(_ reason: String) -> TheoremObligation {
            TheoremObligation(
                name: name, line: line,
                status: .unproven(reason: reason))
        }
        guard let goal else {
            return unproven("no goal to discharge")
        }
        // A BY DEF citation unfolds a hidden definition
        // for this leaf alone, and a BY step/theorem
        // citation brings a hidden fact back for this
        // leaf alone; the enclosing context is unchanged.
        // BY ONLY restricts the leaf to the cited facts
        // and definitions, as in TLAPM: context facts do
        // not carry in, CASE implications do not close
        // the goal unless cited, and uncited definitions
        // stay folded even though definitions otherwise
        // start usable here. An expression fact is still
        // discharged from the full context -- it is a
        // claim to establish before it may be cited --
        // but the goal itself sees only what was cited.
        let only = byFacts?.only ?? false
        var effectiveContext = context
        if let byFacts {
            if only {
                effectiveContext.hiddenDefinitions =
                    allDefinitionNames(context)
                    .subtracting(byFacts.defs)
                    .subtracting(citedDefinitionNames(
                        byFacts.facts, context: context))
                effectiveContext.caseImplications = []
                effectiveContext.onlyRestricted = true
            } else {
                effectiveContext.hiddenDefinitions
                    .subtract(byFacts.defs)
            }
        }
        var facts = only ? [] : context.facts
        var backendSMT: SMTBackendOptions?
        var requestedBackends: [RequestedProofBackend] = []
        var unavailableBackend: String?
        if let byFacts {
            // A SMTT fact anywhere in the list requests the
            // backend for the expression facts too, wherever
            // in the list it stands. Isabelle/Zenon facts
            // request their backends the same way.
            for fact in byFacts.facts {
                if case .name(let factName) = fact {
                    if factName == "SMTT"
                        || factName.hasPrefix("SMTT(")
                        || factName == "SMT"
                        || factName.hasPrefix("SMT(")
                    {
                        backendSMT = smt ?? SMTBackendOptions()
                    }
                    if let backend = RequestedProofBackend
                        .parse(factName),
                       !requestedBackends.contains(backend) {
                        requestedBackends.append(backend)
                    }
                }
            }
            for fact in byFacts.facts {
                switch fact {
                case .step(let reference):
                    guard context.provedSteps
                        .contains(reference)
                    else {
                        return unproven(
                            "BY \(reference): that step was "
                                + "not discharged")
                    }
                    guard let established = establishedFact(
                        for: reference, context: context)
                    else {
                        return unproven(
                            "BY \(reference): that step "
                                + "established no fact "
                                + "(TAKE/WITNESS/DEFINE/USE/"
                                + "HIDE steps transform the "
                                + "goal or context; cite the "
                                + "fact they leave, or DEF "
                                + "for a definition)")
                    }
                    if !facts.contains(where: {
                        factsMatch(
                            $0, established, context: context)
                    }) {
                        facts.append(established)
                        effectiveContext.hiddenFacts.removeAll {
                            factsMatch(
                                $0, established,
                                context: context)
                        }
                    }
                case .name(let factName):
                    if let statement = provedTheorems[factName]
                        ?? namedAssumptions[factName] {
                        facts.append(statement)
                        effectiveContext.hiddenFacts.removeAll {
                            factsMatch(
                                $0, statement, context: context)
                        }
                    } else if model.operatorsByName[factName]
                        != nil
                        || context.definitions[factName] != nil
                    {
                        // A definition name: unfolding is
                        // already how the prover reads
                        // operators. It asserts nothing; a
                        // definition used as a fact is
                        // written parenthesised.
                        continue
                    } else if let lemma = libraryLemmaFact(
                        factName, keyword: "BY", name: name,
                        line: line) {
                        if let failure = lemma.failure {
                            return unproven(failure)
                        }
                        if let fact = lemma.fact {
                            facts.append(fact)
                            effectiveContext.hiddenFacts
                                .removeAll {
                                    factsMatch(
                                        $0, fact,
                                        context: context)
                                }
                        }
                    } else if factName == "SMTT"
                        || factName.hasPrefix("SMTT(")
                        || factName == "SMT"
                        || factName.hasPrefix("SMT(")
                    {
                        // The SMT backend, requested
                        // explicitly: use the configured
                        // options, or discover a solver
                        // ($TLA_SMT_SOLVER, then PATH).
                        backendSMT = smt ?? SMTBackendOptions()
                    } else if RequestedProofBackend
                        .parse(factName) != nil
                    {
                        // The Isabelle/Zenon backend,
                        // requested explicitly: attempted
                        // below once every cited fact is
                        // collected (and for expression
                        // facts, wherever in the list the
                        // request stands). It asserts
                        // nothing by itself.
                        continue
                    } else if TLAParser.proofBackendNames
                        .contains(
                            String(
                                factName.prefix(
                                    while: { $0 != "(" })))
                    {
                        // No LS4 backend: when
                        // other facts are cited beside it, they
                        // are still collected and the built-in
                        // prover attempts the obligation
                        // (LearnProofs' QED cites PTL beside
                        // its discharged steps, which close
                        // the goal by induction here). A bare
                        // `BY LS4` asks that backend alone
                        // and stays unproven, as does an
                        // obligation the built-in prover
                        // cannot discharge from the cited
                        // facts.
                        if byFacts.facts.count == 1,
                           byFacts.defs.isEmpty,
                           !isPTLInvocation(factName)
                            || !mentionsTemporal(goal) {
                            return unproven(
                                "BY \(factName): that proof "
                                    + "backend is not available "
                                    + "(SMTT, Isabelle, and Zenon "
                                    + "are); the obligation was "
                                    + "attempted with the built-in "
                                    + "prover only")
                        }
                        // A bare BY PTL on a temporal goal
                        // is attempted by the built-in
                        // temporal rules (WF1/SF1/variant
                        // obligations and leads-to chains
                        // through discharged steps in
                        // context): that is the part of
                        // PTL this prover implements. If
                        // they cannot discharge it, the
                        // obligation stays unproven naming
                        // PTL, never proved by fiat.
                        unavailableBackend = factName
                        continue
                    } else {
                        return unproven(
                            "BY \(factName): unknown fact "
                                + "(not a proved step, "
                                + "theorem, definition, or "
                                + "library lemma)")
                    }
                case .expression(let expression, let text):
                    let definitions =
                        effectiveDefinitions(effectiveContext)
                    let substituted = substitutingDefinitions(
                        expression, definitions: definitions)
                    let dischargeFacts = only
                        ? context.facts + facts : facts
                    let substitutedFacts = dischargeFacts.map {
                        substitutingDefinitions(
                            $0, definitions: definitions)
                    }
                    // A requested Isabelle/Zenon backend
                    // attempts the expression fact too,
                    // wherever in the list it stands; the
                    // built-in prover is the fallback.
                    var backendReasons: [String] = []
                    if !requestedBackends.isEmpty {
                        let attempt = attemptRequestedBackends(
                            requestedBackends,
                            goal: substituted,
                            facts: substitutedFacts,
                            context: effectiveContext)
                        if attempt.proved {
                            facts.append(expression)
                            continue
                        }
                        backendReasons = attempt.reasons
                    }
                    let factObligation = dischargeGoal(
                        substituted, facts: substitutedFacts,
                        context: effectiveContext, name: name,
                        line: expression.line,
                        smt: backendSMT ?? smt)
                    switch factObligation.status {
                    case .proved:
                        facts.append(expression)
                    case .unproven(let reason):
                        let backendNote = backendReasons.isEmpty
                            ? ""
                            : backendReasons.joined(
                                separator: "; ") + "; "
                        return unproven(
                            "BY \(text): fact was not "
                                + "discharged (\(backendNote)"
                                + "built-in prover: \(reason)); "
                                + "it is not assumed")
                    case .refuted, .refutedState:
                        return unproven(
                            "BY \(text): fact was refuted; "
                                + "it is not assumed")
                    }
                }
            }
            for definition in byFacts.defs {
                guard model.operatorsByName[definition] != nil
                    || context.definitions[definition] != nil
                else {
                    return unproven(
                        "BY DEF \(definition): unknown definition")
                }
            }
        }
        let definitions = effectiveDefinitions(effectiveContext)
        let substitutedGoal = substitutingDefinitions(
            goal, definitions: definitions)
        let substitutedFacts = facts.map {
            substitutingDefinitions($0, definitions: definitions)
        }
        // A requested Isabelle/Zenon backend attempts the
        // goal from the collected facts. A bare backend
        // request asks that backend alone (a trivial goal
        // is not silently substituted); beside cited
        // facts the built-in prover remains the fallback,
        // as with PTL.
        var backendReasons: [String] = []
        if !requestedBackends.isEmpty {
            let attempt = attemptRequestedBackends(
                requestedBackends, goal: substitutedGoal,
                facts: substitutedFacts,
                context: effectiveContext)
            if attempt.proved {
                return TheoremObligation(
                    name: name, line: line, status: .proved)
            }
            backendReasons = attempt.reasons
            let bareBackend = byFacts.map { byFacts in
                byFacts.defs.isEmpty && byFacts.facts.allSatisfy {
                    if case .name(let factName) = $0 {
                        return RequestedProofBackend
                            .parse(factName) != nil
                    }
                    return false
                }
            } ?? false
            if bareBackend {
                return unproven(
                    backendReasons.joined(separator: "; ")
                        + "; the obligation was attempted "
                        + "with that backend only")
            }
        }
        // Exhaustive CASE steps close the goal: their
        // `assumption => goal` implications plus a
        // discharged disjunction of the assumptions.
        if caseSplitCloses(
            goal: substitutedGoal, facts: substitutedFacts,
            context: effectiveContext) {
            return TheoremObligation(
                name: name, line: line, status: .proved)
        }
        let result = dischargeGoal(
            substitutedGoal, facts: substitutedFacts,
            context: effectiveContext, name: name, line: line,
            smt: backendSMT ?? smt)
        // HIDE only narrows the search: an obligation
        // discharged against a narrowed context that is
        // not proved is unproven, never refuted -- the
        // counterexample may rest on exactly what was
        // hidden. When the goal itself mentions a hidden
        // definition, that is the reason named, whatever
        // the fragment said about the folded form.
        let goalMentions = hiddenMentions(
            in: substitutedGoal, context: effectiveContext)
        let restricted = only
            || effectiveContext.onlyRestricted
        switch result.status {
        case .unproven where !goalMentions.isEmpty:
            return unproven(
                hiddenDefinitionReason(
                    goalMentions, only: restricted))
        case .refuted where !goalMentions.isEmpty,
             .refutedState where !goalMentions.isEmpty:
            return unproven(
                hiddenDefinitionReason(
                    goalMentions, only: restricted))
        case .refuted, .refutedState:
            if restricted {
                return unproven(
                    "not discharged from the BY ONLY / "
                        + "USE ONLY cited facts and "
                        + "definitions alone -- the "
                        + "narrowed obligation is "
                        + "unproven, not refuted")
            }
            var hidden: [String] = []
            if !effectiveContext.hiddenDefinitions.isEmpty {
                hidden.append(
                    "hidden definition(s) "
                        + effectiveContext.hiddenDefinitions
                        .sorted().joined(separator: ", ")
                        + " excluded (HIDE DEF); USE DEF "
                        + "or BY DEF unfolds them")
            }
            if !effectiveContext.hiddenFacts.isEmpty {
                hidden.append(
                    "hidden fact(s) excluded (HIDE); "
                        + "USE or a BY citation brings "
                        + "them back")
            }
            guard !hidden.isEmpty else { return result }
            return unproven(
                "not discharged with "
                    + hidden.joined(separator: "; ")
                    + " -- the narrowed obligation is "
                    + "unproven, not refuted")
        case .proved:
            return result
        case .unproven(let reason):
            if !backendReasons.isEmpty {
                return unproven(
                    backendReasons.joined(separator: "; ")
                        + "; the obligation was attempted "
                        + "with the built-in prover only "
                        + "(\(reason))")
            }
            if let unavailableBackend {
                if isPTLInvocation(unavailableBackend) {
                    return unproven(
                        "BY \(unavailableBackend): no "
                            + "PTL backend; the built-in "
                            + "temporal rules attempted "
                            + "the obligation and could "
                            + "not discharge it (\(reason))")
                }
                return unproven(
                    "BY \(unavailableBackend): that proof "
                        + "backend is not available "
                        + "(SMTT, Isabelle, and Zenon are); "
                        + "the obligation was attempted with "
                        + "the built-in prover only "
                        + "(\(reason))")
            }
            if restricted {
                return unproven(
                    "not discharged from the BY ONLY / "
                        + "USE ONLY cited facts and "
                        + "definitions alone (\(reason))")
            }
            return result
        }
    }

    /// Attempts the requested Isabelle/Zenon backends on
    /// one obligation, in citation order. Definitions
    /// the context leaves usable are expanded first, so
    /// the backend sees state variables directly; hidden
    /// definitions stay folded and reach the backend as
    /// opaque atoms, which is sound (a proof for every
    /// value of the atom is a proof for the definition).
    func attemptRequestedBackends(
        _ backends: [RequestedProofBackend],
        goal: Expr,
        facts: [Expr],
        context: ProofContext
    ) -> (proved: Bool, reasons: [String]) {
        let operators = usableOperators(context)
        let expandedGoal = expandOperators(
            goal, operators: operators)
        let expandedFacts = facts.map {
            expandOperators($0, operators: operators)
        }
        var reasons: [String] = []
        for backend in backends {
            switch proofBackendAttempt(
                backend, goal: expandedGoal,
                facts: expandedFacts, model: model,
                extraIntegerNames: context.extraNames,
                isabelle: isabelle, zenon: zenon)
            {
            case .proved:
                return (true, reasons)
            case .unproven(let reason):
                reasons.append(reason)
            }
        }
        return (false, reasons)
    }

    /// Substitutes parameterless local DEFINEs into an
    /// expression (one pass; definitions may use earlier
    /// ones because they were recorded in order).
    func substitutingDefinitions(
        _ expression: Expr, definitions: [String: Expr]
    ) -> Expr {
        guard !definitions.isEmpty else { return expression }
        return substituting(
            expression,
            replacementFreeNames: Set(
                definitions.values.flatMap {
                    freeIdentifiers($0)
                }),
            replace: { definitions[$0] }) ?? expression
    }

    /// Alpha-renames plain binders that collide with a
    /// taken name (or repeat an earlier binder) to fresh
    /// names, substituting through later binder domains
    /// and the body. Nil for tuple binders, which keep
    /// the caller's no-introduction path when they
    /// shadow. Renaming is what lets a universal goal
    /// introduce its binders without the outer name's
    /// facts leaking in.
    func alphaRenamingBinders(
        _ binders: [TLABinder], body: Expr,
        taken: Set<String>
    ) -> ([TLABinder], Expr)? {
        guard binders.allSatisfy({ $0.tupleNames == nil })
        else { return nil }
        var used = taken
            .union(freeIdentifiers(body))
            .union(binders.flatMap {
                freeIdentifiers($0.domain)
            })
        var mapping: [String: Expr] = [:]
        var renamed: [TLABinder] = []
        for binder in binders {
            guard let domain = substituting(
                binder.domain,
                replacementFreeNames: Set(
                    mapping.values.flatMap {
                        freeIdentifiers($0)
                    }),
                replace: { mapping[$0] })
            else { return nil }
            if taken.contains(binder.name)
                || renamed.contains(where: {
                    $0.name == binder.name
                }) {
                var fresh = binder.name + "__bound"
                while used.contains(fresh) {
                    fresh += "_"
                }
                used.insert(fresh)
                mapping[binder.name] = Expr(
                    .identifier(fresh), line: binder.domain.line)
                renamed.append(TLABinder(
                    name: fresh, domain: domain))
            } else {
                used.insert(binder.name)
                renamed.append(TLABinder(
                    name: binder.name, domain: domain))
            }
        }
        guard let renamedBody = substituting(
            body,
            replacementFreeNames: Set(
                mapping.values.flatMap {
                    freeIdentifiers($0)
                }),
            replace: { mapping[$0] })
        else { return nil }
        return (renamed, renamedBody)
    }

    /// Instances of the universal facts in context, for
    /// one goal. A bounded binder instantiates only at a
    /// term the facts give a membership in the binder's
    /// domain for (`s \in Seq(Int)` for
    /// `\A s \in Seq(Int) : ...`), so the instance body
    /// follows from the fact and that membership alone.
    /// An unbounded binder (`\A S : ...`) instantiates at
    /// every name the goal and facts read, definitions
    /// and operators excluded: any value may stand for
    /// the binder. Nested universals peel one layer per
    /// pass (`UnionFinite`'s `\A S : \A T : ...` reaches
    /// a pair), to a bounded total. Tuple binders do not
    /// instantiate here. Instances already in context are
    /// not repeated, so the recursive discharge calls
    /// (a conjunction goal's halves) do not grow the
    /// fact list.
    ///
    /// Not every generated instance is kept. Each kept
    /// implication instance splits the assumption DNF
    /// product, so instantiating a nested index binder
    /// at every name in scope drowned the one instance
    /// at the goal's index in branches (the indexed
    /// decomposition lemmas were unusable in a concrete
    /// context for exactly this reason). An instance is
    /// kept only when it can reach the goal: an
    /// antecedent of its body that mentions every
    /// binder already follows from the facts, so its
    /// consequent is a fact the proof may chain
    /// through whether or not the goal reads it yet,
    /// or a compound subterm of a consequent -- under
    /// any quantifiers still standing, whose binders
    /// match as wildcards -- mentioning every binder
    /// matches a subterm the goal or the facts
    /// already read, with each binder standing for
    /// the term it instantiated at (definitions
    /// unfolded on both sides). A dropped instance is
    /// reconsidered on the next pass, when a kept
    /// instance may have made its antecedent follow or
    /// its consequent read.
    func universalInstances(
        facts: [Expr], goal: Expr, context: ProofContext
    ) -> [Expr] {
        func isUniversalFact(_ fact: Expr) -> Bool {
            guard case .quantified(
                let isUniversal, let binders, _) = fact.kind
            else { return false }
            return isUniversal
                && binders.allSatisfy { $0.tupleNames == nil }
        }
        guard facts.contains(where: isUniversalFact)
        else { return [] }
        let instanceCap = 128
        var instances: [Expr] = []
        var known = facts
        // Subterms the goal and the non-universal facts
        // read, by head shape, for the relevance check.
        // The universal facts themselves are excluded:
        // their bodies would make every instance of
        // themselves look read.
        var readIndex: [String: [Expr]] = [:]
        func indexReadTerms(of expression: Expr) {
            for term in readSubterms(
                expression, context: context) {
                let key = expressionHeadKey(term)
                if !(readIndex[key]?.contains(where: {
                    exprsEqual($0, term)
                }) ?? false) {
                    readIndex[key, default: []].append(term)
                }
            }
        }
        indexReadTerms(of: goal)
        for fact in facts where !isUniversalFact(fact) {
            indexReadTerms(of: fact)
        }
        var grew = true
        while grew, instances.count < instanceCap {
            grew = false
            // Memberships the context states, by domain.
            var memberships: [(term: Expr, domain: Expr)] = []
            for fact in known {
                for part in conjunctionParts(fact) {
                    if case .binary(
                        .membership, let term, let domain)
                        = part.kind {
                        memberships.append((term, domain))
                    }
                }
            }
            var candidateNames = Set(
                freeIdentifiers(goal))
            for fact in known {
                candidateNames.formUnion(
                    freeIdentifiers(fact))
            }
            candidateNames.subtract(
                model.operatorsByName.keys)
            candidateNames.subtract(context.definitions.keys)
            for fact in known {
                guard case .quantified(
                    let isUniversal, let binders, let body)
                    = fact.kind, isUniversal,
                    binders.allSatisfy({ $0.tupleNames == nil }),
                    Set(binders.map(\.name)).count
                        == binders.count
                else { continue }
                var perBinder: [[Expr]] = []
                for binder in binders {
                    if case .identifier("Any")
                        = binder.domain.kind {
                        // The binder's own name is a
                        // candidate too: a context index
                        // named `i` is exactly where an
                        // index binder `i` must
                        // instantiate, and the instance
                        // at that name is a consequence
                        // of the universal fact like any
                        // other.
                        perBinder.append(
                            candidateNames
                                .sorted()
                                .map {
                                    Expr(
                                        .identifier($0),
                                        line: goal.line)
                                })
                    } else {
                        var terms: [Expr] = []
                        for membership in memberships
                        where exprsEqual(
                            normalized(
                                membership.domain,
                                context: context),
                            normalized(
                                binder.domain,
                                context: context))
                            && !terms.contains(where: {
                                exprsEqual($0, membership.term)
                            }) {
                            terms.append(membership.term)
                        }
                        perBinder.append(terms)
                    }
                }
                guard perBinder.allSatisfy({ !$0.isEmpty })
                else { continue }
                // Combinations are enumerated in the
                // order the per-binder terms were offered
                // (the last binder varying fastest), up
                // to a generated bound; relevance, not
                // enumeration order, decides which of
                // them are kept, so the bound can sit
                // past the kept cap without the kept
                // instances crowding the branch product.
                func combination(at index: Int) -> [Expr]? {
                    var remainder = index
                    var result: [Expr] = []
                    for terms in perBinder.reversed() {
                        result.append(
                            terms[remainder % terms.count])
                        remainder /= terms.count
                    }
                    guard remainder == 0 else { return nil }
                    return result.reversed()
                }
                var generated = 0
                var keptForFact = 0
                while generated < 512, keptForFact < 64,
                      instances.count < instanceCap,
                      let combination = combination(
                        at: generated) {
                    generated += 1
                    var mapping: [String: Expr] = [:]
                    for (binder, term) in zip(
                        binders, combination) {
                        mapping[binder.name] = term
                    }
                    guard let instance = substituting(
                        body,
                        replacementFreeNames: Set(
                            combination.flatMap {
                                freeIdentifiers($0)
                            }),
                        replace: { mapping[$0] }),
                        !known.contains(where: {
                            exprsEqual($0, instance)
                        }),
                        instanceIsRelevant(
                            body: body, binders: binders,
                            combination: combination,
                            known: known, readIndex: readIndex,
                            context: context)
                    else { continue }
                    instances.append(instance)
                    known.append(instance)
                    indexReadTerms(of: instance)
                    keptForFact += 1
                    grew = true
                }
            }
        }
        return instances
    }

    /// Every subterm of an expression, itself first.
    func subterms(of expression: Expr) -> [Expr] {
        [expression] + expressionChildren(of: expression)
            .flatMap { subterms(of: $0) }
    }

    /// The subterms an expression reads, raw and with
    /// definitions unfolded, so a goal stated through a
    /// definition still reads the terms an instance
    /// consequent mentions in unfolded form.
    func readSubterms(
        _ expression: Expr, context: ProofContext
    ) -> [Expr] {
        var result = subterms(of: expression)
        let expanded = normalized(
            expression, context: context)
        if !exprsEqual(expanded, expression) {
            result += subterms(of: expanded)
        }
        return result
    }

    /// A coarse shape key for indexing read subterms:
    /// two expressions that could match share it. It
    /// carries the operator and payload names but no
    /// child structure, so it only ever narrows the
    /// candidates `patternMatches` then checks.
    func expressionHeadKey(_ expression: Expr) -> String {
        switch expression.kind {
        case .literal:
            return "literal"
        case .identifier(let name):
            return "identifier:\(name)"
        case .memberAccess(let typeName, let caseName):
            return "memberAccess:\(typeName ?? ""):\(caseName)"
        case .enumCase(let typeName, let caseName, let arguments):
            return "enumCase:\(typeName ?? ""):\(caseName)"
                + ":\(arguments.count)"
        case .enumPayload(_, let caseName, let index):
            return "enumPayload:\(caseName):\(index)"
        case .enumCaseMatch(_, let typeName, let caseName):
            return "enumCaseMatch:\(typeName):\(caseName)"
        case .unary(let op, _):
            return "unary:\(op)"
        case .binary(let op, _, _):
            return "binary:\(op)"
        case .dictionaryLiteral(let entries):
            return "dictionaryLiteral:\(entries.count)"
        case .index:
            return "index"
        case .tlaIndex:
            return "tlaIndex"
        case .dictionaryUpdate:
            return "dictionaryUpdate"
        case .nilLiteral:
            return "nilLiteral"
        case .coalesce:
            return "coalesce"
        case .unwrap:
            return "unwrap"
        case .arrayLiteral(let elements):
            return "arrayLiteral:\(elements.count)"
        case .setLiteral(let elements):
            return "setLiteral:\(elements.count)"
        case .tupleLiteral(let elements):
            return "tupleLiteral:\(elements.count)"
        case .member(_, let name):
            return "member:\(name)"
        case .call(_, let method, let arguments):
            return "call:\(method):\(arguments.count)"
        case .allSatisfy:
            return "allSatisfy"
        case .append:
            return "append"
        case .tail:
            return "tail"
        case .arrayUpdate:
            return "arrayUpdate"
        case .setInsert:
            return "setInsert"
        case .setRemove:
            return "setRemove"
        case .conditional:
            return "conditional"
        case .functionCall(let name, let arguments):
            return "functionCall:\(name):\(arguments.count)"
        case .quantified(let isUniversal, let binders, _):
            return "quantified:\(isUniversal):\(binders.count)"
        case .setBuilder(_, let binders, let predicate):
            return "setBuilder:\(binders.count)"
                + ":\(predicate != nil)"
        case .functionConstructor(let binders, _):
            return "functionConstructor:\(binders.count)"
        case .functionSet:
            return "functionSet"
        case .recordSet(let fields):
            return "recordSet:"
                + fields.map(\.name).joined(separator: ",")
        case .except(_, let updates):
            return "except:\(updates.count)"
        case .choose:
            return "choose"
        case .letIn(let bindings, _):
            return "letIn:\(bindings.count)"
        case .prime:
            return "prime"
        case .unchanged:
            return "unchanged"
        case .always:
            return "always"
        case .eventually:
            return "eventually"
        case .leadsTo:
            return "leadsTo"
        case .actionBox(_, _, let isAlways):
            return "actionBox:\(isAlways)"
        case .actionDiamond:
            return "actionDiamond"
        case .fairness(let isStrong, _, _):
            return "fairness:\(isStrong)"
        case .enabled:
            return "enabled"
        case .trap(let message):
            return "trap:\(message)"
        case .lambda(let parameters, _):
            return "lambda:\(parameters.count)"
        case .label(_, let body):
            return expressionHeadKey(body)
        case .subexpression(_, let selector):
            return "subexpression:\(selector)"
        case .subexpressionApply:
            return "subexpressionApply"
        case .actionCompose:
            return "actionCompose"
        }
    }

    /// Whether a pattern subterm matches a read term,
    /// with the still-bound names as wildcards bound
    /// consistently across the match. A wildcard from
    /// an unbounded binder binds only a name, since
    /// that is all the binder will instantiate at; a
    /// bounded binder's wildcard may bind a compound
    /// membership term. The match is deliberately
    /// coarse below the head shape -- binder domains,
    /// except paths, and the like are compared as
    /// children without alpha-renaming -- because a
    /// false match only keeps an instance that could
    /// have been dropped, while a missed match drops
    /// one the proof may need.
    func patternMatches(
        _ pattern: Expr, _ term: Expr,
        wildcards: [String: Bool],
        bindings: inout [String: Expr]
    ) -> Bool {
        if case .label(_, let body) = pattern.kind {
            return patternMatches(
                body, term, wildcards: wildcards,
                bindings: &bindings)
        }
        if case .label(_, let body) = term.kind {
            return patternMatches(
                pattern, body, wildcards: wildcards,
                bindings: &bindings)
        }
        if case .identifier(let name) = pattern.kind,
           let identifierOnly = wildcards[name] {
            if identifierOnly {
                guard case .identifier = term.kind
                else { return false }
            }
            if let bound = bindings[name] {
                return exprsEqual(bound, term)
            }
            bindings[name] = term
            return true
        }
        guard expressionHeadKey(pattern)
                == expressionHeadKey(term)
        else { return false }
        if case .literal(let left) = pattern.kind,
           case .literal(let right) = term.kind {
            return left == right
        }
        let patternChildren = expressionChildren(of: pattern)
        let termChildren = expressionChildren(of: term)
        guard patternChildren.count == termChildren.count
        else { return false }
        var childWildcards = wildcards
        switch pattern.kind {
        case .quantified(_, let binders, _),
             .functionConstructor(let binders, _),
             .setBuilder(_, let binders, _):
            for binder in binders {
                for name in binder.boundNames {
                    childWildcards[name] = false
                }
            }
        case .choose(let binder, _):
            for name in binder.boundNames {
                childWildcards[name] = false
            }
        case .lambda(let parameters, _):
            for name in parameters {
                childWildcards[name] = false
            }
        case .allSatisfy:
            childWildcards["$0"] = false
        case .letIn(let bindings, _):
            for binding in bindings {
                childWildcards[binding.name] = false
            }
        default:
            break
        }
        return zip(patternChildren, termChildren)
            .allSatisfy { patternChild, termChild in
                patternMatches(
                    patternChild, termChild,
                    wildcards: childWildcards,
                    bindings: &bindings)
            }
    }

    /// Whether a generated instance can reach the
    /// goal, by the criteria on `universalInstances`.
    /// The check runs on the universal body as a
    /// pattern, with the binders as placeholders for
    /// the terms they instantiated at: a consequent
    /// subterm counts only when it mentions every
    /// binder and matches a read subterm with each
    /// binder standing for its instantiated term, so
    /// a term the context reads in some other
    /// position (the `s` in `s \o t`, when `s` is
    /// also the index an instance chose) cannot make
    /// the instance look relevant. The folded form
    /// is tried first, then the unfolded form when
    /// the body mentions a definition, so an instance
    /// stated through a definition still reaches a
    /// goal stated unfolded.
    func instanceIsRelevant(
        body: Expr, binders: [TLABinder],
        combination: [Expr], known: [Expr],
        readIndex: [String: [Expr]],
        context: ProofContext
    ) -> Bool {
        if instanceFormIsRelevant(
            body, binders: binders,
            combination: combination, known: known,
            readIndex: readIndex, context: context) {
            return true
        }
        let names = freeIdentifiers(body)
        let mentionsDefinition = !names.intersection(
            usableOperators(context).keys).isEmpty
            || !names.intersection(
                context.definitions.keys).isEmpty
        guard mentionsDefinition else { return false }
        // Unfolding introduces subterms the folded
        // antecedent already read in folded form (a
        // `Len(t)` inside the unfolded concat, say);
        // those stay excluded as premise-side, or
        // every instance mentioning a read length
        // would look relevant in unfolded form.
        return instanceFormIsRelevant(
            normalized(body, context: context),
            binders: binders, combination: combination,
            known: known, readIndex: readIndex,
            context: context,
            extraExcludedSubterms: antecedentSubterms(
                of: body))
    }

    /// The subterms of every antecedent in a body,
    /// through quantifiers and conjunctions.
    func antecedentSubterms(of body: Expr) -> [Expr] {
        switch body.kind {
        case .quantified(_, _, let inner),
             .label(_, let inner):
            return antecedentSubterms(of: inner)
        case .binary(.and, let left, let right):
            return antecedentSubterms(of: left)
                + antecedentSubterms(of: right)
        case .binary(.implies, let antecedent, let consequent):
            return subterms(of: antecedent)
                + antecedentSubterms(of: consequent)
        default:
            return []
        }
    }

    func instanceFormIsRelevant(
        _ body: Expr, binders: [TLABinder],
        combination: [Expr], known: [Expr],
        readIndex: [String: [Expr]],
        context: ProofContext,
        extraExcludedSubterms: [Expr] = []
    ) -> Bool {
        var mapping: [String: Expr] = [:]
        for (binder, term) in zip(binders, combination) {
            mapping[binder.name] = term
        }
        // Antecedents and consequent targets in the
        // body, through quantifiers still standing
        // (their binders are wildcards, and one that
        // shadows an instantiated binder makes that
        // binder's occurrences in its scope the
        // nested binder's, not the instance's).
        struct Part {
            let expression: Expr
            let shadowed: Set<String>
            let nestedWildcards: [String: Bool]
        }
        var antecedents: [Part] = []
        var targets: [Part] = []
        func collect(
            _ expression: Expr, shadowed: Set<String>,
            nestedWildcards: [String: Bool]
        ) {
            switch expression.kind {
            case .quantified(_, let nested, let inner):
                var shadowed = shadowed
                var nestedWildcards = nestedWildcards
                for binder in nested {
                    let identifierOnly: Bool
                    if case .identifier("Any")
                        = binder.domain.kind {
                        identifierOnly = true
                    } else {
                        identifierOnly = false
                    }
                    for name in binder.boundNames {
                        shadowed.insert(name)
                        nestedWildcards[name] = identifierOnly
                            && (nestedWildcards[name] ?? true)
                    }
                }
                collect(
                    inner, shadowed: shadowed,
                    nestedWildcards: nestedWildcards)
            case .binary(.and, let left, let right):
                collect(
                    left, shadowed: shadowed,
                    nestedWildcards: nestedWildcards)
                collect(
                    right, shadowed: shadowed,
                    nestedWildcards: nestedWildcards)
            case .binary(.implies, let antecedent, let consequent):
                antecedents.append(Part(
                    expression: antecedent,
                    shadowed: shadowed,
                    nestedWildcards: nestedWildcards))
                collect(
                    consequent, shadowed: shadowed,
                    nestedWildcards: nestedWildcards)
            case .label(_, let inner):
                collect(
                    inner, shadowed: shadowed,
                    nestedWildcards: nestedWildcards)
            default:
                targets.append(Part(
                    expression: expression,
                    shadowed: shadowed,
                    nestedWildcards: nestedWildcards))
            }
        }
        collect(body, shadowed: [], nestedWildcards: [:])
        func mentions(
            _ expression: Expr, _ names: Set<String>
        ) -> Bool {
            subterms(of: expression).contains { part in
                if case .identifier(let name) = part.kind {
                    return names.contains(name)
                }
                return false
            }
        }
        // An antecedent the facts already establish
        // makes the consequent a chaining fact, read
        // or not -- provided the antecedent mentions
        // every binder. An antecedent that does not
        // mention a binder holds for that binder
        // arbitrarily (`i \in 1..Len(s)` for every
        // second sequence in `ConcatElement`), so the
        // instance is distinguished from its siblings
        // only by a consequent the goal reads, which
        // the check below decides.
        let assumptions = known.filter { fact in
            if case .quantified = fact.kind { return false }
            return true
        }
        for antecedent in antecedents {
            let activeBinders = Set(binders.map(\.name))
                .subtracting(antecedent.shadowed)
            guard activeBinders.allSatisfy({
                mentions(antecedent.expression, [$0])
            }), targets.contains(where: { target in
                mentions(
                    target.expression,
                    Set(binders.map(\.name))
                        .subtracting(target.shadowed))
            }) || binders.isEmpty
            else { continue }
            guard let instantiated = substituting(
                antecedent.expression,
                replacementFreeNames: Set(
                    combination.flatMap {
                        freeIdentifiers($0)
                    }),
                replace: { mapping[$0] })
            else { continue }
            if conjunctionParts(instantiated).allSatisfy({
                part in
                known.contains { exprsEqual($0, part) }
            }) || syntacticImplication(
                model: model, assumptions: assumptions,
                goal: instantiated,
                extraIntegerNames: context.extraNames) {
                return true
            }
        }
        // A consequent subterm the goal or the facts
        // read, mentioning every binder and matching
        // with each binder standing for its
        // instantiated term. Subterms of an antecedent
        // do not count: the premise side is read
        // through the premise facts already, and
        // counting it would keep every instance whose
        // premise mentions a read length.
        let excludedSubterms = antecedents
            .flatMap { subterms(of: $0.expression) }
            + extraExcludedSubterms
        func isCompound(_ expression: Expr) -> Bool {
            switch expression.kind {
            case .literal, .identifier, .memberAccess,
                 .nilLiteral, .trap:
                return false
            case .label(_, let inner):
                return isCompound(inner)
            default:
                return true
            }
        }
        for target in targets {
            let activeBinders = Set(binders.map(\.name))
                .subtracting(target.shadowed)
            for part in subterms(of: target.expression)
            where isCompound(part) {
                if excludedSubterms.contains(where: {
                    exprsEqual($0, part)
                }) {
                    continue
                }
                guard activeBinders.allSatisfy({
                    mentions(part, [$0])
                }) else { continue }
                guard let candidates = readIndex[
                    expressionHeadKey(part)]
                else { continue }
                var wildcards = target.nestedWildcards
                var expected: [String: Expr] = [:]
                for name in activeBinders {
                    wildcards[name] = false
                    expected[name] = mapping[name]
                }
                for read in candidates {
                    var bindings = expected
                    if patternMatches(
                        part, read, wildcards: wildcards,
                        bindings: &bindings) {
                        return true
                    }
                }
            }
        }
        return false
    }


    /// Classifies and discharges a leaf goal: invariant
    /// induction for `Spec => []Inv` and step-preservation
    /// shapes, linear implication otherwise.
    mutating func dischargeGoal(
        _ goal: Expr,
        facts: [Expr],
        context: ProofContext,
        name: String,
        line: Int,
        smt: SMTBackendOptions? = nil
    ) -> TheoremObligation {
        func obligation(_ status: TheoremObligation.Status)
            -> TheoremObligation {
            TheoremObligation(name: name, line: line, status: status)
        }
        // Definitions hidden by HIDE DEF stay folded in
        // every expansion below.
        let operators = usableOperators(context)
        // Universal facts in context -- a cited library
        // lemma, a proved universal theorem, a discharged
        // universal BY expression -- are instantiated at
        // the terms the context gives memberships for, so
        // they reach the concrete goal instead of sitting
        // outside the fragment as a quantified leaf.
        let facts = facts + universalInstances(
            facts: facts, goal: goal, context: context)
        if case .literal(.bool(true)) = goal.kind {
            return obligation(.proved)
        }
        // A goal already established by an earlier step.
        if facts.contains(where: { exprsEqual($0, goal) }) {
            return obligation(.proved)
        }
        // Modus ponens: an established implication whose
        // antecedent (or each of its conjuncts) is itself
        // an established fact. This is what lets a proved
        // BY expression fact `Spec => <>Q` close a goal
        // `<>Q` under `ASSUME Spec`. The antecedent must
        // match a fact exactly, never recursively, so no
        // circularity is possible. Two syntactic widenings
        // keep a cited lemma's instance from falling
        // through to the branch product below (eight
        // div/mod instances would split into 256 DNF
        // branches): the antecedent may follow from the
        // facts by interval monotonicity (`b > 0` for
        // `b # 0`), and the goal may follow from the
        // consequent the same way (one conjunct of a
        // bounds consequent). Both checks read only
        // comparison facts, so neither can borrow the
        // implication itself.
        for fact in facts {
            guard case .binary(
                .implies, let antecedent, let consequent)
                = fact.kind,
                exprsEqual(consequent, goal)
                    || conjunctionParts(consequent).contains(
                        where: { exprsEqual($0, goal) })
                    || syntacticImplication(
                        model: model,
                        assumptions: [consequent], goal: goal,
                        extraIntegerNames: context.extraNames)
            else { continue }
            if facts.contains(where: {
                exprsEqual($0, antecedent)
            }) || conjunctionParts(antecedent).allSatisfy({
                part in
                facts.contains { exprsEqual($0, part) }
            }) || syntacticImplication(
                model: model, assumptions: facts,
                goal: antecedent,
                extraIntegerNames: context.extraNames) {
                return obligation(.proved)
            }
        }
        // A conjunction goal splits into its conjuncts.
        if case .binary(.and, let left, let right) = goal.kind {
            let leftObligation = dischargeGoal(
                left, facts: facts, context: context,
                name: name, line: line, smt: smt)
            if !leftObligation.isProved {
                return leftObligation
            }
            return dischargeGoal(
                right, facts: facts, context: context,
                name: name, line: line, smt: smt)
        }
        // Nested implication `A => (Spec => []Inv)` (the
        // SUFFICES shape) flattens to `(A /\ Spec) => []Inv`.
        if case .binary(.implies, let outer, let inner) = goal.kind,
           case .binary(.implies, let antecedent, let consequent)
            = inner.kind,
           case .always = consequent.kind {
            let flattened = Expr(
                .binary(
                    .implies,
                    Expr(
                        .binary(.and, outer, antecedent),
                        line: goal.line),
                    consequent),
                line: goal.line)
            return dischargeGoal(
                flattened, facts: facts, context: context,
                name: name, line: line, smt: smt)
        }
        // `Spec => []Inv`: induction, when the antecedent
        // unfolds to Init /\ [][Next]_vars (fairness conjuncts
        // allowed; they only strengthen the antecedent). A
        // SUFFICES antecedent carrying discharged Init and
        // preservation facts closes it without induction.
        if case .binary(.implies, let antecedent, let consequent)
            = goal.kind,
           case .always(let invariant) = consequent.kind {
            let antecedentParts = conjunctionParts(antecedent)
            // Initial and preservation facts close the goal
            // only when the antecedent itself carries the
            // spec: without [][Next] assumed, they do not
            // imply []Inv, however they were supplied
            // (discharged steps, ASSUME items, BY facts).
            if antecedentCoversSpec(antecedent, context: context),
               (antecedentParts + facts).contains(where: {
                   isInitialStep($0, invariant: invariant)
               }), (antecedentParts + facts).contains(where: {
                   isPreservationStep($0, invariant: invariant, context: context)
               }) {
                return obligation(.proved)
            }
            guard antecedentCoversSpec(antecedent, context: context) else {
                return obligation(.unproven(
                    reason: "temporal invariant theorem whose "
                        + "antecedent does not unfold to "
                        + "Init /\\ [][Next]_vars; induction "
                        + "does not apply"))
            }
            // Induction unfolds the invariant through the
            // model; a hidden invariant definition stays
            // folded, so the obligation is unproven until
            // it is unfolded again. (Discharged initial
            // and preservation facts above still close it:
            // they mention the folded form themselves.)
            let hiddenInvariant = hiddenMentions(
                in: invariant, context: context)
            guard hiddenInvariant.isEmpty else {
                return obligation(.unproven(
                    reason: hiddenDefinitionReason(
                        hiddenInvariant)))
            }
            return inductionObligation(
                invariant: invariant, includeInitial: true,
                name: name, line: line, smt: smt)
        }
        // `Spec => P ~> Q`, `Spec => <>Q`, `Spec => []<>Q`,
        // `Spec => <>[]Q`: temporal proof obligations
        // (TemporalProver.swift). The fairness the proof
        // relies on must be assumed by the antecedent
        // itself; fairness from elsewhere in the module is
        // not borrowed.
        if case .binary(.implies, let antecedent, let consequent)
            = goal.kind,
           isTemporalGoal(consequent) {
            guard antecedentCoversSpec(antecedent, context: context) else {
                return obligation(.unproven(
                    reason: "temporal theorem whose antecedent "
                        + "does not unfold to "
                        + "Init /\\ [][Next]_vars; the temporal "
                        + "proof rules do not apply"))
            }
            // A structured proof may stage through
            // intermediate leads-to steps: discharged steps
            // `Spec => P ~> R`, `Spec => R ~> Q` in the
            // context close `Spec => P ~> Q` by transitivity
            // (and the eventually forms through a first
            // discharged `<>R` / `[]<>R` step). The legs
            // were discharged under this same antecedent, so
            // their fairness was already checked against it.
            if temporalChainCloses(
                antecedent: antecedent, consequent: consequent,
                facts: facts, context: context) {
                return obligation(.proved)
            }
            // The temporal engine reads the consequent
            // through the model; a hidden definition in
            // it stays folded and the obligation is
            // unproven until it is unfolded again.
            let hiddenConsequent = hiddenMentions(
                in: consequent, context: context)
            guard hiddenConsequent.isEmpty else {
                return obligation(.unproven(
                    reason: hiddenDefinitionReason(
                        hiddenConsequent)))
            }
            // The engine proves with the fairness the
            // antecedent assumes, not the module's: two
            // specs in one module may assume WF and SF on
            // the same action, and borrowing the stronger
            // one would prove the weaker theorem.
            let assumedFairness = fairnessNames(in: antecedent, context: context)
            let fairnessKey = assumedFairness.names.sorted()
                .map {
                    assumedFairness.strongNames.contains($0)
                        ? "SF \($0)" : "WF \($0)"
                }
                .joined(separator: ",")
            if temporalEngine == nil
                || temporalEngineFairness != fairnessKey {
                var theoremModel = model
                for index in theoremModel.actions.indices {
                    let actionName =
                        theoremModel.actions[index].name
                    theoremModel.actions[index].fairness =
                        assumedFairness.strongNames
                            .contains(actionName)
                        ? .strong
                        : assumedFairness.names.contains(actionName)
                            ? .weak : nil
                }
                temporalEngine = TemporalProver(
                    model: theoremModel, smt: smt)
                temporalEngineFairness = fairnessKey
            }
            guard var engine = temporalEngine else {
                return obligation(.unproven(
                    reason: "temporal engine unavailable"))
            }
            // The ranking and intermediates for this
            // obligation: the API/CLI override when given,
            // else the @variant/@via annotations in scope
            // (the theorem's, or the step's own). An
            // annotation may name a local DEFINE, substituted
            // here as it is into the goal. A malformed
            // annotation is this obligation unproven with
            // the reason, never silently dropped. The cached
            // engine is reset per obligation so one theorem's
            // hints cannot leak into another's.
            var annotationKind = "@variant"
            do {
                if let variantOverride {
                    engine.userVariant = variantOverride
                } else if let hint = context.variantHint {
                    let parsed = try parseHintExpression(
                        hint, tla: true, what: "variant")
                    engine.userVariant = try resolveVariantExpression(
                        substitutingDefinitions(
                            parsed,
                            definitions: effectiveDefinitions(
                                context)),
                        name: hint, model: model, tla: true)
                } else {
                    engine.userVariant = nil
                }
                annotationKind = "@via"
                if let viaOverride {
                    engine.userIntermediates = viaOverride
                } else {
                    engine.userIntermediates = try context.viaHints
                        .map { hint throws(TLAError) in
                            let parsed = try parseHintExpression(
                                hint, tla: true,
                                what: "intermediate predicate")
                            return try resolveViaExpression(
                                substitutingDefinitions(
                                    parsed,
                                    definitions: effectiveDefinitions(
                                        context)),
                                name: hint, model: model, tla: true)
                        }
                }
            } catch {
                temporalEngine = engine
                return obligation(.unproven(
                    reason: "\(annotationKind) annotation: "
                        + "\(error)"))
            }
            engine.edgeCache = [:]
            let outcome: LeadsToOutcome
            switch consequent.kind {
            case .eventually(let inner)
            where isAlways(inner):
                if case .always(let target) = inner.kind {
                    outcome = engine.proveEventuallyAlways(
                        target: expandOperators(
                            target,
                            operators: operators))
                } else {
                    outcome = .unproven(reason: "unreachable")
                }
            case .leadsTo(let source, let target):
                outcome = engine.proveLeadsTo(
                    from: expandOperators(
                        source, operators: operators),
                    to: expandOperators(
                        target, operators: operators))
            case .eventually(let target):
                if let initial = engine.initialPredicate() {
                    outcome = engine.proveLeadsTo(
                        from: initial,
                        to: expandOperators(
                            target,
                            operators: operators))
                } else {
                    outcome = .unproven(
                        reason: "the initial states cannot be "
                            + "written as one predicate")
                }
            case .always(let inner):
                if case .eventually(let target) = inner.kind {
                    outcome = engine.proveLeadsTo(
                        from: engine.invariantPredicate(),
                        to: expandOperators(
                            target,
                            operators: operators))
                } else {
                    outcome = .unproven(
                        reason: "only []<>Q is discharged, "
                            + "not this always form")
                }
            default:
                outcome = .unproven(
                    reason: "temporal goal outside the "
                        + "discharged forms")
            }
            temporalEngine = engine
            switch outcome {
            case .proved(let proof):
                let assumed = fairnessNames(in: antecedent, context: context)
                let missing = proof.fairActions
                    .subtracting(assumed.names)
                let missingStrong = proof.strongFairActions
                    .subtracting(assumed.strongNames)
                if missing.isEmpty && missingStrong.isEmpty {
                    return obligation(.proved)
                }
                if !missingStrong.isEmpty {
                    return obligation(.unproven(
                        reason: "the proof needs strong "
                            + "fairness on "
                            + missingStrong.sorted()
                                .joined(separator: ", ")
                            + " (SF1), which the antecedent "
                            + "does not assume"))
                }
                return obligation(.unproven(
                    reason: "the proof needs fairness on "
                        + missing.sorted().joined(separator: ", ")
                        + ", which the antecedent does not "
                        + "assume"))
            case .unproven(let reason):
                return obligation(.unproven(reason: reason))
            }
        }
        // The stuttering step: `Inv /\ UNCHANGED vars => Inv'`
        // (LearnProofs' <1>b). With every variable unchanged
        // the primed invariant is the invariant itself.
        if case .binary(.implies, let antecedent, let consequent)
            = goal.kind,
           case .prime(let invariant) = consequent.kind,
           conjunctionParts(antecedent).contains(where: {
               exprsEqual($0, invariant)
           }),
           conjunctionParts(antecedent).contains(where: { conjunct in
               guard case .unchanged(let operand) = conjunct.kind
               else { return false }
               let expanded = expandOperators(
                   operand, operators: usableOperators(context))
               let names: [String]
               switch expanded.kind {
               case .arrayLiteral(let elements):
                   names = elements.compactMap {
                       if case .identifier(let name) = $0.kind {
                           return name
                       }
                       return nil
                   }
                   guard names.count == elements.count else {
                       return false
                   }
               case .identifier(let name):
                   names = [name]
               default:
                   return false
               }
               return Set(model.variables.map(\.name))
                   .isSubset(of: Set(names))
           }) {
            return obligation(.proved)
        }
        // `Inv /\ [Next]_vars => Inv'` (or `Inv /\ Next`):
        // the step half of induction.
        if case .binary(.implies, let antecedent, let consequent)
            = goal.kind,
           case .prime(let invariant) = consequent.kind,
           antecedentIsStep(antecedent, invariant: invariant, context: context) {
            let hiddenInvariant = hiddenMentions(
                in: invariant, context: context)
            guard hiddenInvariant.isEmpty else {
                return obligation(.unproven(
                    reason: hiddenDefinitionReason(
                        hiddenInvariant)))
            }
            return inductionObligation(
                invariant: invariant, includeInitial: false,
                name: name, line: line, smt: smt)
        }
        // QED of an invariant proof: the goal follows from
        // discharged Init=>Inv and Inv/\Next=>Inv' steps,
        // which are among the context facts -- again only
        // when the goal's antecedent carries the spec.
        if case .binary(.implies, let antecedent, let consequent)
            = goal.kind,
           case .always(let invariant) = consequent.kind,
           antecedentCoversSpec(antecedent, context: context),
           facts.contains(where: {
               isInitialStep($0, invariant: invariant)
           }),
           facts.contains(where: {
               isPreservationStep($0, invariant: invariant, context: context)
           }) {
            return obligation(.proved)
        }
        // The ASSUME form of the preservation step:
        // `ASSUME Inv, [Next]_vars PROVE Inv'` puts Inv
        // and the boxed Next among the facts and leaves
        // Inv' as the goal.
        if case .prime(let invariant) = goal.kind,
           facts.contains(where: { exprsEqual($0, invariant) }),
           facts.contains(where: { fact in
               isModelNextBox(fact, always: false, context: context)
                   || fact.kind == .identifier("Next")
           }) {
            let hiddenInvariant = hiddenMentions(
                in: invariant, context: context)
            guard hiddenInvariant.isEmpty else {
                return obligation(.unproven(
                    reason: hiddenDefinitionReason(
                        hiddenInvariant)))
            }
            return inductionObligation(
                invariant: invariant, includeInitial: false,
                name: name, line: line, smt: smt)
        }
        // QED of a SUFFICES ASSUME proof: the goal is
        // `[]Inv` itself, with the assumed Init and
        // [][Next]_vars among the facts and discharged
        // initial and preservation steps beside them.
        // The initial step's antecedent must itself be
        // assumed, so the three facts really do chain:
        // Init, Init => Inv, Inv /\ [Next]_vars => Inv',
        // and [][Next]_vars give []Inv by induction.
        if case .always(let invariant) = goal.kind,
           facts.contains(where: {
               isModelNextBox($0, always: true, context: context)
           }),
           facts.contains(where: {
               isPreservationStep(
                   $0, invariant: invariant, context: context)
           }),
           facts.contains(where: { fact in
               guard isInitialStep(fact, invariant: invariant),
                     case .binary(
                        .implies, let antecedent, _) = fact.kind
               else { return false }
               return conjunctionParts(antecedent).allSatisfy {
                   part in
                   facts.contains { exprsEqual($0, part) }
               }
           }) {
            return obligation(.proved)
        }
        // A universal goal -- the form a nested
        // `NEW CONSTANT n \in S` desugars to -- is
        // discharged by introducing its binders: fresh
        // names with their domain memberships, scoped
        // to this obligation. A plain binder that
        // shadows a model name, an introduced name, or a
        // name the context facts read is alpha-renamed
        // first, so facts about the outer name cannot
        // leak into the universal (a library lemma over
        // `x \in Int` discharges in a module whose state
        // variable is also `x`). A tuple binder that
        // shadows is not introduced: that goal stays
        // with the linear fragment rather than proved
        // from a contradictory context.
        if case .quantified(
            let isUniversal, let binders, let body)
            = goal.kind, isUniversal {
            let binderNames = binders.flatMap(\.boundNames)
            let taken = Set(model.variables.map(\.name))
                .union(model.constants.map(\.name))
                .union(model.operatorsByName.keys)
                .union(context.extraNames)
                .union(context.definitions.keys)
                .union(facts.flatMap { freeIdentifiers($0) })
            let renamed = alphaRenamingBinders(
                binders, body: body, taken: taken)
            if let renamed {
                let (binders, body) = renamed
                var innerContext = context
                innerContext.extraNames.formUnion(
                    binders.flatMap(\.boundNames))
                let memberships = binders.map { binder in
                    binderMembershipFact(
                        binder, domain: binder.domain,
                        line: goal.line)
                }
                return dischargeGoal(
                    body, facts: facts + memberships,
                    context: innerContext, name: name,
                    line: line, smt: smt)
            }
            if Set(binderNames).count == binderNames.count,
               binderNames.allSatisfy({ !taken.contains($0) }) {
                var innerContext = context
                innerContext.extraNames.formUnion(binderNames)
                let memberships = binders.map { binder in
                    binderMembershipFact(
                        binder, domain: binder.domain,
                        line: goal.line)
                }
                return dischargeGoal(
                    body, facts: facts + memberships,
                    context: innerContext, name: name,
                    line: line, smt: smt)
            }
        }
        // An implication goal outside the shapes above
        // -- a nested ASSUME/PROVE desugared, a SUFFICES
        // statement implying the goal -- is discharged
        // by introducing its antecedent: the consequent
        // under the antecedent's conjuncts as facts,
        // scoped to this obligation. A refuted
        // consequent under those facts refutes the
        // implication with the same witness.
        if case .binary(.implies, let antecedent, let consequent)
            = goal.kind {
            return dischargeGoal(
                consequent,
                facts: facts + conjunctionParts(antecedent),
                context: context, name: name, line: line,
                smt: smt)
        }
        switch proveImplication(
            model, assumptions: facts, goal: goal,
            extraIntegerNames: context.extraNames, smt: smt,
            hiddenDefinitions: context.hiddenDefinitions)
        {
        case .proved:
            return obligation(.proved)
        case .refutedState(let state):
            return obligation(.refutedState(state))
        case .unproven(let reason):
            return obligation(.unproven(reason: reason))
        }
    }

    mutating func inductionObligation(
        invariant: Expr,
        includeInitial: Bool,
        name: String,
        line: Int,
        smt: SMTBackendOptions? = nil
    ) -> TheoremObligation {
        let invariantName: String
        if case .identifier(let identifier) = invariant.kind {
            invariantName = identifier
        } else {
            invariantName = "invariant"
        }
        switch provePredicateExprs(
            model,
            predicates: [(name: invariantName, expression: invariant)],
            includeInitial: includeInitial, smt: smt)
        {
        case .proved:
            return TheoremObligation(
                name: name, line: line, status: .proved)
        case .refuted(let counterexample):
            return TheoremObligation(
                name: name, line: line,
                status: .refuted(counterexample))
        case .undecided(let reason, _):
            return TheoremObligation(
                name: name, line: line,
                status: .unproven(reason: reason))
        }
    }

    /// Whether an antecedent unfolds (through definitions)
    /// to a conjunction containing `[][Next]_...` and a
    /// state-predicate conjunct (the Init part). Fairness
    /// and other temporal conjuncts only strengthen it.
    /// `P ~> Q`, `<>Q`, `[]<>Q`, or `<>[]Q`.
    func isTemporalGoal(_ expression: Expr) -> Bool {
        switch expression.kind {
        case .leadsTo, .eventually:
            return true
        case .always(let inner):
            if case .eventually = inner.kind { return true }
            return false
        default:
            return false
        }
    }

    func isAlways(_ expression: Expr) -> Bool {
        if case .always = expression.kind { return true }
        return false
    }

    /// The action names a fairness conjunct assumes, in the
    /// expanded antecedent: `WF_vars(Start)` and kin, with
    /// the strongly fair ones apart -- an SF1 proof is not
    /// covered by weak fairness on the same action.
    /// Fairness on `Next` as a whole names no single action
    /// and does not count: it does not guarantee any one
    /// action is ever taken.
    func fairnessNames(
        in antecedent: Expr, context: ProofContext
    ) -> (names: Set<String>, strongNames: Set<String>) {
        let expanded = expandOperators(
            antecedent, operators: usableOperators(context))
        var names: Set<String> = []
        var strongNames: Set<String> = []
        for conjunct in conjunctionParts(expanded) {
            if case .fairness(let isStrong, _, let action)
                = conjunct.kind {
                let name: String
                switch action.kind {
                case .identifier(let identifier):
                    name = identifier
                case .functionCall(let functionName, _):
                    name = functionName
                default:
                    continue
                }
                names.insert(name)
                if isStrong {
                    strongNames.insert(name)
                }
            }
        }
        return (names, strongNames)
    }

    /// The model's Init definition expanded to its
    /// conjuncts, when it is usable in this context.
    /// Induction and the temporal rules prove over the
    /// model's Init/Next, so an antecedent only covers
    /// the spec when its initial conjuncts include
    /// exactly those -- a different initial predicate
    /// (`x = 0 - 5` for a model starting at 0) is a
    /// different theorem, however spec-shaped, and
    /// stays unproven rather than proved by induction
    /// over the wrong initial states.
    func expandedModelInitParts(
        context: ProofContext
    ) -> [Expr]? {
        let operators = usableOperators(context)
        guard let initOperator = operators[
            model.specInitName ?? "Init"],
            initOperator.parameters.isEmpty,
            initOperator.operatorParameters.isEmpty
        else { return nil }
        return conjunctionParts(expandOperators(
            initOperator.expression, operators: operators))
    }

    /// The model's Next definition expanded, when usable.
    func expandedModelNext(context: ProofContext) -> Expr? {
        let operators = usableOperators(context)
        guard let nextOperator = operators["Next"],
            nextOperator.parameters.isEmpty,
            nextOperator.operatorParameters.isEmpty
        else { return nil }
        return expandOperators(
            nextOperator.expression, operators: operators)
    }

    /// Whether an action subscript mentions every model
    /// variable: `[Next]_x` in a two-variable model
    /// lets the other variable change freely on a
    /// stuttering step, which induction over the model
    /// does not cover.
    func subscriptCoversVariables(
        _ subscriptExpression: Expr, context: ProofContext
    ) -> Bool {
        let expanded = expandOperators(
            subscriptExpression,
            operators: usableOperators(context))
        return Set(model.variables.map(\.name))
            .isSubset(of: freeIdentifiers(expanded))
    }

    /// Whether an expression is the model's Next action
    /// boxed over all variables: `[Next]_vars`, with
    /// Next written out or through definitions.
    func isModelNextBox(
        _ expression: Expr, always: Bool,
        context: ProofContext
    ) -> Bool {
        guard case .actionBox(
            let body, let subscriptExpression, let isAlways)
            = expression.kind,
            isAlways == always,
            let modelNext = expandedModelNext(context: context)
        else { return false }
        let expandedBody = expandOperators(
            body, operators: usableOperators(context))
        return exprsEqual(expandedBody, modelNext)
            && subscriptCoversVariables(
                subscriptExpression, context: context)
    }

    func antecedentCoversSpec(
        _ antecedent: Expr, context: ProofContext
    ) -> Bool {
        guard let initParts = expandedModelInitParts(
            context: context)
        else { return false }
        let expanded = expandOperators(
            antecedent, operators: usableOperators(context))
        let conjuncts = conjunctionParts(expanded)
        let hasInit = initParts.allSatisfy { part in
            conjuncts.contains { exprsEqual($0, part) }
        }
        let hasNext = conjuncts.contains {
            isModelNextBox($0, always: true, context: context)
        }
        return hasNext && hasInit
    }

    /// Whether an antecedent is `Inv /\ [Next]_vars` or
    /// `Inv /\ Next` for the same invariant expression,
    /// with Next the model's own action: a different
    /// action in the box is a different step obligation
    /// than the induction step half proves.
    func antecedentIsStep(
        _ antecedent: Expr, invariant: Expr,
        context: ProofContext
    ) -> Bool {
        let conjuncts = conjunctionParts(antecedent)
        let hasInvariant = conjuncts.contains {
            exprsEqual($0, invariant)
        }
        let hasNext = conjuncts.contains { conjunct in
            switch conjunct.kind {
            case .actionBox:
                return isModelNextBox(
                    conjunct, always: false, context: context)
            case .identifier(let nextName):
                return nextName == "Next"
                    && expandedModelNext(context: context) != nil
            default:
                return false
            }
        }
        return hasInvariant && hasNext
    }

    func isInitialStep(_ fact: Expr, invariant: Expr) -> Bool {
        guard case .binary(.implies, let antecedent, let consequent)
            = fact.kind
        else { return false }
        return exprsEqual(consequent, invariant)
            && !containsTemporalOperator(antecedent)
            && !containsPrime(antecedent)
    }

    func isPreservationStep(
        _ fact: Expr, invariant: Expr, context: ProofContext
    ) -> Bool {
        guard case .binary(.implies, let antecedent, let consequent)
            = fact.kind,
              case .prime(let primed) = consequent.kind
        else { return false }
        return exprsEqual(primed, invariant)
            && antecedentIsStep(
                antecedent, invariant: invariant,
                context: context)
    }

    /// Whether discharged context facts close a temporal
    /// goal by leads-to transitivity: legs
    /// `Spec => P ~> R`, `Spec => R ~> Q` (the goal's own
    /// antecedent, structurally) chain to `Spec => P ~> Q`,
    /// and a discharged `Spec => <>R` or `Spec => []<>R`
    /// first leg chains to `Spec => <>Q` / `Spec => []<>Q`.
    /// An eventually goal also closes through legs whose
    /// first source the model's Init implies (`Init => P`
    /// discharged by the linear fragment): the behaviour
    /// starts in P, so the chain reaches Q. Only facts
    /// already in the context count, and those are exactly
    /// the steps discharged so far (plus ASSUME items,
    /// which the theorem may use as given).
    mutating func temporalChainCloses(
        antecedent: Expr, consequent: Expr, facts: [Expr],
        context: ProofContext
    ) -> Bool {
        var legs: [(source: Expr, target: Expr)] = []
        var eventuallyFirst: [Expr] = []
        var alwaysEventuallyFirst: [Expr] = []
        for fact in facts {
            guard case .binary(.implies, let factAntecedent, let body)
                = fact.kind,
                  exprsEqual(factAntecedent, antecedent)
            else { continue }
            switch body.kind {
            case .leadsTo(let source, let target):
                legs.append((source, target))
            case .eventually(let target):
                eventuallyFirst.append(target)
            case .always(let inner):
                if case .eventually(let target) = inner.kind {
                    alwaysEventuallyFirst.append(target)
                }
            default:
                continue
            }
        }
        func chainReaches(from start: Expr, to goal: Expr) -> Bool {
            var frontier = [start]
            var seen: [Expr] = [start]
            while let current = frontier.popLast() {
                if exprsEqual(current, goal) { return true }
                for leg in legs
                where exprsEqual(leg.source, current)
                    && !seen.contains(where: {
                        exprsEqual($0, leg.target)
                    }) {
                    seen.append(leg.target)
                    frontier.append(leg.target)
                }
            }
            return false
        }
        switch consequent.kind {
        case .leadsTo(let source, let target):
            // At least one leg must be spent: source == target
            // alone is the engine's already-holds case, not a
            // chain through discharged steps.
            return legs.contains {
                exprsEqual($0.source, source)
                    && chainReaches(from: $0.target, to: target)
            }
        case .eventually(let target):
            if eventuallyFirst.contains(where: {
                chainReaches(from: $0, to: target)
            }) {
                return true
            }
            guard let initParts = expandedModelInitParts(
                context: context), !initParts.isEmpty
            else { return false }
            let initial = initParts.dropFirst().reduce(
                initParts[0]
            ) {
                Expr(
                    .binary(.and, $0, $1), line: target.line)
            }
            return legs.contains { leg in
                guard chainReaches(
                    from: leg.target, to: target)
                else { return false }
                let implication = Expr(
                    .binary(.implies, initial, leg.source),
                    line: target.line)
                return dischargeGoal(
                    implication, facts: [],
                    context: context, name: "chain",
                    line: target.line).isProved
            }
        case .always(let inner):
            guard case .eventually(let target) = inner.kind
            else { return false }
            return alwaysEventuallyFirst.contains {
                chainReaches(from: $0, to: target)
            }
        default:
            return false
        }
    }

    /// Structural expression equality ignoring line numbers:
    /// the same assertion written on two proof lines is the
    /// same fact.
    func exprsEqual(_ left: Expr, _ right: Expr) -> Bool {
        func allEqual(_ xs: [Expr], _ ys: [Expr]) -> Bool {
            xs.count == ys.count
                && zip(xs, ys).allSatisfy { exprsEqual($0, $1) }
        }
        func bindersEqual(
            _ xs: [TLABinder], _ ys: [TLABinder]
        ) -> Bool {
            xs.count == ys.count
                && zip(xs, ys).allSatisfy {
                    $0.name == $1.name
                        && $0.tupleNames == $1.tupleNames
                        && exprsEqual($0.domain, $1.domain)
                }
        }
        switch (left.kind, right.kind) {
        case (.literal(let a), .literal(let b)):
            return a == b
        case (.identifier(let a), .identifier(let b)):
            return a == b
        case (.memberAccess(let a, let x),
              .memberAccess(let b, let y)):
            return a == b && x == y
        case (.nilLiteral, .nilLiteral):
            return true
        case (.trap(let a), .trap(let b)):
            return a == b
        case (.unary(let a, let x), .unary(let b, let y)):
            return a == b && exprsEqual(x, y)
        case (.binary(let a, let x1, let x2),
              .binary(let b, let y1, let y2)):
            return a == b && exprsEqual(x1, y1)
                && exprsEqual(x2, y2)
        case (.prime(let x), .prime(let y)),
             (.always(let x), .always(let y)),
             (.eventually(let x), .eventually(let y)),
             (.unchanged(let x), .unchanged(let y)),
             (.enabled(let x), .enabled(let y)),
             (.unwrap(let x), .unwrap(let y)),
             (.tail(let x), .tail(let y)):
            return exprsEqual(x, y)
        case (.leadsTo(let x1, let x2), .leadsTo(let y1, let y2)),
             (.coalesce(let x1, let x2), .coalesce(let y1, let y2)),
             (.append(let x1, let x2), .append(let y1, let y2)),
             (.setInsert(let x1, let x2),
              .setInsert(let y1, let y2)),
             (.setRemove(let x1, let x2),
              .setRemove(let y1, let y2)),
             (.functionSet(let x1, let x2),
              .functionSet(let y1, let y2)):
            return exprsEqual(x1, y1) && exprsEqual(x2, y2)
        case (.actionBox(let x1, let x2, let a),
              .actionBox(let y1, let y2, let b)):
            return a == b && exprsEqual(x1, y1)
                && exprsEqual(x2, y2)
        case (.actionDiamond(let x1, let x2),
              .actionDiamond(let y1, let y2)):
            return exprsEqual(x1, y1) && exprsEqual(x2, y2)
        case (.fairness(let a, let x1, let x2),
              .fairness(let b, let y1, let y2)):
            return a == b && exprsEqual(x1, y1)
                && exprsEqual(x2, y2)
        case (.functionCall(let a, let xs),
              .functionCall(let b, let ys)):
            return a == b && xs.count == ys.count
                && zip(xs, ys).allSatisfy {
                    $0.label == $1.label
                        && exprsEqual($0.value, $1.value)
                }
        case (.index(let x1, let x2), .index(let y1, let y2)),
             (.tlaIndex(let x1, let x2), .tlaIndex(let y1, let y2)):
            return exprsEqual(x1, y1) && exprsEqual(x2, y2)
        case (.dictionaryUpdate(let x1, let x2, let x3),
              .dictionaryUpdate(let y1, let y2, let y3)),
             (.arrayUpdate(let x1, let x2, let x3),
              .arrayUpdate(let y1, let y2, let y3)):
            return exprsEqual(x1, y1) && exprsEqual(x2, y2)
                && exprsEqual(x3, y3)
        case (.member(let x, let a), .member(let y, let b)):
            return a == b && exprsEqual(x, y)
        case (.call(let x, let a, let xs),
              .call(let y, let b, let ys)):
            return a == b && exprsEqual(x, y)
                && allEqual(xs, ys)
        case (.allSatisfy(let x1, let x2),
              .allSatisfy(let y1, let y2)):
            return exprsEqual(x1, y1) && exprsEqual(x2, y2)
        case (.conditional(let c1, let t1, let e1),
              .conditional(let c2, let t2, let e2)):
            return exprsEqual(c1, c2) && exprsEqual(t1, t2)
                && exprsEqual(e1, e2)
        case (.arrayLiteral(let xs), .arrayLiteral(let ys)),
             (.setLiteral(let xs), .setLiteral(let ys)):
            return allEqual(xs, ys)
        case (.dictionaryLiteral(let xs),
              .dictionaryLiteral(let ys)):
            return xs.count == ys.count
                && zip(xs, ys).allSatisfy {
                    exprsEqual($0.key, $1.key)
                        && exprsEqual($0.value, $1.value)
                }
        case (.quantified(let a, let xs, let x),
              .quantified(let b, let ys, let y)):
            return a == b && bindersEqual(xs, ys)
                && exprsEqual(x, y)
        case (.setBuilder(let x1, let xs, let x2),
              .setBuilder(let y1, let ys, let y2)):
            return bindersEqual(xs, ys)
                && exprsEqual(x1, y1)
                && ((x2 == nil && y2 == nil)
                    || (x2 != nil && y2 != nil
                        && exprsEqual(x2!, y2!)))
        case (.functionConstructor(let xs, let x),
              .functionConstructor(let ys, let y)):
            return bindersEqual(xs, ys) && exprsEqual(x, y)
        case (.recordSet(let xs), .recordSet(let ys)):
            return xs.count == ys.count
                && zip(xs, ys).allSatisfy {
                    $0.name == $1.name
                        && exprsEqual($0.domain, $1.domain)
                }
        case (.except(let x, let xs), .except(let y, let ys)):
            return exprsEqual(x, y) && xs.count == ys.count
                && zip(xs, ys).allSatisfy { update, other in
                    update.path.count == other.path.count
                        && zip(update.path, other.path)
                            .allSatisfy { component, other in
                                switch (component, other) {
                                case (.key(let a), .key(let b)):
                                    return exprsEqual(a, b)
                                case (.field(let a), .field(let b)):
                                    return a == b
                                default:
                                    return false
                                }
                            }
                        && exprsEqual(update.value, other.value)
                }
        case (.choose(let x, let xBody),
              .choose(let y, let yBody)):
            return bindersEqual([x], [y])
                && exprsEqual(xBody, yBody)
        case (.letIn(let xs, let x), .letIn(let ys, let y)):
            return xs.count == ys.count
                && zip(xs, ys).allSatisfy {
                    $0.name == $1.name
                        && $0.parameters == $1.parameters
                        && $0.operatorParameters
                            == $1.operatorParameters
                        && exprsEqual($0.value, $1.value)
                }
                && exprsEqual(x, y)
        case (.lambda(let xs, let x), .lambda(let ys, let y)):
            return xs == ys && exprsEqual(x, y)
        case (.subexpression(let x, let a),
              .subexpression(let y, let b)):
            return a == b && exprsEqual(x, y)
        case (.subexpressionApply(let x, let xs),
              .subexpressionApply(let y, let ys)):
            return xs.count == ys.count && exprsEqual(x, y)
                && zip(xs, ys).allSatisfy { exprsEqual($0, $1) }
        case (.actionCompose(let x, let xRight),
              .actionCompose(let y, let yRight)):
            return exprsEqual(x, y) && exprsEqual(xRight, yRight)
        case (.label(_, let x), _):
            return exprsEqual(x, right)
        case (_, .label(_, let y)):
            return exprsEqual(left, y)
        default:
            return false
        }
    }

    func conjunctionParts(_ expression: Expr) -> [Expr] {
        if case .binary(.and, let left, let right) = expression.kind {
            return conjunctionParts(left) + conjunctionParts(right)
        }
        return [expression]
    }
}
