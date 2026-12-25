#if !os(WASI)
import Foundation
#endif

/// External Isabelle, Zenon, and LS4 proof backends for
/// `BY Isabelle` / `BY Isa("blast")` / `BY Zenon` /
/// `BY LS4` / `BY PTL` proof steps, under the same
/// soundness contract as the SMT backend
/// (SMTBackend.swift):
///
/// - the obligation (the context/cited facts plus the
///   goal) is translated to the backend's input format --
///   an Isabelle/HOL theory, a TPTP first-order problem
///   for Zenon, or LS4's TRP clause form for the negated
///   temporal obligation -- and handed to the external
///   process;
/// - only the backend's success response proves the
///   obligation (Isabelle exits 0 building the theory
///   session; Zenon prints `PROOF-FOUND`; LS4 prints
///   `UNSAT` for the negated obligation);
/// - failure, a missing executable, a timeout, and a
///   goal outside the translatable fragment stay
///   unproven, with the reason named. A backend never
///   refutes: there is no model to verify exactly, so a
///   "no proof" answer is unproven, not a counterexample.
///
/// The translatable fragment is the one the SMT backend
/// reads: integer/Bool arithmetic and logic, equality,
/// quantification over Int/Nat/BOOLEAN/ranges/finite
/// literal sets, membership in those domains, integer
/// dictionary entries and lengths as abstract integer
/// variables, and uninterpreted functions over those
/// sorts. Facts outside the fragment are dropped, which
/// only makes the goal harder to prove; a goal outside
/// the fragment is never sent to the backend at all, so
/// nothing is proved by mistranslation. Temporal goals
/// are outside that fragment; they are LS4/PTL territory
/// (below). This is deliberately not
/// TLAPM's Isabelle/TLA+ object logic or its extended
/// Zenon: the obligation is encoded directly in
/// Isabelle/HOL and in first-order logic with ordered
/// -ring axioms for the arithmetic symbols, so set
/// theory beyond the fragment above stays unproven.
///
/// No backend is bundled. Install Isabelle, Zenon, or
/// LS4 and either pass the executable path, set
/// `$TLA_ISABELLE` / `$TLA_ZENON` / `$TLA_LS4`, or put
/// `isabelle` / `zenon` / `ls4` on `PATH` for discovery.
/// A `BY Isabelle` / `BY Zenon` / `BY LS4` / `BY PTL`
/// step requests the backend explicitly and discovers an
/// executable when no option was given.
///
/// LS4 is TLAPM's propositional temporal logic backend:
/// `PTL` and `LS4` (and `LS4T(seconds)`) name the same
/// decision procedure there, and here. The obligation is
/// negated and put in separated normal form over atoms
/// for the state predicates: boolean and temporal
/// structure (`[]`, `<>`, `~>`, primed predicates,
/// `[A]_e`, `<<A>>_e`, `WF_e(A)` / `SF_e(A)` through
/// `ENABLED <<A>>_e`) is translated, and everything
/// below that structure is an atom, identified by its
/// syntactic shape. Abstracting a subformula as an atom
/// only weakens the negated obligation, so an UNSAT
/// answer still proves the obligation; a SAT answer is
/// a model of the abstraction, not a counterexample,
/// and stays unproven. Context facts are asserted at
/// the first state (a state assumption holds there, not
/// always); cited proved steps/theorems/library lemmas
/// are asserted at every state, but only when the proof
/// stands under no ASSUME assumption -- a step proved
/// under `ASSUME x = 1` must not be always-lifted into
/// a proof of `[](x = 1)`.

/// Options for the Isabelle backend.
public struct IsabelleBackendOptions: Equatable, Sendable {
    /// The `isabelle` executable; nil discovers one from
    /// `$TLA_ISABELLE`, then `isabelle` on `PATH`.
    public var executablePath: String?
    /// Per-obligation timeout, in seconds. Isabelle
    /// startup is slow, so the default is generous.
    public var timeoutSeconds: Double

    public init(
        executablePath: String? = nil,
        timeoutSeconds: Double = 60
    ) {
        self.executablePath = executablePath
        self.timeoutSeconds = timeoutSeconds
    }

    public static func discoverExecutable(
        environment providedEnvironment: [String: String]? = nil,
        isExecutable providedIsExecutable: ((String) -> Bool)? = nil
    ) -> String? {
        discoverBackendExecutable(
            environmentVariable: "TLA_ISABELLE",
            names: ["isabelle"],
            environment: providedEnvironment,
            isExecutable: providedIsExecutable)
    }

    func resolvedExecutable() -> String? {
        executablePath ?? Self.discoverExecutable()
    }
}

/// Options for the Zenon backend.
public struct ZenonBackendOptions: Equatable, Sendable {
    /// The `zenon` executable; nil discovers one from
    /// `$TLA_ZENON`, then `zenon` on `PATH`.
    public var executablePath: String?
    /// Per-obligation timeout, in seconds.
    public var timeoutSeconds: Double

    public init(
        executablePath: String? = nil,
        timeoutSeconds: Double = 10
    ) {
        self.executablePath = executablePath
        self.timeoutSeconds = timeoutSeconds
    }

    public static func discoverExecutable(
        environment providedEnvironment: [String: String]? = nil,
        isExecutable providedIsExecutable: ((String) -> Bool)? = nil
    ) -> String? {
        discoverBackendExecutable(
            environmentVariable: "TLA_ZENON",
            names: ["zenon"],
            environment: providedEnvironment,
            isExecutable: providedIsExecutable)
    }

    func resolvedExecutable() -> String? {
        executablePath ?? Self.discoverExecutable()
    }
}


/// Options for the LS4 backend (`BY LS4` / `BY PTL`).
public struct LS4BackendOptions: Equatable, Sendable {
    /// The `ls4` executable; nil discovers one from
    /// `$TLA_LS4`, then `ls4` on `PATH`.
    public var executablePath: String?
    /// Per-obligation timeout, in seconds. A
    /// `BY LS4T(seconds)` step overrides it.
    public var timeoutSeconds: Double

    public init(
        executablePath: String? = nil,
        timeoutSeconds: Double = 10
    ) {
        self.executablePath = executablePath
        self.timeoutSeconds = timeoutSeconds
    }

    public static func discoverExecutable(
        environment providedEnvironment: [String: String]? = nil,
        isExecutable providedIsExecutable: ((String) -> Bool)? = nil
    ) -> String? {
        discoverBackendExecutable(
            environmentVariable: "TLA_LS4",
            names: ["ls4"],
            environment: providedEnvironment,
            isExecutable: providedIsExecutable)
    }

    func resolvedExecutable() -> String? {
        executablePath ?? Self.discoverExecutable()
    }
}

private func discoverBackendExecutable(
    environmentVariable: String,
    names: [String],
    environment providedEnvironment: [String: String]?,
    isExecutable providedIsExecutable: ((String) -> Bool)?
) -> String? {
    let environment = providedEnvironment ?? processEnvironment()
    let isExecutable = providedIsExecutable
        ?? isExecutableFile(atPath:)
    if let override = environment[environmentVariable],
       !override.isEmpty, isExecutable(override) {
        return override
    }
    let directories = (environment["PATH"] ?? "")
        .split(separator: ":").map(String.init)
    for name in names {
        for directory in directories where !directory.isEmpty {
            let candidate = directory + "/" + name
            if isExecutable(candidate) {
                return candidate
            }
        }
    }
    return nil
}

/// A backend a BY fact requests.
enum RequestedProofBackend: Equatable {
    /// `BY Isabelle`, `BY Isa`, or `BY Isa("blast")`;
    /// the tactic is the parenthesised string when given.
    case isabelle(tactic: String?)
    /// `BY Zenon`.
    case zenon
    /// `BY LS4` / `BY LS4T(seconds)` / `BY PTL`: TLAPM's
    /// propositional temporal logic backend. The display
    /// name is the spelling the proof script used, so a
    /// reason names what was asked for; the timeout is
    /// the parenthesised seconds when given.
    case ls4(displayName: String, timeoutSeconds: Double?)

    var displayName: String {
        switch self {
        case .isabelle: return "Isabelle"
        case .zenon: return "Zenon"
        case .ls4(let displayName, _): return displayName
        }
    }

    /// Whether this request is the `PTL` spelling, whose
    /// bare form keeps the built-in temporal rules as a
    /// fallback (slice 107) beside the LS4 attempt.
    var isPTL: Bool {
        if case .ls4(let displayName, _) = self {
            return displayName == "PTL"
        }
        return false
    }

    /// Parses a BY fact name as a backend request, or nil
    /// when it names something else.
    static func parse(_ factName: String) -> RequestedProofBackend? {
        let name = String(factName.prefix(while: { $0 != "(" }))
        switch name {
        case "Zenon":
            return .zenon
        case "LS4", "LS4T", "PTL":
            var timeout: Double?
            if let open = factName.firstIndex(of: "("),
               factName.hasSuffix(")") {
                let inner = trimmingWhitespace(String(
                    factName[factName.index(after: open)
                        ..< factName.index(
                            before: factName.endIndex)]))
                timeout = Double(inner)
            }
            return .ls4(
                displayName: name == "PTL" ? "PTL" : "LS4",
                timeoutSeconds: timeout)
        case "Isabelle", "Isa":
            var tactic: String?
            if let open = factName.firstIndex(of: "("),
               factName.hasSuffix(")") {
                var inner = String(
                    factName[factName.index(after: open)
                        ..< factName.index(before: factName.endIndex)])
                inner = trimmingWhitespace(inner)
                if inner.hasPrefix("\""), inner.hasSuffix("\""),
                   inner.count >= 2 {
                    inner = String(inner.dropFirst().dropLast())
                }
                if !inner.isEmpty { tactic = inner }
            }
            return .isabelle(tactic: tactic)
        default:
            return nil
        }
    }
}

enum ProofBackendOutcome {
    case proved
    case unproven(reason: String)
}

/// Isabelle tactics this backend will run. The tactic
/// text comes from the proof script, so it is checked
/// against an allowlist: an arbitrary method string
/// could otherwise smuggle `sorry` (or any other proof
/// -closing cheat) into the generated theory and
/// "prove" a false obligation.
private let allowedIsabelleTactics: Set<String> = [
    "auto", "blast", "force", "fastforce", "simp",
    "clarsimp", "arith", "linarith", "nlinarith",
    "presburger",
    "metis", "meson", "blast+", "auto+",
]

/// Attempts one obligation (facts plus goal, definitions
/// already expanded by the caller) with a requested
/// backend.
func proofBackendAttempt(
    _ backend: RequestedProofBackend,
    goal: Expr,
    facts: [Expr],
    alwaysFacts: [Expr] = [],
    model: AnalyzedModel,
    extraIntegerNames: Set<String>,
    operators: [String: AnalyzedOperator] = [:],
    isabelle: IsabelleBackendOptions?,
    zenon: ZenonBackendOptions?,
    ls4: LS4BackendOptions? = nil
) -> ProofBackendOutcome {
    #if os(WASI)
    return .unproven(
        reason: "BY \(backend.displayName): the "
            + "\(backend.displayName) backend is unavailable "
            + "in the Wasm build (no process can be spawned); "
            + "the obligation stays unproven")
    #else
    // The Isabelle/Zenon fragment reads every fact as a
    // hypothesis of the (state) obligation; the LS4
    // fragment below keeps the initial/always split.
    let facts = facts + alwaysFacts.filter { alwaysFact in
        !facts.contains { $0.kind == alwaysFact.kind }
    }
    switch backend {
    case .ls4(let displayName, let timeoutOverride):
        let options = ls4 ?? LS4BackendOptions()
        guard let executable = options.resolvedExecutable()
        else {
            return .unproven(
                reason: "BY \(displayName): no ls4 executable "
                    + "was found (set $TLA_LS4 or put ls4 on "
                    + "PATH); the obligation stays unproven")
        }
        var translator = LS4Translator(
            model: model, operators: operators)
        guard let problem = translator.problem(
            goal: goal, initialFacts: facts,
            alwaysFacts: alwaysFacts)
        else {
            return .unproven(
                reason: "BY \(displayName): translation gave "
                    + "up -- "
                    + (translator.failure
                        ?? "the goal is outside the "
                        + "translatable fragment")
                    + "; the obligation stays unproven")
        }
        // LS4 reads its TRP clause form from a file
        // argument; UNSAT of the negated obligation is
        // the success response, SAT a model of the
        // abstraction (unproven, never a refutation).
        let directory = FileManager.default.temporaryDirectory
            .appendingPathComponent(
                "tla-ls4-\(UUID().uuidString)")
        let problemPath = directory
            .appendingPathComponent("obligation.trp").path
        do {
            try FileManager.default.createDirectory(
                at: directory, withIntermediateDirectories: true)
            try problem.write(
                toFile: problemPath, atomically: true,
                encoding: .utf8)
        } catch {
            return .unproven(
                reason: "BY \(displayName): could not write "
                    + "the obligation problem: "
                    + error.localizedDescription)
        }
        defer {
            try? FileManager.default.removeItem(at: directory)
        }
        switch runExternalProcess(
            executable: executable,
            arguments: [problemPath],
            input: "",
            timeoutSeconds: timeoutOverride
                ?? options.timeoutSeconds,
            label: "LS4")
        {
        case .failed(let reason):
            return .unproven(
                reason: "BY \(displayName): " + reason)
        case .output(let output, let status):
            if output.contains("UNSAT") {
                return .proved
            }
            if output.contains("SAT:") {
                return .unproven(
                    reason: "BY \(displayName): LS4 found "
                        + "the negated obligation "
                        + "satisfiable (a model of the "
                        + "propositional abstraction); it "
                        + "stays unproven")
            }
            let excerpt = backendExcerpt(output)
            return .unproven(
                reason: "BY \(displayName): LS4 output was "
                    + "not understood (exit \(status))"
                    + (excerpt.isEmpty
                        ? "" : ": \(excerpt)"))
        }
    case .zenon:
        let options = zenon ?? ZenonBackendOptions()
        guard let executable = options.resolvedExecutable()
        else {
            return .unproven(
                reason: "BY Zenon: no zenon executable was "
                    + "found (set $TLA_ZENON or put zenon on "
                    + "PATH); the obligation stays unproven")
        }
        var translator = BackendTranslator(
            model: model, extraIntegerNames: extraIntegerNames,
            format: .zenon)
        guard let problem = translator.zenonProblem(
            goal: goal, facts: facts)
        else {
            return .unproven(
                reason: "BY Zenon: translation gave up -- "
                    + (translator.failure
                        ?? "the goal is outside the "
                        + "translatable fragment")
                    + "; the obligation stays unproven")
        }
        switch runExternalProcess(
            executable: executable,
            arguments: ["-p0", "-itptp", "-"],
            input: problem,
            timeoutSeconds: options.timeoutSeconds,
            label: "Zenon")
        {
        case .failed(let reason):
            return .unproven(reason: "BY Zenon: " + reason)
        case .output(let output, _):
            if output.contains("NO-PROOF-FOUND") {
                return .unproven(
                    reason: "BY Zenon: Zenon found no proof "
                        + "of the obligation; it stays "
                        + "unproven")
            }
            if output.contains("PROOF-FOUND") {
                return .proved
            }
            let excerpt = backendExcerpt(output)
            return .unproven(
                reason: "BY Zenon: Zenon output was not "
                    + "understood: \(excerpt)")
        }
    case .isabelle(let tactic):
        let method = tactic ?? "auto"
        guard allowedIsabelleTactics.contains(method) else {
            return .unproven(
                reason: "BY Isa(\"\(method)\"): that Isabelle "
                    + "tactic is not in the allowlist ("
                    + allowedIsabelleTactics.sorted()
                        .joined(separator: ", ")
                    + "); the obligation stays unproven")
        }
        let options = isabelle ?? IsabelleBackendOptions()
        guard let executable = options.resolvedExecutable()
        else {
            return .unproven(
                reason: "BY Isabelle: no isabelle executable "
                    + "was found (set $TLA_ISABELLE or put "
                    + "isabelle on PATH); the obligation "
                    + "stays unproven")
        }
        var translator = BackendTranslator(
            model: model, extraIntegerNames: extraIntegerNames,
            format: .isabelle)
        guard let theory = translator.isabelleTheory(
            goal: goal, facts: facts, tactic: method)
        else {
            return .unproven(
                reason: "BY Isabelle: translation gave up -- "
                    + (translator.failure
                        ?? "the goal is outside the "
                        + "translatable fragment")
                    + "; the obligation stays unproven")
        }
        // Isabelle checks a theory as a session: a ROOT
        // file naming the theory, built with
        // `isabelle build`, whose exit status is the
        // success response.
        let directory = FileManager.default.temporaryDirectory
            .appendingPathComponent(
                "tla-isabelle-\(UUID().uuidString)")
        let theoryPath = directory
            .appendingPathComponent("TLAObligation.thy").path
        let rootPath = directory
            .appendingPathComponent("ROOT").path
        do {
            try FileManager.default.createDirectory(
                at: directory, withIntermediateDirectories: true)
            try theory.write(
                toFile: theoryPath, atomically: true,
                encoding: .utf8)
            try "session TLAObligationSession = HOL +\n"
                .appending("  theories TLAObligation\n")
                .write(
                    toFile: rootPath, atomically: true,
                    encoding: .utf8)
        } catch {
            return .unproven(
                reason: "BY Isabelle: could not write the "
                    + "obligation theory: "
                    + error.localizedDescription)
        }
        defer {
            try? FileManager.default.removeItem(at: directory)
        }
        switch runExternalProcess(
            executable: executable,
            arguments: [
                "build", "-d", directory.path,
                "TLAObligationSession",
            ],
            input: "",
            timeoutSeconds: options.timeoutSeconds,
            label: "Isabelle")
        {
        case .failed(let reason):
            return .unproven(reason: "BY Isabelle: " + reason)
        case .output(let output, let status):
            if status == 0,
               !output.contains("***"),
               !output.contains("Failed") {
                return .proved
            }
            let excerpt = backendExcerpt(output)
            return .unproven(
                reason: "BY Isabelle: Isabelle did not prove "
                    + "the obligation (exit \(status))"
                    + (excerpt.isEmpty
                        ? "" : ": \(excerpt)"))
        }
    }
    #endif
}

/// A one-line excerpt of backend output for a reason:
/// control characters (progress spinners) stripped.
private func backendExcerpt(_ output: String) -> String {
    let cleaned = output.unicodeScalars.filter {
        $0.value >= 0x20 || $0 == "\n"
    }
    return replacingOccurrences(
        in: String(String.UnicodeScalarView(cleaned))
            .prefix(200),
        of: "\n", with: " ")
}

// MARK: - Translation

private enum BackendSort: Equatable {
    case int
    case bool
}

private enum BackendFormat {
    case isabelle
    case zenon
}

/// Translates an obligation to Isabelle/HOL or TPTP.
/// A nil goal term means the goal is outside the
/// fragment; facts that do not translate are dropped
/// (which only makes the goal harder).
private struct BackendTranslator {
    let model: AnalyzedModel
    let extraIntegerNames: Set<String>
    let format: BackendFormat
    private(set) var failure: String?
    /// Free variables by source name, with their sort and
    /// backend spelling, in declaration order.
    private var freeVariables:
        [(name: String, sort: BackendSort, spelling: String)] = []
    private var freeSorts: [String: BackendSort] = [:]
    /// Uninterpreted functions by source name.
    private var functions:
        [(name: String, arguments: [BackendSort],
          result: BackendSort, spelling: String)] = []
    private var functionSignatures:
        [String: (arguments: [BackendSort], result: BackendSort)] = [:]
    /// Bound names (quantifier binders) to term and sort.
    private var bound: [String: (term: String, sort: BackendSort)] = [:]
    /// Side facts from abstract variables (lengths are
    /// nonnegative), as translated terms.
    private var sideFacts: [String] = []
    private var spellingCounter = 0

    init(
        model: AnalyzedModel,
        extraIntegerNames: Set<String>,
        format: BackendFormat
    ) {
        self.model = model
        self.extraIntegerNames = extraIntegerNames
        self.format = format
    }

    // MARK: Whole-obligation rendering

    mutating func zenonProblem(
        goal: Expr, facts: [Expr]
    ) -> String? {
        guard let goalTerm = translate(goal, expected: .bool),
              failure == nil
        else {
            if failure == nil {
                failure = "the goal is outside the "
                    + "translatable fragment (integer/Bool "
                    + "arithmetic and logic, quantification "
                    + "over Int/Nat/BOOLEAN/ranges)"
            }
            return nil
        }
        var axioms: [String] = []
        for (index, fact) in facts.enumerated() {
            if let term = translate(fact, expected: .bool) {
                axioms.append(
                    "fof(fact_\(index), axiom, \(term)).")
            }
            if failure != nil { return nil }
        }
        for (index, side) in sideFacts.enumerated() {
            axioms.append(
                "fof(side_\(index), axiom, \(side)).")
        }
        var problem = "% Generated by tla-swift: one proof "
            + "obligation for Zenon.\n"
        problem += Self.zenonArithmeticAxioms
        problem += axioms.joined(separator: "\n")
        if !axioms.isEmpty { problem += "\n" }
        problem += "fof(obligation, conjecture, \(goalTerm)).\n"
        return problem
    }

    mutating func isabelleTheory(
        goal: Expr, facts: [Expr], tactic: String
    ) -> String? {
        guard let goalTerm = translate(goal, expected: .bool),
              failure == nil
        else {
            if failure == nil {
                failure = "the goal is outside the "
                    + "translatable fragment (integer/Bool "
                    + "arithmetic and logic, quantification "
                    + "over Int/Nat/BOOLEAN/ranges)"
            }
            return nil
        }
        var assumptions: [String] = []
        for fact in facts {
            if let term = translate(fact, expected: .bool) {
                assumptions.append(term)
            }
            if failure != nil { return nil }
        }
        assumptions += sideFacts
        var theory = "theory TLAObligation\n  imports Main\n"
            + "begin\n\nlemma obligation:\n"
        let fixes = freeVariables.map {
            "\($0.spelling) :: \($0.sort == .int ? "int" : "bool")"
        } + functions.map { function in
            let argumentTypes = function.arguments.map {
                $0 == .int ? "int" : "bool"
            }
            let resultType =
                function.result == .int ? "int" : "bool"
            return "\(function.spelling) :: \""
                + (argumentTypes + [resultType])
                    .joined(separator: " \\<Rightarrow> ")
                + "\""
        }
        if !fixes.isEmpty {
            theory += "  fixes "
                + fixes.joined(separator: "\n    and ")
                + "\n"
        }
        if !assumptions.isEmpty {
            theory += "  assumes "
                + assumptions.map { "\"\($0)\"" }
                    .joined(separator: "\n    and ")
                + "\n"
        }
        theory += "  shows \"\(goalTerm)\"\n"
        // Isar tactics do not use unnamed assumptions
        // unless they are supplied: verified against
        // Isabelle2026, where a goal identical to its
        // cited fact failed to finish under a bare
        // `by auto` and builds with `using assms`.
        theory += assumptions.isEmpty
            ? "  by \(tactic)\n\nend\n"
            : "  using assms by \(tactic)\n\nend\n"
        return theory
    }

    /// Ordered-ring axioms for the arithmetic symbols in
    /// the TPTP encoding. Every axiom is true of the
    /// integers, so a Zenon proof from them is a proof
    /// of the obligation; they are deliberately the
    /// standard ring/order facts, nothing stronger.
    private static let zenonArithmeticAxioms = """
        fof(add_comm, axiom, ![X, Y]: add(X, Y) = add(Y, X)).
        fof(add_assoc, axiom,
            ![X, Y, Z]: add(add(X, Y), Z) = add(X, add(Y, Z))).
        fof(add_zero, axiom, ![X]: add(X, zero) = X).
        fof(add_neg, axiom, ![X]: add(X, neg(X)) = zero).
        fof(sub_def, axiom,
            ![X, Y]: sub(X, Y) = add(X, neg(Y))).
        fof(mul_comm, axiom, ![X, Y]: mul(X, Y) = mul(Y, X)).
        fof(mul_assoc, axiom,
            ![X, Y, Z]: mul(mul(X, Y), Z) = mul(X, mul(Y, Z))).
        fof(mul_one, axiom, ![X]: mul(X, one) = X).
        fof(mul_zero, axiom, ![X]: mul(X, zero) = zero).
        fof(distrib, axiom,
            ![X, Y, Z]: mul(X, add(Y, Z))
                = add(mul(X, Y), mul(X, Z))).
        fof(le_refl, axiom, ![X]: le(X, X)).
        fof(le_trans, axiom,
            ![X, Y, Z]: ((le(X, Y) & le(Y, Z)) => le(X, Z))).
        fof(le_antisym, axiom,
            ![X, Y]: ((le(X, Y) & le(Y, X)) => X = Y)).
        fof(le_total, axiom, ![X, Y]: (le(X, Y) | le(Y, X))).
        fof(le_add, axiom,
            ![X, Y, Z]: (le(X, Y) => le(add(X, Z), add(Y, Z)))).
        fof(mul_nonneg, axiom,
            ![X, Y]: ((le(zero, X) & le(zero, Y))
                => le(zero, mul(X, Y)))).
        fof(lt_def, axiom,
            ![X, Y]: (lt(X, Y) <=> (le(X, Y) & X != Y))).
        fof(zero_lt_one, axiom, lt(zero, one)).

        """

    // MARK: Names

    /// A backend spelling for a source name: Isabelle
    /// identifiers keep their shape (primed names get a
    /// suffix), TPTP constants are lowercase symbols and
    /// bound variables uppercase. Collisions get a
    /// numeric suffix, so two source names never merge.
    private mutating func spelling(
        for name: String, bound: Bool = false
    ) -> String {
        spellingCounter += 1
        let cleaned = name.map { character -> Character in
            character.isLetter || character.isNumber
                || character == "_"
                ? character : "_"
        }
        var base = String(cleaned)
        if base.isEmpty || base.first?.isNumber == true {
            base = "v" + base
        }
        switch format {
        case .isabelle:
            return "\(base)_\(spellingCounter)"
        case .zenon:
            return bound
                ? "V_\(base.uppercased())_\(spellingCounter)"
                : "tla_\(base.lowercased())_\(spellingCounter)"
        }
    }

    private mutating func declareFree(
        _ name: String, sort: BackendSort
    ) -> String? {
        if let existing = freeSorts[name] {
            if existing != sort {
                failure = "'\(name)' is read as both "
                    + "\(existing) and \(sort)"
                return nil
            }
            return freeVariables.first {
                $0.name == name
            }?.spelling
        }
        let spelling = spelling(for: name)
        freeSorts[name] = sort
        freeVariables.append(
            (name: name, sort: sort, spelling: spelling))
        return spelling
    }

    // MARK: Expressions

    private mutating func translate(
        _ expression: Expr, expected: BackendSort?
    ) -> String? {
        guard let (term, sort) = translateSorted(
            expression, expected: expected)
        else { return nil }
        if let expected, sort != expected { return nil }
        return term
    }

    private mutating func translateSorted(
        _ expression: Expr, expected: BackendSort?
    ) -> (term: String, sort: BackendSort)? {
        switch expression.kind {
        case .literal(.int(let value)):
            return (intLiteral(value), .int)
        case .literal(.bool(let value)):
            return (boolLiteral(value), .bool)
        case .identifier(let name):
            if let boundEntry = bound[name] {
                return boundEntry
            }
            if let constant = model.constantValues[name] {
                switch constant {
                case .int(let value):
                    return (intLiteral(value), .int)
                case .bool(let value):
                    return (boolLiteral(value), .bool)
                default:
                    return nil
                }
            }
            // A state variable, an introduced name, or any
            // other free name the context determines a
            // sort for: an uninterpreted variable of that
            // sort. Abstracting a folded definition the
            // same way is sound -- a proof for every value
            // of the atom is a proof for the definition.
            let sort: BackendSort?
            switch model.variableTypes[name] {
            case .int: sort = .int
            case .bool: sort = .bool
            case nil:
                sort = extraIntegerNames.contains(name)
                    ? .int : expected
            default: sort = nil
            }
            guard let sort,
                  let spelling = declareFree(name, sort: sort)
            else { return nil }
            return (spelling, sort)
        case .prime(let inner):
            guard case .identifier(let name) = inner.kind
            else { return nil }
            let sort: BackendSort?
            switch model.variableTypes[name] {
            case .int: sort = .int
            case .bool: sort = .bool
            case nil: sort = expected
            default: sort = nil
            }
            guard let sort,
                  let spelling = declareFree(
                      name + "'", sort: sort)
            else { return nil }
            return (spelling, sort)
        case .unchanged(let inner):
            guard case .identifier(let name) = inner.kind,
                  let before = translateSorted(
                      Expr(.identifier(name), line: expression.line),
                      expected: nil),
                  let after = translateSorted(
                      Expr(
                          .prime(Expr(
                              .identifier(name),
                              line: expression.line)),
                          line: expression.line),
                      expected: before.sort)
            else { return nil }
            return (equality(before.term, after.term), .bool)
        case .label(_, let body):
            return translateSorted(body, expected: expected)
        case .unary(.not, let inner):
            guard let term = translate(inner, expected: .bool)
            else { return nil }
            return (negation(term), .bool)
        case .unary(.negate, let inner):
            guard let term = translate(inner, expected: .int)
            else { return nil }
            return (negated(term), .int)
        case .binary(let op, let left, let right):
            return translateBinary(op, left, right)
        case .conditional(let condition, let thenExpr, let elseExpr):
            guard let conditionTerm = translate(
                condition, expected: .bool),
                  let thenSorted = translateSorted(
                      thenExpr, expected: expected),
                  let elseTerm = translate(
                      elseExpr, expected: thenSorted.sort)
            else { return nil }
            switch format {
            case .isabelle:
                return (
                    "(if \(conditionTerm) then \(thenSorted.term) "
                        + "else \(elseTerm))",
                    thenSorted.sort)
            case .zenon:
                // No if-then-else term in FOF; a Bool
                // conditional is the equivalent formula,
                // an integer one is outside the fragment.
                guard thenSorted.sort == .bool else {
                    return nil
                }
                return (
                    "((\(conditionTerm) => \(thenSorted.term)) & "
                        + "(~\(conditionTerm) => \(elseTerm)))",
                    .bool)
            }
        case .index(let base, let key), .tlaIndex(let base, let key):
            return dictionaryEntry(base: base, key: key)
        case .member(let base, let name):
            return memberTerm(base: base, name: name)
        case .functionCall(let name, let arguments):
            return functionCallTerm(
                name: name, arguments: arguments,
                expected: expected)
        case .quantified(let isUniversal, let binders, let body):
            return quantifiedTerm(
                isUniversal: isUniversal, binders: binders,
                body: body)
        case .letIn(let bindings, let body):
            var definitions: [String: Expr] = [:]
            for binding in bindings
            where binding.parameters.isEmpty
                && binding.operatorParameters.isEmpty {
                definitions[binding.name] = binding.value
            }
            guard definitions.count == bindings.count,
                  let substituted = substituting(
                      body,
                      replacementFreeNames: Set(
                          definitions.values.flatMap {
                              freeIdentifiers($0)
                          }),
                      replace: { definitions[$0] })
            else { return nil }
            return translateSorted(
                substituted, expected: expected)
        default:
            return nil
        }
    }

    private mutating func translateBinary(
        _ op: BinaryOperator, _ left: Expr, _ right: Expr
    ) -> (term: String, sort: BackendSort)? {
        switch op {
        case .and, .or, .implies, .iff:
            guard let leftTerm = translate(left, expected: .bool),
                  let rightTerm = translate(right, expected: .bool)
            else { return nil }
            let symbol: String
            switch (format, op) {
            case (.isabelle, .and): symbol = "\\<and>"
            case (.isabelle, .or): symbol = "\\<or>"
            case (.isabelle, .implies): symbol = "\\<longrightarrow>"
            case (.isabelle, .iff): symbol = "\\<longleftrightarrow>"
            case (.zenon, .and): symbol = "&"
            case (.zenon, .or): symbol = "|"
            case (.zenon, .implies): symbol = "=>"
            case (.zenon, .iff): symbol = "<=>"
            default: symbol = "&"
            }
            return ("(\(leftTerm) \(symbol) \(rightTerm))", .bool)
        case .less, .lessOrEqual, .greater, .greaterOrEqual:
            guard let leftTerm = translate(left, expected: .int),
                  let rightTerm = translate(right, expected: .int)
            else { return nil }
            switch format {
            case .isabelle:
                let symbol = switch op {
                case .less: "<"
                case .lessOrEqual: "\\<le>"
                case .greater: ">"
                default: "\\<ge>"
                }
                return ("(\(leftTerm) \(symbol) \(rightTerm))", .bool)
            case .zenon:
                switch op {
                case .less:
                    return ("lt(\(leftTerm), \(rightTerm))", .bool)
                case .lessOrEqual:
                    return ("le(\(leftTerm), \(rightTerm))", .bool)
                case .greater:
                    return ("lt(\(rightTerm), \(leftTerm))", .bool)
                default:
                    return ("le(\(rightTerm), \(leftTerm))", .bool)
                }
            }
        case .equal, .notEqual:
            guard let leftSorted = translateSorted(
                left, expected: nil),
                  let rightTerm = translate(
                      right, expected: leftSorted.sort)
            else { return nil }
            let equal = format == .zenon
                && leftSorted.sort == .bool
                ? "(\(leftSorted.term) <=> \(rightTerm))"
                : equality(leftSorted.term, rightTerm)
            return (
                op == .equal ? equal : negation(equal), .bool)
        case .add, .subtract, .multiply:
            guard let leftTerm = translate(left, expected: .int),
                  let rightTerm = translate(right, expected: .int)
            else { return nil }
            switch format {
            case .isabelle:
                let symbol = switch op {
                case .add: "+"
                case .subtract: "-"
                default: "*"
                }
                return ("(\(leftTerm) \(symbol) \(rightTerm))", .int)
            case .zenon:
                let function = switch op {
                case .add: "add"
                case .subtract: "sub"
                default: "mul"
                }
                return ("\(function)(\(leftTerm), \(rightTerm))", .int)
            }
        case .tlaDivide, .tlaRemainder:
            // TLA+ floors, which is Isabelle's div/mod.
            // Zenon's encoding has no division theory, so
            // it stays outside that fragment.
            guard format == .isabelle,
                  let leftTerm = translate(left, expected: .int),
                  let rightTerm = translate(right, expected: .int)
            else { return nil }
            let symbol = op == .tlaDivide ? "div" : "mod"
            return ("(\(leftTerm) \(symbol) \(rightTerm))", .int)
        case .power:
            guard case .literal(.int(let exponent)) = right.kind,
                  (1...8).contains(exponent),
                  let base = translate(left, expected: .int)
            else { return nil }
            var term = base
            for _ in 1..<exponent {
                term = format == .isabelle
                    ? "(\(term) * \(base))"
                    : "mul(\(term), \(base))"
            }
            return (term, .int)
        case .membership, .notMembership:
            guard let predicate = membershipTerm(
                element: left, domain: right)
            else { return nil }
            return (
                op == .membership
                    ? predicate : negation(predicate),
                .bool)
        default:
            return nil
        }
    }

    private mutating func intLiteral(_ value: Int) -> String {
        switch format {
        case .isabelle:
            return value < 0 ? "(\(value))" : "\(value)"
        case .zenon:
            if value.magnitude > 64 {
                // Numerals are successor chains in this
                // encoding; a large literal would blow up
                // the problem instead of proving anything.
                failure = "integer literal \(value) is too "
                    + "large for the Zenon numeral encoding"
                return "zero"
            }
            if value == 0 { return "zero" }
            if value == 1 { return "one" }
            if value > 1 {
                return "add(one, \(intLiteral(value - 1)))"
            }
            return "neg(\(intLiteral(-value)))"
        }
    }

    private func boolLiteral(_ value: Bool) -> String {
        switch format {
        case .isabelle: return value ? "True" : "False"
        case .zenon: return value ? "$true" : "$false"
        }
    }

    private func negation(_ term: String) -> String {
        format == .isabelle ? "(\\<not> \(term))" : "(~\(term))"
    }

    private func negated(_ term: String) -> String {
        format == .isabelle ? "(- \(term))" : "neg(\(term))"
    }

    private func equality(_ left: String, _ right: String) -> String {
        "(\(left) = \(right))"
    }

    /// `element \in domain` for Int/Nat/BOOLEAN/ranges
    /// and finite literal sets of integers/Bools.
    private mutating func membershipTerm(
        element: Expr, domain: Expr
    ) -> String? {
        switch domain.kind {
        case .identifier("Int"):
            return translate(element, expected: .int)
                .map { _ in boolLiteral(true) }
        case .identifier("Nat"):
            guard let term = translate(element, expected: .int)
            else { return nil }
            return format == .isabelle
                ? "(\(term) \\<ge> 0)"
                : "le(zero, \(term))"
        case .identifier("BOOLEAN"):
            return translate(element, expected: .bool)
                .map { _ in boolLiteral(true) }
        case .binary(.range, let low, let high):
            guard let elementTerm = translate(
                element, expected: .int),
                  let lowTerm = translate(low, expected: .int),
                  let highTerm = translate(high, expected: .int)
            else { return nil }
            if format == .isabelle {
                return "((\(elementTerm) \\<ge> \(lowTerm)) "
                    + "\\<and> (\(elementTerm) \\<le> \(highTerm)))"
            }
            return "(le(\(lowTerm), \(elementTerm)) & "
                + "le(\(elementTerm), \(highTerm)))"
        case .setLiteral(let elements):
            guard let elementSorted = translateSorted(
                element, expected: nil)
            else { return nil }
            var equalities: [String] = []
            for candidate in elements {
                guard let term = translate(
                    candidate, expected: elementSorted.sort)
                else { return nil }
                equalities.append(
                    equality(elementSorted.term, term))
            }
            if equalities.isEmpty { return boolLiteral(false) }
            let joiner = format == .isabelle ? " \\<or> " : " | "
            return "(" + equalities.joined(separator: joiner) + ")"
        default:
            if case .identifier(let name) = domain.kind,
               let constant = model.constantValues[name],
               case .set(let elements) = constant,
               elements.allSatisfy({
                   if case .int = $0 { return true }
                   if case .bool = $0 { return true }
                   return false
               }) {
                let literal = Expr(
                    .setLiteral(elements.map {
                        Expr(.literal($0), line: domain.line)
                    }),
                    line: domain.line)
                return membershipTerm(
                    element: element, domain: literal)
            }
            return nil
        }
    }

    /// An integer dictionary entry as an abstract
    /// integer variable, like the SMT backend.
    private mutating func dictionaryEntry(
        base: Expr, key: Expr
    ) -> (term: String, sort: BackendSort)? {
        let after: Bool
        let baseName: String
        switch base.kind {
        case .identifier(let name):
            baseName = name
            after = false
        case .prime(let inner):
            guard case .identifier(let name) = inner.kind
            else { return nil }
            baseName = name
            after = true
        default:
            return nil
        }
        guard case .dictionary(_, .int, _) =
            model.variableTypes[baseName]
        else { return nil }
        let keyName: String
        switch key.kind {
        case .literal(let value):
            keyName = "\(value)"
        case .memberAccess(_, let caseName):
            keyName = caseName
        case .identifier(let name):
            keyName = name
        default:
            return nil
        }
        guard let spelling = declareFree(
            "\(baseName)[\(keyName)]" + (after ? "'" : ""),
            sort: .int)
        else { return nil }
        return (spelling, .int)
    }

    private mutating func memberTerm(
        base: Expr, name: String
    ) -> (term: String, sort: BackendSort)? {
        guard name == "count" || name == "isEmpty" else {
            return nil
        }
        guard let length = lengthTerm(base) else { return nil }
        if name == "count" { return (length, .int) }
        return (equality(length, intLiteral(0)), .bool)
    }

    private mutating func lengthTerm(
        _ expression: Expr
    ) -> String? {
        switch expression.kind {
        case .identifier(let name):
            guard model.variables.contains(
                where: { $0.name == name })
            else {
                if let constant = model.constantValues[name] {
                    switch constant {
                    case .array(let elements):
                        return intLiteral(elements.count)
                    case .set(let elements):
                        return intLiteral(elements.count)
                    default:
                        return nil
                    }
                }
                return nil
            }
            let isNew = freeSorts["len@\(name)"] == nil
            guard let spelling = declareFree(
                "len@\(name)", sort: .int)
            else { return nil }
            if isNew {
                sideFacts.append(
                    format == .isabelle
                        ? "(\(spelling) \\<ge> 0)"
                        : "le(zero, \(spelling))")
            }
            return spelling
        case .prime(let inner):
            guard case .identifier(let name) = inner.kind,
                  model.variables.contains(
                      where: { $0.name == name })
            else { return nil }
            let isNew = freeSorts["len@\(name)'"] == nil
            guard let spelling = declareFree(
                "len@\(name)'", sort: .int)
            else { return nil }
            if isNew {
                sideFacts.append(
                    format == .isabelle
                        ? "(\(spelling) \\<ge> 0)"
                        : "le(zero, \(spelling))")
            }
            return spelling
        case .append(let base, _):
            guard let length = lengthTerm(base) else {
                return nil
            }
            return format == .isabelle
                ? "(\(length) + 1)"
                : "add(\(length), one)"
        case .arrayLiteral(let elements),
             .setLiteral(let elements):
            return intLiteral(elements.count)
        default:
            return nil
        }
    }

    private mutating func functionCallTerm(
        name: String, arguments: [CallArgument],
        expected: BackendSort?
    ) -> (term: String, sort: BackendSort)? {
        if arguments.count == 1,
           name == "Len" || name == "Cardinality",
           let length = lengthTerm(arguments[0].value) {
            return (length, .int)
        }
        // Any other call is an uninterpreted function of
        // the sort the context needs: abstracting a
        // definition the caller did not expand is sound
        // (a proof for every function is a proof for
        // this one), and a recursive operator reaches
        // the backend the same way.
        guard let expected else { return nil }
        var argumentTerms: [String] = []
        var argumentSorts: [BackendSort] = []
        for argument in arguments {
            guard let sorted = translateSorted(
                argument.value, expected: nil)
            else { return nil }
            argumentTerms.append(sorted.term)
            argumentSorts.append(sorted.sort)
        }
        if let existing = functionSignatures[name] {
            guard existing.arguments == argumentSorts,
                  existing.result == expected
            else {
                failure = "'\(name)' is read at two "
                    + "signatures"
                return nil
            }
        } else {
            functionSignatures[name] = (
                arguments: argumentSorts, result: expected)
            functions.append((
                name: name, arguments: argumentSorts,
                result: expected,
                spelling: spelling(for: name)))
        }
        let spelling = functions.first {
            $0.name == name
        }!.spelling
        if argumentTerms.isEmpty { return (spelling, expected) }
        return (
            "\(spelling)(\(argumentTerms.joined(separator: ", ")))",
            expected)
    }

    private mutating func quantifiedTerm(
        isUniversal: Bool, binders: [TLABinder], body: Expr
    ) -> (term: String, sort: BackendSort)? {
        guard !binders.isEmpty,
              binders.allSatisfy({ $0.tupleNames == nil })
        else { return nil }
        return quantifiedBinders(
            isUniversal: isUniversal,
            binders: ArraySlice(binders), body: body)
    }

    private mutating func quantifiedBinders(
        isUniversal: Bool, binders: ArraySlice<TLABinder>,
        body: Expr
    ) -> (term: String, sort: BackendSort)? {
        guard let binder = binders.first else {
            guard let term = translate(body, expected: .bool)
            else { return nil }
            return (term, .bool)
        }
        let rest = binders.dropFirst()
        // Finite literal domain: expand per element.
        // BOOLEAN expands too in the Zenon encoding:
        // FOF is single-sorted, so a Bool binder cannot
        // be a first-order variable.
        let booleanElements: [(term: String, sort: BackendSort)]? =
            format == .zenon
            && binder.domain.kind == .identifier("BOOLEAN")
            ? [(boolLiteral(true), .bool),
               (boolLiteral(false), .bool)]
            : nil
        if let elements = booleanElements
            ?? finiteDomainElements(binder.domain) {
            guard elements.count <= 64 else { return nil }
            var terms: [String] = []
            for element in elements {
                let saved = bound[binder.name]
                bound[binder.name] = element
                let translated = quantifiedBinders(
                    isUniversal: isUniversal, binders: rest,
                    body: body)
                bound[binder.name] = saved
                guard let translated else { return nil }
                terms.append(translated.term)
            }
            if terms.isEmpty {
                return (boolLiteral(isUniversal), .bool)
            }
            let joiner = format == .isabelle
                ? (isUniversal ? " \\<and> " : " \\<or> ")
                : (isUniversal ? " & " : " | ")
            return (
                "(" + terms.joined(separator: joiner) + ")",
                .bool)
        }
        let sort: BackendSort
        var restriction: ((String) -> String)?
        switch binder.domain.kind {
        case .identifier("Int"), .identifier("Any"):
            sort = .int
        case .identifier("Nat"):
            sort = .int
            restriction = { [format] variable in
                format == .isabelle
                    ? "(\(variable) \\<ge> 0)"
                    : "le(zero, \(variable))"
            }
        case .identifier("BOOLEAN"):
            sort = .bool
        case .binary(.range, let low, let high):
            sort = .int
            guard let lowTerm = translate(low, expected: .int),
                  let highTerm = translate(high, expected: .int)
            else { return nil }
            restriction = { [format] variable in
                format == .isabelle
                    ? "((\(variable) \\<ge> \(lowTerm)) "
                        + "\\<and> (\(variable) \\<le> \(highTerm)))"
                    : "(le(\(lowTerm), \(variable)) & "
                        + "le(\(variable), \(highTerm)))"
            }
        default:
            return nil
        }
        let variable = spelling(for: binder.name, bound: true)
        let saved = bound[binder.name]
        bound[binder.name] = (variable, sort)
        let inner = quantifiedBinders(
            isUniversal: isUniversal, binders: rest, body: body)
        bound[binder.name] = saved
        guard let inner else { return nil }
        var quantifiedBody = inner.term
        if let restriction {
            let restrictionTerm = restriction(variable)
            if format == .isabelle {
                quantifiedBody = isUniversal
                    ? "(\(restrictionTerm) "
                        + "\\<longrightarrow> \(quantifiedBody))"
                    : "(\(restrictionTerm) "
                        + "\\<and> \(quantifiedBody))"
            } else {
                quantifiedBody = isUniversal
                    ? "(\(restrictionTerm) => \(quantifiedBody))"
                    : "(\(restrictionTerm) & \(quantifiedBody))"
            }
        }
        switch format {
        case .isabelle:
            let quantifier = isUniversal
                ? "\\<forall>" : "\\<exists>"
            let type = sort == .int ? "int" : "bool"
            return (
                "(\(quantifier) \(variable) :: \(type). "
                    + "\(quantifiedBody))",
                .bool)
        case .zenon:
            let quantifier = isUniversal ? "!" : "?"
            return (
                "(\(quantifier) [\(variable)]: "
                    + "\(quantifiedBody))",
                .bool)
        }
    }

    private mutating func finiteDomainElements(
        _ domain: Expr
    ) -> [(term: String, sort: BackendSort)]? {
        let values: [Value]
        switch domain.kind {
        case .setLiteral(let elements):
            var collected: [Value] = []
            for element in elements {
                guard case .literal(let value) = element.kind
                else { return nil }
                collected.append(value)
            }
            values = collected
        case .identifier(let name):
            guard let constant = model.constantValues[name],
                  case .set(let elements) = constant
            else { return nil }
            values = elements
        default:
            return nil
        }
        var terms: [(String, BackendSort)] = []
        for value in values {
            switch value {
            case .int(let intValue):
                terms.append((intLiteral(intValue), .int))
            case .bool(let boolValue):
                terms.append((boolLiteral(boolValue), .bool))
            default:
                return nil
            }
        }
        return terms
    }
}

// MARK: - LS4 translation

/// A propositional temporal formula over atoms for the
/// state predicates, the LS4 translator's intermediate
/// form. `next` is the primed reading of a state
/// predicate; everything below the boolean/temporal
/// structure is an atom.
private indirect enum LS4Formula {
    case literal(Bool)
    case atom(key: String, expr: Expr)
    case not(LS4Formula)
    case and(LS4Formula, LS4Formula)
    case or(LS4Formula, LS4Formula)
    case implies(LS4Formula, LS4Formula)
    case iff(LS4Formula, LS4Formula)
    case always(LS4Formula)
    case eventually(LS4Formula)
    case next(LS4Formula)

    /// A structural key, for Tseitin sharing: the same
    /// subformula gets the same definition atom.
    var key: String {
        switch self {
        case .literal(let value):
            return value ? "true" : "false"
        case .atom(let key, _):
            return "atom(\(key))"
        case .not(let inner):
            return "not(\(inner.key))"
        case .and(let left, let right):
            return "and(\(left.key),\(right.key))"
        case .or(let left, let right):
            return "or(\(left.key),\(right.key))"
        case .implies(let left, let right):
            return "implies(\(left.key),\(right.key))"
        case .iff(let left, let right):
            return "iff(\(left.key),\(right.key))"
        case .always(let inner):
            return "always(\(inner.key))"
        case .eventually(let inner):
            return "eventually(\(inner.key))"
        case .next(let inner):
            return "next(\(inner.key))"
        }
    }
}

/// One TRP literal: an atom, possibly negated, possibly
/// under `next(...)` (a step clause) or `sometime(...)`
/// (an eventuality clause).
private struct LS4Literal: Equatable, Hashable {
    enum Modifier: Equatable, Hashable {
        case none, next, sometime
    }
    let atom: String
    let positive: Bool
    let modifier: Modifier

    var negated: LS4Literal {
        LS4Literal(
            atom: atom, positive: !positive,
            modifier: modifier)
    }

    var rendered: String {
        let core = positive ? atom : "not(\(atom))"
        switch modifier {
        case .none: return core
        case .next: return "next(\(core))"
        case .sometime: return "sometime(\(core))"
        }
    }
}

/// Translates a temporal obligation to LS4's TRP clause
/// form: the negated obligation (initial facts, always
/// facts, and the negated goal) in separated normal
/// form. Boolean/temporal structure is translated;
/// state predicates below it are atoms identified by
/// syntactic shape, which only weakens the negated
/// obligation, so LS4's UNSAT still proves the goal and
/// its SAT proves nothing. A goal that cannot be read
/// this way at all (a trap, a lambda) is never sent.
private struct LS4Translator {
    let model: AnalyzedModel
    let operators: [String: AnalyzedOperator]
    private(set) var failure: String?
    private var atomNames: [String: String] = [:]
    private var atomExprs: [String: Expr] = [:]
    private var unchangedAtoms:
        [(atom: String, covered: Set<String>)] = []
    private var definitions: [String: LS4Literal] = [:]
    private var initialClauses: [[LS4Literal]] = []
    private var universalClauses: [[LS4Literal]] = []
    private var counter = 0

    init(
        model: AnalyzedModel,
        operators: [String: AnalyzedOperator]
    ) {
        self.model = model
        self.operators = operators
    }

    mutating func problem(
        goal: Expr, initialFacts: [Expr],
        alwaysFacts: [Expr]
    ) -> String? {
        guard let goalFormula = translate(goal),
              failure == nil
        else {
            if failure == nil {
                failure = "the goal is outside the "
                    + "translatable fragment (propositional "
                    + "temporal structure over state "
                    + "predicates)"
            }
            return nil
        }
        for fact in initialFacts {
            guard let formula = translate(fact),
                  failure == nil
            else { return nil }
            assertInitial(formula)
        }
        for fact in alwaysFacts {
            guard let formula = translate(fact),
                  failure == nil
            else { return nil }
            assertAlways(formula)
        }
        assertInitial(.not(goalFormula))
        addUnchangedRelations()
        guard failure == nil else { return nil }
        let clauses = initialClauses.map {
            "or([\(render($0))])"
        } + universalClauses.map {
            "always(or([\(render($0))]))"
        }
        return "and([\n"
            + clauses.joined(separator: ",\n")
            + "\n]).\n"
    }

    private func render(_ clause: [LS4Literal]) -> String {
        clause.map(\.rendered).joined(separator: ", ")
    }

    // MARK: Atoms and clauses

    private mutating func freshAtom() -> String {
        counter += 1
        return "a\(counter)"
    }

    private mutating func atom(
        for expr: Expr
    ) -> LS4Formula {
        let key = Self.structuralKey(expr)
        if atomNames[key] == nil {
            atomNames[key] = freshAtom()
            atomExprs[key] = expr
        }
        return .atom(key: key, expr: expr)
    }

    private mutating func addUniversal(
        _ clause: [LS4Literal]
    ) {
        var seen: Set<LS4Literal> = []
        var literals: [LS4Literal] = []
        for literal in clause where seen.insert(literal).inserted {
            literals.append(literal)
        }
        // A tautology constrains nothing.
        for literal in literals
        where literal.modifier == .none
            && literals.contains(literal.negated) {
            return
        }
        if universalClauses.count > 20_000 {
            failure = "the obligation translates to more "
                + "than 20000 clauses"
            return
        }
        universalClauses.append(literals)
    }

    private mutating func assertInitial(
        _ formula: LS4Formula
    ) {
        initialClauses.append([literalize(formula)])
    }

    private mutating func assertAlways(
        _ formula: LS4Formula
    ) {
        addUniversal([literalize(formula)])
    }

    /// The literal standing for a formula, adding the
    /// Tseitin definition clauses (universal) for a
    /// compound one. The definitions are equivalences,
    /// so they hold in every model of the original
    /// obligation under the atom assignment that reads
    /// each definition atom as its subformula's truth.
    private mutating func literalize(
        _ formula: LS4Formula
    ) -> LS4Literal {
        switch formula {
        case .atom(let key, _):
            return LS4Literal(
                atom: atomNames[key]!, positive: true,
                modifier: .none)
        case .not(let inner):
            return literalize(inner).negated
        case .literal(let value):
            let name = freshAtom()
            addUniversal([LS4Literal(
                atom: name, positive: value, modifier: .none)])
            return LS4Literal(
                atom: name, positive: true, modifier: .none)
        default:
            break
        }
        if let existing = definitions[formula.key] {
            return existing
        }
        let name = freshAtom()
        let literal = LS4Literal(
            atom: name, positive: true, modifier: .none)
        definitions[formula.key] = literal
        let notLiteral = literal.negated
        switch formula {
        case .and(let left, let right):
            let l = literalize(left)
            let r = literalize(right)
            addUniversal([notLiteral, l])
            addUniversal([notLiteral, r])
            addUniversal([literal, l.negated, r.negated])
        case .or(let left, let right):
            let l = literalize(left)
            let r = literalize(right)
            addUniversal([notLiteral, l, r])
            addUniversal([literal, l.negated])
            addUniversal([literal, r.negated])
        case .implies(let left, let right):
            let l = literalize(left)
            let r = literalize(right)
            addUniversal([notLiteral, l.negated, r])
            addUniversal([literal, l])
            addUniversal([literal, r.negated])
        case .iff(let left, let right):
            let l = literalize(left)
            let r = literalize(right)
            addUniversal([notLiteral, l.negated, r])
            addUniversal([notLiteral, l, r.negated])
            addUniversal([literal, l.negated, r.negated])
            addUniversal([literal, l, r])
        case .always(let inner):
            // p <-> []a: p persists and implies a; where
            // p fails, a fails sometime.
            let a = literalize(inner)
            addUniversal([notLiteral, a])
            addUniversal([notLiteral, LS4Literal(
                atom: name, positive: true, modifier: .next)])
            addUniversal([literal, LS4Literal(
                atom: a.atom, positive: !a.positive,
                modifier: .sometime)])
        case .eventually(let inner):
            // p <-> <>a: p implies a sometime; a implies
            // p, and p propagates backwards.
            let a = literalize(inner)
            addUniversal([notLiteral, LS4Literal(
                atom: a.atom, positive: a.positive,
                modifier: .sometime)])
            addUniversal([a.negated, literal])
            addUniversal([literal, LS4Literal(
                atom: name, positive: false, modifier: .next)])
        case .next(let inner):
            let a = literalize(inner)
            addUniversal([notLiteral, LS4Literal(
                atom: a.atom, positive: a.positive,
                modifier: .next)])
            addUniversal([literal, LS4Literal(
                atom: a.atom, positive: !a.positive,
                modifier: .next)])
        case .literal, .atom, .not:
            break
        }
        return literal
    }

    /// `UNCHANGED e` preserves every state predicate
    /// reading only variables `e` covers: without this,
    /// `Inv /\ UNCHANGED vars => Inv'` is invisible to
    /// the propositional abstraction.
    private mutating func addUnchangedRelations() {
        for unchanged in unchangedAtoms {
            for (key, expr) in atomExprs {
                guard let name = atomNames[key],
                      name != unchanged.atom,
                      !expr.containsPrime,
                      !Self.mentionsTemporal(expr),
                      freeIdentifiers(expr)
                        .isSubset(of: unchanged.covered)
                else { continue }
                let u = LS4Literal(
                    atom: unchanged.atom, positive: false,
                    modifier: .none)
                let q = LS4Literal(
                    atom: name, positive: true, modifier: .none)
                addUniversal([u, q.negated, LS4Literal(
                    atom: name, positive: true,
                    modifier: .next)])
                addUniversal([u, q, LS4Literal(
                    atom: name, positive: false,
                    modifier: .next)])
            }
        }
    }

    // MARK: Expression translation

    private static func mentionsTemporal(
        _ expr: Expr
    ) -> Bool {
        switch expr.kind {
        case .always, .eventually, .leadsTo, .fairness:
            return true
        case .actionBox(_, _, let isAlways):
            return isAlways
        default:
            return expressionChildren(of: expr)
                .contains { mentionsTemporal($0) }
        }
    }

    /// Whether an expression reads as a boolean formula
    /// whose structure is worth translating, rather than
    /// an atom: connectives, comparisons, temporal
    /// forms, and Bool variables/constants.
    private func isBooleanShaped(_ expr: Expr) -> Bool {
        switch expr.kind {
        case .literal(.bool), .unary(.not, _),
             .always, .eventually, .leadsTo, .fairness,
             .actionBox, .actionDiamond, .enabled,
             .unchanged, .quantified:
            return true
        case .binary(let op, _, _):
            switch op {
            case .and, .or, .implies, .iff, .less,
                 .lessOrEqual, .greater, .greaterOrEqual,
                 .membership, .notMembership, .subsetEq:
                return true
            default:
                return false
            }
        case .identifier(let name):
            if model.variableTypes[name] == .bool {
                return true
            }
            if case .bool = model.constantValues[name] {
                return true
            }
            return operators[name] != nil
        case .conditional(_, let thenExpr, let elseExpr):
            return isBooleanShaped(thenExpr)
                && isBooleanShaped(elseExpr)
        case .label(_, let body), .prime(let body):
            return isBooleanShaped(body)
        default:
            return false
        }
    }

    private mutating func translate(
        _ expr: Expr, depth: Int = 0
    ) -> LS4Formula? {
        guard depth < 64 else {
            failure = "the obligation is nested too deeply"
            return nil
        }
        // Unfold usable definitions wherever they stand,
        // including under temporal operators, where the
        // shared expansion does not reach. Hidden
        // definitions are absent from `operators` and
        // stay folded atoms.
        switch expr.kind {
        case .identifier(let name), .functionCall(let name, _):
            if operators[name] != nil {
                let expanded = expandOperators(
                    expr, operators: operators)
                if expanded.kind != expr.kind {
                    return translate(expanded, depth: depth + 1)
                }
            }
        default:
            break
        }
        switch expr.kind {
        case .literal(.bool(let value)):
            return .literal(value)
        case .unary(.not, let inner):
            guard let formula = translate(
                inner, depth: depth + 1)
            else { return nil }
            return .not(formula)
        case .binary(.and, let left, let right):
            return binary(left, right, depth) {
                .and($0, $1)
            }
        case .binary(.or, let left, let right):
            return binary(left, right, depth) {
                .or($0, $1)
            }
        case .binary(.implies, let left, let right):
            return binary(left, right, depth) {
                .implies($0, $1)
            }
        case .binary(.iff, let left, let right):
            return binary(left, right, depth) {
                .iff($0, $1)
            }
        case .binary(.equal, let left, let right)
            where isBooleanShaped(left)
                && isBooleanShaped(right):
            return binary(left, right, depth) {
                .iff($0, $1)
            }
        case .binary(.notEqual, let left, let right)
            where isBooleanShaped(left)
                && isBooleanShaped(right):
            return binary(left, right, depth) {
                .not(.iff($0, $1))
            }
        case .conditional(let condition, let thenExpr, let elseExpr)
            where isBooleanShaped(thenExpr)
                && isBooleanShaped(elseExpr):
            guard let c = translate(condition, depth: depth + 1),
                  let t = translate(thenExpr, depth: depth + 1),
                  let e = translate(elseExpr, depth: depth + 1)
            else { return nil }
            return .or(.and(c, t), .and(.not(c), e))
        case .always(let inner):
            guard let formula = translate(
                inner, depth: depth + 1)
            else { return nil }
            return .always(formula)
        case .eventually(let inner):
            guard let formula = translate(
                inner, depth: depth + 1)
            else { return nil }
            return .eventually(formula)
        case .leadsTo(let left, let right):
            return binary(left, right, depth) {
                .always(.implies($0, .eventually($1)))
            }
        case .actionBox(let body, let subscriptExpr, let isAlways):
            guard let action = translate(body, depth: depth + 1),
                  let unchanged = unchangedFormula(
                      subscriptExpr, depth: depth + 1)
            else { return nil }
            let box = LS4Formula.or(action, unchanged)
            return isAlways ? .always(box) : box
        case .actionDiamond(let body, let subscriptExpr):
            return diamondFormula(
                body: body, subscriptExpr: subscriptExpr,
                depth: depth)
        case .fairness(let isStrong, let subscriptExpr, let action):
            guard let diamond = diamondFormula(
                body: action, subscriptExpr: subscriptExpr,
                depth: depth)
            else { return nil }
            let enabled = atom(for: Expr(
                .enabled(Expr(
                    .actionDiamond(
                        body: action,
                        subscript: subscriptExpr),
                    line: expr.line)),
                line: expr.line))
            let antecedent: LS4Formula = isStrong
                ? .always(.eventually(enabled))
                : .eventually(.always(enabled))
            return .implies(
                antecedent, .always(.eventually(diamond)))
        case .prime(let inner):
            guard !Self.mentionsTemporal(inner) else {
                failure = "a primed temporal formula is "
                    + "outside the translatable fragment"
                return nil
            }
            guard let formula = translate(
                inner, depth: depth + 1)
            else { return nil }
            return .next(formula)
        case .unchanged(let inner):
            return unchangedFormula(inner, depth: depth)
        case .label(_, let body):
            return translate(body, depth: depth + 1)
        case .quantified(let isUniversal, let binders, let body):
            if let expanded = expandQuantified(
                isUniversal: isUniversal, binders: binders,
                body: body, depth: depth) {
                return expanded
            }
            return atom(for: expr)
        case .letIn(let bindings, let body):
            var definitions: [String: Expr] = [:]
            for binding in bindings
            where binding.parameters.isEmpty
                && binding.operatorParameters.isEmpty {
                definitions[binding.name] = binding.value
            }
            if definitions.count == bindings.count,
               let substituted = substituting(
                   body,
                   replacementFreeNames: Set(
                       definitions.values.flatMap {
                           freeIdentifiers($0)
                       }),
                   replace: { definitions[$0] }) {
                return translate(substituted, depth: depth + 1)
            }
            return atom(for: expr)
        case .trap, .lambda:
            failure = "the goal contains a trap or lambda, "
                + "which has no propositional reading"
            return nil
        default:
            return atom(for: expr)
        }
    }

    private mutating func binary(
        _ left: Expr, _ right: Expr, _ depth: Int,
        _ combine: (LS4Formula, LS4Formula) -> LS4Formula
    ) -> LS4Formula? {
        guard let l = translate(left, depth: depth + 1),
              let r = translate(right, depth: depth + 1)
        else { return nil }
        return combine(l, r)
    }

    private mutating func diamondFormula(
        body: Expr, subscriptExpr: Expr, depth: Int
    ) -> LS4Formula? {
        guard let action = translate(body, depth: depth + 1),
              let unchanged = unchangedFormula(
                  subscriptExpr, depth: depth + 1)
        else { return nil }
        return .and(action, .not(unchanged))
    }

    /// `UNCHANGED e`: a tuple subscript decomposes into
    /// its components; anything else is an atom recording
    /// the variables it covers, for the preservation
    /// relations.
    private mutating func unchangedFormula(
        _ subscriptExpr: Expr, depth: Int
    ) -> LS4Formula? {
        let expanded = expandOperators(
            subscriptExpr, operators: operators)
        if case .arrayLiteral(let elements) = expanded.kind,
           elements.count > 1 {
            var formula: LS4Formula?
            for element in elements {
                guard let part = unchangedFormula(
                    element, depth: depth + 1)
                else { return nil }
                formula = formula.map { .and($0, part) } ?? part
            }
            return formula
        }
        let expr = Expr(
            .unchanged(expanded), line: subscriptExpr.line)
        let formula = atom(for: expr)
        if case .atom(let key, _) = formula,
           let name = atomNames[key],
           !unchangedAtoms.contains(where: {
               $0.atom == name
           }) {
            let variableNames = Set(model.variables.map(\.name))
            unchangedAtoms.append((
                atom: name,
                covered: freeIdentifiers(expanded)
                    .intersection(variableNames)))
        }
        return formula
    }

    /// A quantified formula over a finite literal domain
    /// expands to its instances; anything else stays an
    /// atom (the caller falls back), which only weakens
    /// the negated obligation.
    private mutating func expandQuantified(
        isUniversal: Bool, binders: [TLABinder],
        body: Expr, depth: Int
    ) -> LS4Formula? {
        guard let binder = binders.first,
              binder.tupleNames == nil,
              let values = finiteDomainValues(binder.domain),
              values.count <= 64
        else { return nil }
        var formulas: [LS4Formula] = []
        for value in values {
            let replacement = Expr(
                .literal(value), line: body.line)
            guard let substituted = substituting(
                body, replacementFreeNames: [],
                replace: {
                    $0 == binder.name ? replacement : nil
                })
            else { return nil }
            let instance: Expr
            if binders.count > 1 {
                instance = Expr(
                    .quantified(
                        isUniversal: isUniversal,
                        binders: Array(binders.dropFirst()),
                        body: substituted),
                    line: body.line)
            } else {
                instance = substituted
            }
            guard let formula = translate(
                instance, depth: depth + 1)
            else { return nil }
            formulas.append(formula)
        }
        if formulas.isEmpty {
            return .literal(isUniversal)
        }
        return formulas.dropFirst().reduce(formulas[0]) {
            isUniversal ? .and($0, $1) : .or($0, $1)
        }
    }

    private func finiteDomainValues(
        _ domain: Expr
    ) -> [Value]? {
        switch domain.kind {
        case .setLiteral(let elements):
            var values: [Value] = []
            for element in elements {
                guard case .literal(let value) = element.kind
                else { return nil }
                values.append(value)
            }
            return values
        case .identifier("BOOLEAN"):
            return [.bool(true), .bool(false)]
        case .identifier(let name):
            if let constant = model.constantValues[name],
               case .set(let elements) = constant {
                return elements
            }
            return nil
        case .binary(.range, let low, let high):
            guard case .literal(.int(let lowValue)) = low.kind,
                  case .literal(.int(let highValue)) = high.kind,
                  highValue - lowValue < 64,
                  lowValue <= highValue
            else { return nil }
            return (lowValue...highValue).map { .int($0) }
        default:
            return nil
        }
    }

    /// A structural key for an expression, ignoring line
    /// and column: the same state predicate written on
    /// two proof lines is the same atom, and a differently
    /// written one (`x = 1` vs `1 = x`) is a different
    /// atom, as in TLAPM's PTL encoding.
    private static func structuralKey(_ expr: Expr) -> String {
        var key = ""
        appendKey(expr, into: &key)
        return key
    }

    private static func appendKey(
        _ expr: Expr, into key: inout String
    ) {
        appendValueKey(expr.kind, into: &key)
    }

    private static func appendValueKey(
        _ value: Any, into key: inout String
    ) {
        if let expr = value as? Expr {
            appendKey(expr, into: &key)
            return
        }
        let mirror = Mirror(reflecting: value)
        let typeName = String(describing: mirror.subjectType)
        if mirror.children.isEmpty {
            key += "\(typeName):\(value);"
            return
        }
        key += "\(typeName)("
        for child in mirror.children {
            if let label = child.label {
                if label == "line" || label == "column"
                    || label == "nameID" || label == "nameBloom" {
                    continue
                }
                key += "\(label)="
            }
            appendValueKey(child.value, into: &key)
        }
        key += ");"
    }
}
