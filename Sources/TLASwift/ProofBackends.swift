#if !os(WASI)
import Foundation
#endif

/// External Isabelle and Zenon proof backends for
/// `BY Isabelle` / `BY Isa("blast")` / `BY Zenon` proof
/// steps, under the same soundness contract as the SMT
/// backend (SMTBackend.swift):
///
/// - the obligation (the context/cited facts plus the
///   goal) is translated to the backend's input format --
///   an Isabelle/HOL theory, or a TPTP first-order problem
///   for Zenon -- and handed to the external process;
/// - only the backend's success response proves the
///   obligation (Isabelle exits 0 building the theory
///   session; Zenon prints `PROOF-FOUND`);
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
/// are outside the fragment (that is PTL/LS4 territory,
/// still unimplemented). This is deliberately not
/// TLAPM's Isabelle/TLA+ object logic or its extended
/// Zenon: the obligation is encoded directly in
/// Isabelle/HOL and in first-order logic with ordered
/// -ring axioms for the arithmetic symbols, so set
/// theory beyond the fragment above stays unproven.
///
/// No backend is bundled. Install Isabelle or Zenon and
/// either pass the executable path, set `$TLA_ISABELLE`
/// / `$TLA_ZENON`, or put `isabelle` / `zenon` on `PATH`
/// for discovery. A `BY Isabelle` / `BY Zenon` step
/// requests the backend explicitly and discovers an
/// executable when no option was given.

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

    var displayName: String {
        switch self {
        case .isabelle: return "Isabelle"
        case .zenon: return "Zenon"
        }
    }

    /// Parses a BY fact name as a backend request, or nil
    /// when it names something else.
    static func parse(_ factName: String) -> RequestedProofBackend? {
        let name = String(factName.prefix(while: { $0 != "(" }))
        switch name {
        case "Zenon":
            return .zenon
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
    "clarsimp", "arith", "linarith", "presburger",
    "metis", "meson", "blast+", "auto+",
]

/// Attempts one obligation (facts plus goal, definitions
/// already expanded by the caller) with a requested
/// backend.
func proofBackendAttempt(
    _ backend: RequestedProofBackend,
    goal: Expr,
    facts: [Expr],
    model: AnalyzedModel,
    extraIntegerNames: Set<String>,
    isabelle: IsabelleBackendOptions?,
    zenon: ZenonBackendOptions?
) -> ProofBackendOutcome {
    #if os(WASI)
    return .unproven(
        reason: "BY \(backend.displayName): the "
            + "\(backend.displayName) backend is unavailable "
            + "in the Wasm build (no process can be spawned); "
            + "the obligation stays unproven")
    #else
    switch backend {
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
        theory += "  by \(tactic)\n\nend\n"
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
