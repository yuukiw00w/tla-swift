import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Forty-seventh slice: strong fairness in temporal proof
// (SF1) and user-supplied variants. SF1 discharges
// `R ~> S` under SF(A) when every step preserves `R` until
// `S` (or does not increase a variant), an `A` step reaches
// `S` (or decreases the variant), and `R /\ ~S` leads to
// `ENABLED <<A>> \/ S` -- so while `S` never holds, `A` is
// enabled infinitely often and strong fairness forces it.
// Weak fairness cannot do this: an action that keeps being
// switched off may never run. A user variant (`@variant`
// tag, API argument, DSL term, `@Variant` macro) is tried
// before the automatic candidates, for rankings no single
// variable or computed property spells.

private let strongFlap = """
    enum Server { case up, down }
    var server: Server = .up
    var isSent = false
    /// @fair
    func flap() {
        server = server == .up ? .down : .up
    }
    /// @strongFair
    func send() {
        guard server == .up && !isSent else { return }
        isSent = true
    }
    /// @eventually
    func delivers() -> Bool { isSent }
    """

@Test func strongFairFlapIsProvedBySF1() throws {
    let results = try proveTemporal(
        source: strongFlap, moduleName: "Flap")
    #expect(results.count == 1)
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected SF1 proof, got \(String(describing: results.first?.status))")
        return
    }
    // The obligation proof, not finite exhaustion.
    #expect(method.contains("SF1"))
    #expect(method.contains("send"))
}

@Test func weakFairFlapIsNotProvedBySF1() throws {
    // The same model with only weak fairness on send:
    // flapping forever without sending is a fair run, so
    // the property is refuted, never proved.
    let weak = strongFlap.replacingOccurrences(
        of: "@strongFair", with: "@fair")
    let results = try proveTemporal(source: weak, moduleName: "Flap")
    #expect(results.count == 1)
    #expect(results.first?.isProved == false)
    if case .refuted = results.first?.status {} else {
        Issue.record(
            "expected refutation, got \(String(describing: results.first?.status))")
    }
}

@Test func strongFairTheoremNeedsStrongFairnessAssumed() throws {
    // A THEOREM whose antecedent assumes only WF(send) must
    // not borrow the SF1 proof: the antecedent has to assume
    // the strong fairness the proof relies on.
    let module = """
        ---- MODULE FlapTheorem ----
        VARIABLE server, isSent
        Init == server = "up" /\\ isSent = FALSE
        Flap == server' = (IF server = "up" THEN "down" ELSE "up")
                /\\ UNCHANGED isSent
        Send == server = "up" /\\ ~isSent /\\ isSent' = TRUE
                /\\ UNCHANGED server
        Next == Flap \\/ Send
        vars == <<server, isSent>>
        Spec == Init /\\ [][Next]_vars
                /\\ WF_vars(Flap) /\\ SF_vars(Send)
        WeakSpec == Init /\\ [][Next]_vars
                /\\ WF_vars(Flap) /\\ WF_vars(Send)
        THEOREM Strong == Spec => <>(isSent = TRUE)
        THEOREM Weak == WeakSpec => <>(isSent = TRUE)
        ====
        """
    let results = try proveTheoremsTLA(source: module)
    #expect(results.count == 2)
    let strong = results.first { $0.name == "Strong" }
    #expect(strong?.isProved == true, "\(String(describing: strong?.obligations))")
    let weak = results.first { $0.name == "Weak" }
    #expect(weak?.isProved == false)
}

// A transfer counter: draining b leaves a put, and
// refilling b from a raises b, so no single variable (or
// equality indicator) is a variant, and no chain through
// the candidate predicates repairs that. The weighted
// sum 3a + b decreases on every step, but the automatic
// candidates cannot spell it: only a user-supplied
// variant proves this by obligations. Without one the
// finite graph still proves it, labelled as exhaustion.
private let twoCounters = """
    var a = 3
    var b = 0
    /// @fair
    func drain() {
        if b > 0 {
            b -= 1
        } else if a > 0 {
            a -= 1
            b += 2
        }
    }
    func nonNegative() -> Bool { a >= 0 && b >= 0 }
    /// @eventually
    func drained() -> Bool { a == 0 && b == 0 }
    """

@Test func userVariantTagProvesWhatCandidatesCannot() throws {
    let tagged = twoCounters.replacingOccurrences(
        of: "/// @eventually",
        with: "/// @eventually\n/// @variant 3 * a + b")
    let results = try proveTemporal(
        source: tagged, moduleName: "TwoCounters")
    #expect(results.count == 1)
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected variant proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("user variant"))
    #expect(method.contains("3 * a + b"))
}

@Test func withoutUserVariantOnlyExhaustionProves() throws {
    let results = try proveTemporal(
        source: twoCounters, moduleName: "TwoCounters")
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected exhaustion proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("exhaustive finite graph"))
}

@Test func apiVariantOverridesCandidates() throws {
    let results = try proveTemporal(
        source: twoCounters, moduleName: "TwoCounters",
        variant: "3 * a + b")
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected variant proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("user variant"))
}

@Test func apiVariantRejectsNonIntegerAndUnknownNames() throws {
    #expect(throws: TLAError.self) {
        try proveTemporal(
            source: twoCounters, moduleName: "TwoCounters",
            variant: "a == 0")
    }
    #expect(throws: TLAError.self) {
        try proveTemporal(
            source: twoCounters, moduleName: "TwoCounters",
            variant: "missing + 1")
    }
}

@Test func variantTagWithoutTemporalTagIsAnError() throws {
    let source = """
        var count = 1
        /// @variant count
        func small() -> Bool { count < 3 }
        """
    #expect(throws: TLAError.self) {
        try proveTemporal(source: source, moduleName: "Bad")
    }
    #expect(throws: TLAError.self) {
        try compile(source: source, moduleName: "Bad")
    }
}

@Test func dslVariantAndTemporalProofEntry() throws {
    let model = TLAModel {
        let a = Var("a", initial: 3)
        let b = Var("b", initial: 0)
        Action("drain", fairness: .weak) {
            If(b > 0) {
                Assign(b, b - 1)
            } else: {
                If(a > 0) {
                    Assign(a, a - 1)
                    Assign(b, b + 2)
                }
            }
        }
        Invariant("nonNegative", a >= 0 && b >= 0)
        Eventually(
            "drained", a == 0 && b == 0,
            variant: Term(3) * a.term + b.term)
    }
    let results = try proveTemporal(model, moduleName: "TwoCounters")
    #expect(results.count == 1)
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected variant proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("user variant"))
}

@Model
private struct MacroTwoCounters {
    var a = 3
    var b = 0

    @Fair
    mutating func drain() {
        if b > 0 {
            b -= 1
        } else if a > 0 {
            a -= 1
            b += 2
        }
    }

    func nonNegative() -> Bool { a >= 0 && b >= 0 }

    @Eventually
    @Variant("3 * a + b")
    func drained() -> Bool { a == 0 && b == 0 }
}

@Test func macroVariantAndTemporalProofEntry() throws {
    let results = try proveTemporal(
        MacroTwoCounters.tlaModel, moduleName: "TwoCounters")
    #expect(results.count == 1)
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected variant proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("user variant"))
}

@ModelEnum
private enum MacroServer { case up, down }

@Model
private struct MacroFlap {
    var server: MacroServer = .up
    var isSent = false

    @Fair
    mutating func flap() {
        if server == .up {
            server = .down
        } else {
            server = .up
        }
    }

    @StrongFair
    mutating func send() {
        guard server == .up && !isSent else { return }
        isSent = true
    }

    @Eventually
    func delivers() -> Bool { isSent }
}

@Test func macroStrongFairFlapIsProvedBySF1() throws {
    let results = try proveTemporal(
        MacroFlap.tlaModel, moduleName: "Flap")
    #expect(results.count == 1)
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected SF1 proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("SF1"))
}
