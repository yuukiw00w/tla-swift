import Foundation
import Testing
@testable import TLASwift

// Fifty-second slice: early termination of refuted proof
// obligations. The temporal search only ever asks whether
// an obligation proved, so once a branch, alternative, or
// action leaves it undecided, the remaining search --
// which could only upgrade unproven to refuted -- is
// skipped (`provedOnly`). An edge whose preservation step
// is refuted also refutes every variant's non-increasing
// step with the same witness, and an SF1 edge whose
// enabledness premise already failed cannot be discharged
// by any remaining variant, so those candidate loops stop
// too. Proved/unproven/refuted, the reasons, and the
// method strings are unchanged; the full (non-provedOnly)
// obligations still refute exactly as before.

private func expr52(_ kind: Expr.Kind) -> Expr {
    Expr(kind, line: 0)
}

private func variable52(_ name: String) -> Expr {
    expr52(.identifier(name))
}

private func int52(_ value: Int) -> Expr {
    expr52(.literal(.int(value)))
}

private func comparison52(
    _ op: BinaryOperator, _ left: Expr, _ right: Expr
) -> Expr {
    expr52(.binary(op, left, right))
}

@Test func provedOnlyObligationsAgreeOnProvedness() throws {
    let model = try parseAndAnalyze(
        source: """
            var count = 5
            func decrement() {
                guard count > 0 else { return }
                count -= 1
            }
            func reset() { count = 5 }
            func nonNegative() -> Bool { count >= 0 }
            """,
        moduleName: "Countdown")
    let count = variable52("count")
    let nonNegative = comparison52(
        .greaterOrEqual, count, int52(0))
    // A proved step obligation stays proved.
    let provedFull = proveStepImplication(
        model, assumptions: [nonNegative], goal: nonNegative,
        goalName: "nonNegative")
    let provedOnly = proveStepImplication(
        model, assumptions: [nonNegative], goal: nonNegative,
        goalName: "nonNegative", provedOnly: true)
    #expect(provedFull.isProved)
    #expect(provedOnly.isProved)
    // A refuted step obligation (stuttering at count = 0
    // falsifies count > 0) is not proved either way, and
    // the full search still refutes it.
    let positive = comparison52(.greater, count, int52(0))
    let refutedFull = proveStepImplication(
        model, assumptions: [nonNegative], goal: positive,
        goalName: "positive")
    let refutedOnly = proveStepImplication(
        model, assumptions: [nonNegative], goal: positive,
        goalName: "positive", provedOnly: true)
    if case .refuted = refutedFull {} else {
        Issue.record("expected full refutation, got \(refutedFull)")
    }
    #expect(!refutedOnly.isProved)
    // An obligation outside the linear fragment stays
    // unproven either way.
    let square = comparison52(
        .notEqual,
        comparison52(.multiply, count, count), int52(2))
    let unprovenFull = proveStepImplication(
        model, assumptions: [nonNegative], goal: square,
        goalName: "square")
    let unprovenOnly = proveStepImplication(
        model, assumptions: [nonNegative], goal: square,
        goalName: "square", provedOnly: true)
    #expect(!unprovenFull.isProved)
    #expect(!unprovenOnly.isProved)
    // The same agreement for state implications.
    for goal in [nonNegative, positive, square] {
        let full = proveImplication(
            model, assumptions: [nonNegative], goal: goal)
        let only = proveImplication(
            model, assumptions: [nonNegative], goal: goal,
            provedOnly: true)
        #expect(full.isProvedOutcome == only.isProvedOutcome)
    }
}

@Test func fullProofStillRefutesAfterUndecidedAction() throws {
    // The first action's step is outside the fragment
    // (undecided); the second refutes the invariant. The
    // full proof must still find the refutation, while a
    // provedOnly attempt only reports not-proved.
    let source = """
        var count = 5
        func square() {
            count = count * count
        }
        func setTwo() {
            count = 2
        }
        func neverTwo() -> Bool { count != 2 }
        """
    let full = try prove(source: source, moduleName: "Square")
    guard case .refuted = full else {
        Issue.record("expected refutation, got \(full)")
        return
    }
    let model = try parseAndAnalyze(
        source: source, moduleName: "Square")
    let only = try proveModel(
        model, invariants: nil, lemmas: [], provedOnly: true)
    #expect(!only.isProved)
}

@Test func twoCountersOutcomeAndMethodUnchanged() throws {
    // Preservation is refuted on the source edge (drain
    // leaves the source predicate without reaching the
    // target), so the variant loop is cut; the outcome
    // and its reason stand.
    let twoCounters = """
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
    let results = try proveTemporal(
        source: twoCounters, moduleName: "TwoCounters")
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected exhaustion proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("exhaustive finite graph"))
    #expect(method.contains(
        "no variant candidate decreases under drain"))
}

@Test func strongFairFlapStillProvesBySF1() throws {
    // The SF1 premise succeeds here, so the variant loop
    // cut for a failed premise must not fire.
    let strongFlap = """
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
    let results = try proveTemporal(
        source: strongFlap, moduleName: "Flap")
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected SF1 proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("SF1"))
}

@Test func variantCountdownStillProvesByVariant() throws {
    let countdown = """
        var count = 5
        /// @fair
        func decrement() {
            guard count > 0 else { return }
            count -= 1
        }
        func nonNegative() -> Bool { count >= 0 }
        /// @eventually
        func reachesZero() -> Bool { count == 0 }
        """
    let results = try proveTemporal(
        source: countdown, moduleName: "Countdown")
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected variant proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("variant"))
}
