import Testing
@testable import TLASwift

// Fifty-fifth slice: Fourier-Motzkin elimination speed.
// The elimination order, generated constraints, caps, and
// back-substitution choices are the algorithm's observable
// behaviour -- they decide proved/unproven/refuted, the
// undecided reason, the counterexample witness, and (through
// which obligations discharge) the temporal method string --
// so they are pinned here before the representation and
// bookkeeping around them change.

@Test func denseEliminationCapReasonUnchanged55() throws {
    // Pairwise difference bounds over eight counters make
    // elimination generate constraints past the cap; the
    // outcome is undecided with the cap reason, not a proof
    // bought by pruning the system down to a decidable one.
    let count = 8
    var lines = (0..<count).map { "var x\($0) = 0" }
    lines.append("func step() {")
    lines += (0..<count).map { "    x\($0) += 1" }
    lines.append("}")
    var conjuncts: [String] = []
    for index in 0..<count {
        conjuncts.append("x\(index) >= 0")
        conjuncts.append("x\(index) <= 100")
    }
    for left in 0..<count {
        for right in 0..<count where left != right {
            conjuncts.append("x\(left) - x\(right) <= 10")
        }
    }
    conjuncts.append(
        (0..<count).map { "\($0 + 1) * x\($0)" }
            .joined(separator: " + ") + " <= 10000")
    lines.append("func inv() -> Bool {")
    lines.append("    " + conjuncts.joined(separator: " &&\n    "))
    lines.append("}")
    let result = try prove(
        source: lines.joined(separator: "\n"),
        moduleName: "Dense")
    #expect(result == .undecided(
        reason: "linear elimination produced too many "
            + "constraints",
        obligation: "step"))
}

@Test func eliminationOverflowIsUndecidedNotACrash55() throws {
    // Both sides carry a coefficient past the magnitude cap
    // for the eliminated variable, so the combination's
    // right-hand-side product overflows Int. That is the
    // coefficients-grew-too-large undecided, never a trap.
    let source = """
        var x = 0
        var y = 0
        func step() {
            x += 1
            y += 1
        }
        func inv() -> Bool {
            4000000000001 * x + y <= 4000000000000 &&
            y - 3999999999999 * x <= 4000000000000 &&
            x >= 0 && y >= 0
        }
        """
    let result = try prove(source: source, moduleName: "Huge")
    #expect(result == .undecided(
        reason: "linear elimination coefficients grew too "
            + "large",
        obligation: "step"))
}

@Test func refutationWitnessUnchanged55() throws {
    // Back-substitution picks the witness; the exact state
    // is pinned so a representation change cannot quietly
    // pick a different counterexample.
    let source = """
        var x = 0
        var y = 0
        func step() {
            guard y < 3 else { return }
            x += 1
            y += 1
        }
        func small() -> Bool { x <= 3 }
        """
    let result = try prove(source: source, moduleName: "Sync")
    guard case .refuted(let counterexample) = result else {
        Issue.record("expected refuted, got \(result)")
        return
    }
    #expect(counterexample.obligation == .step(action: "step"))
    #expect(counterexample.invariant == "small")
    #expect(counterexample.before == [
        VariableValue(name: "x", value: .int(3)),
        VariableValue(name: "y", value: .int(0)),
    ])
    #expect(counterexample.after == [
        VariableValue(name: "x", value: .int(4)),
        VariableValue(name: "y", value: .int(1)),
    ])
}

@Test func twoCountersOutcomeReasonAndMethodUnchanged55() throws {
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
    #expect(results.first?.status == .proved(
        method: "exhaustive finite graph (10 states, "
            + "SCC liveness check); the obligations did "
            + "not discharge it: no variant candidate "
            + "decreases under drain while source holds"))
}

@Test func countdownVariantMethodUnchanged55() throws {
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
    #expect(results.first?.status == .proved(
        method: "source ~> nonNegative by it already holds "
            + "wherever the source does; nonNegative ~> "
            + "target by variant count with fair decrement"))
}
