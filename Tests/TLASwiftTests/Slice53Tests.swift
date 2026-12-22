import Testing
@testable import TLASwift

// Fifty-third slice: dominated-node pruning in the
// leads-to chain search. A frontier node B is dominated
// for a target node S by an earlier-expanded node A when
// A implies B and B implies A or S (both syntactically,
// over boolean combinations of linear comparisons): the
// pending assumptions B /\ ~S and A /\ ~S then agree, as
// do the preservation and variant goals, so the edge
// B ~> S discharges exactly when A ~> S does, and A was
// already tried first. Pruning B's edge therefore cannot
// change the outcome, the reason, or the method string.
// A merely weaker node (stronger A reached, but B does
// not imply A or S) is not dominated: its preservation
// goal is weaker, and it can be the essential staging
// predicate. These tests pin outcomes, reasons, and
// method strings on both sides of that line.

@Test func twoCountersOutcomeReasonAndMethodUnchanged53() throws {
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

@Test func weakerStagingNodeIsNotPruned() throws {
    // `atMostFive` is weaker than the source (`count = 5`
    // implies it) but does not imply source-or-target, so
    // it is not dominated: the source edge's preservation
    // step leaves both predicates, while the weaker
    // node's variant edge discharges. A pruning that
    // dropped every node a stronger reached node implies
    // would lose this proof.
    let weaker = """
        var count = 5
        /// @fair
        func decrement() {
            guard count > 0 else { return }
            count -= 1
        }
        func atMostFive() -> Bool { count <= 5 }
        func nonNegative() -> Bool { count >= 0 }
        /// @eventually
        func reachesZero() -> Bool { count == 0 }
        """
    let results = try proveTemporal(
        source: weaker, moduleName: "Weaker")
    #expect(results.first?.status == .proved(
        method: "source ~> atMostFive by it already holds "
            + "wherever the source does; atMostFive ~> "
            + "target by variant count with fair decrement"))
}

@Test func countdownMethodUnchanged53() throws {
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

@Test func unprovenReasonUnchanged53() throws {
    // The obligations cannot discharge this (no ranking
    // candidate is bounded and decreasing), and the
    // finite graph does not exhaust, so the reported
    // reason is the closest edge failure. Dominated
    // edges are pruned only behind an earlier failure
    // that already set that reason.
    let belowTwo = """
        var x = 0
        /// @fair
        func increment() {
            x += 1
        }
        func belowTwo() -> Bool { x < 2 }
        /// @eventually
        func reachesTwo() -> Bool { x == 2 }
        """
    let results = try proveTemporal(
        source: belowTwo, moduleName: "BelowTwo")
    #expect(results.first?.status == .unproven(
        reason: "no variant candidate decreases under "
            + "increment while source holds"))
}

@Test func strongFairMethodUnchanged53() throws {
    // Strong fairness in play disables the pruning (the
    // SF1 premise search is shape-sensitive), and the
    // SF1 proof stands exactly as before.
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
    #expect(results.first?.status == .proved(
        method: "source ~> isSent = false by it already "
            + "holds wherever the source does; "
            + "isSent = false ~> target by SF1 with "
            + "strong-fair send (preserved until the "
            + "target, and the fair step reaches it; "
            + "enabled infinitely often: source ~> target "
            + "by WF1 with fair flap)"))
}
