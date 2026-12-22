import Testing
@testable import TLASwift

// Fifty-fourth slice: obligation-level normalisation for
// the temporal prover's caches. The chain search asks the
// same obligation in several boolean shapes: the pending
// assumptions of a candidate-or-target node
// (`(C \/ T) /\ ~T`) are those of the candidate itself
// (`C /\ ~T`) by absorption, the preservation goal
// `T \/ (C \/ T)` is `T \/ C`, and the variant
// non-increasing goal `T \/ ((C \/ T) /\ v <= before)` is
// `T \/ (C /\ v <= before)`. Obligations are normalised
// (conjunction flattening, duplicate conjuncts, absorption,
// De Morgan on a negated disjunction, disjunct dedup)
// before they are keyed and solved, so equivalent shapes
// share one cache entry and one solver run. Every rewrite
// is a boolean equivalence whose DNF branches the solver
// already enumerates in the same order, so
// proved/unproven/refuted, reasons, and method strings
// are unchanged.

private func expr54(_ kind: Expr.Kind) -> Expr {
    Expr(kind, line: 0)
}

private func variable54(_ name: String) -> Expr {
    expr54(.identifier(name))
}

private func not54(_ expr: Expr) -> Expr {
    expr54(.unary(.not, expr))
}

private func and54(_ left: Expr, _ right: Expr) -> Expr {
    expr54(.binary(.and, left, right))
}

private func or54(_ left: Expr, _ right: Expr) -> Expr {
    expr54(.binary(.or, left, right))
}

@Test func pendingAssumptionsAbsorbCandidateOrTarget() {
    let candidate = variable54("candidate")
    let target = variable54("target")
    let invariant = variable54("invariant")
    // (C \/ T) /\ ~T is C /\ ~T: the pending assumptions
    // of the candidate-or-target node and of the
    // candidate agree.
    #expect(canonicalAssumptions([
        invariant, or54(candidate, target), not54(target),
    ]) == [invariant, candidate, not54(target)])
    // A disjunctive conjunct one of whose disjuncts is
    // already a conjunct is redundant: C /\ (C \/ T) is C.
    #expect(canonicalAssumptions([
        candidate, or54(candidate, target),
    ]) == [candidate])
    // Conjunctions flatten and duplicate conjuncts go,
    // keeping the first occurrence's position.
    #expect(canonicalAssumptions([
        and54(invariant, candidate), invariant,
        and54(candidate, not54(target)),
    ]) == [invariant, candidate, not54(target)])
    // A negated disjunction splits: ~(D \/ T) is
    // ~D /\ ~T, and double negation cancels.
    let other = variable54("other")
    #expect(canonicalAssumptions([
        not54(or54(other, target)), not54(not54(candidate)),
    ]) == [not54(other), not54(target), candidate])
}

@Test func goalDisjunctionAbsorbsAndDeduplicates() {
    let candidate = variable54("candidate")
    let target = variable54("target")
    let bound = variable54("bound")
    // The preservation goal of a candidate-or-target
    // node: T \/ (C \/ T) is T \/ C.
    #expect(canonicalGoal(or54(target, or54(candidate, target)))
        == or54(target, candidate))
    // The variant non-increasing goal of the same node:
    // T \/ ((C \/ T) /\ bound) is T \/ (C /\ bound).
    #expect(canonicalGoal(
        or54(target, and54(or54(candidate, target), bound)))
        == or54(target, and54(candidate, bound)))
    // Absorption proper: T \/ (T /\ bound) is T.
    #expect(canonicalGoal(or54(target, and54(target, bound)))
        == target)
    // An already-canonical goal is returned untouched.
    #expect(canonicalGoal(or54(target, candidate))
        == or54(target, candidate))
    #expect(canonicalGoal(candidate) == candidate)
}

@Test func redundantComparisonConjunctsAreDropped() throws {
    let model = try parseAndAnalyze(
        source: """
            var a = 3
            var b = 0
            func nonNegative() -> Bool { a >= 0 && b >= 0 }
            """,
        moduleName: "TwoCounters")
    let a = variable54("a")
    let b = variable54("b")
    let zero = expr54(.literal(.int(0)))
    let aNonNegative = expr54(.binary(.greaterOrEqual, a, zero))
    let bNonNegative = expr54(.binary(.greaterOrEqual, b, zero))
    let aPositive = expr54(.binary(.greater, a, zero))
    // a >= 0 is redundant beside a > 0, so the pending
    // assumptions of the a > 0 node agree with those of
    // a node that never carried the invariant conjunct.
    #expect(canonicalAssumptions(
        [aNonNegative, bNonNegative, aPositive], model: model)
        == [bNonNegative, aPositive])
    // A negated comparison flips to the comparison the
    // candidate set spells directly: ~(a = 0) is a != 0,
    // and ~(a > 0) is a <= 0.
    #expect(canonicalAssumptions(
        [not54(expr54(.binary(.equal, a, zero)))], model: model)
        == [expr54(.binary(.notEqual, a, zero))])
    #expect(canonicalAssumptions(
        [not54(aPositive)], model: model)
        == [expr54(.binary(.lessOrEqual, a, zero))])
    // A goal disjunct another disjunct implies is
    // deliberately kept: dropping it was observed to
    // change which edges discharge, and with them the
    // method string.
    #expect(canonicalGoal(or54(aPositive, aNonNegative))
        == or54(aPositive, aNonNegative))
}

@Test func equivalentObligationsShareOneCacheEntry() throws {
    let model = try parseAndAnalyze(
        source: """
            var count = 5
            /// @fair
            func decrement() {
                guard count > 0 else { return }
                count -= 1
            }
            func nonNegative() -> Bool { count >= 0 }
            """,
        moduleName: "Countdown")
    var engine = TemporalProver(model: model, smt: nil)
    let count = variable54("count")
    let zero = expr54(.literal(.int(0)))
    let candidate = expr54(.binary(.greater, count, zero))
    let target = expr54(.binary(.equal, count, zero))
    let invariant = expr54(
        .binary(.greaterOrEqual, count, zero))
    // The pending enabledness/bounded obligation of the
    // candidate-or-target node and of the candidate are
    // one obligation after normalisation.
    let first = engine.proveImplicationCached(
        assumptions: [
            invariant, or54(candidate, target), not54(target),
        ],
        goal: invariant)
    let second = engine.proveImplicationCached(
        assumptions: [invariant, candidate, not54(target)],
        goal: invariant)
    #expect(first.isProvedOutcome)
    #expect(second.isProvedOutcome)
    // One solved entry, held under the exact and the
    // canonical key; the second shape only aliases its
    // own exact key to that entry.
    #expect(engine.implicationCache.count == 3)
    // The preservation step likewise, goal name aside:
    // the name only labels a counterexample no caller
    // reads, so it is not part of the key.
    let stepFirst = engine.proveStepCached(
        assumptions: [
            invariant, or54(candidate, target), not54(target),
        ],
        goal: or54(target, or54(candidate, target)),
        goalName: "target or candidate or target")
    let stepSecond = engine.proveStepCached(
        assumptions: [invariant, candidate, not54(target)],
        goal: or54(target, candidate),
        goalName: "target or candidate")
    #expect(stepFirst.isProved)
    #expect(stepSecond.isProved)
    #expect(engine.stepCache.count == 3)
}

@Test func twoCountersOutcomeReasonAndMethodUnchanged54() throws {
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

@Test func countdownAndWeakerMethodsUnchanged54() throws {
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

@Test func unprovenReasonUnchanged54() throws {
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

@Test func strongFairMethodUnchanged54() throws {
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
