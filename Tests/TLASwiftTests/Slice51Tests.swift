import Foundation
import Testing
@testable import TLASwift

// Fifty-first slice: syntactic fast paths in the
// obligation solver. A goal that is already a conjunct of
// the assumptions, or follows from one by monotonicity of
// a linear comparison, or by a case split on a disjunctive
// goal, is discharged without Fourier-Motzkin. The fast
// path only recognises shapes the linear fragment would
// also prove (side-constraint-free linear comparisons), so
// proved/unproven/refuted, the reasons, and the method
// strings are unchanged; these tests pin both the shapes
// it takes and the shapes it must leave to the solver.

private func expr51(_ kind: Expr.Kind) -> Expr {
    Expr(kind, line: 0)
}

private func variable51(_ name: String) -> Expr {
    expr51(.identifier(name))
}

private func int51(_ value: Int) -> Expr {
    expr51(.literal(.int(value)))
}

private func comparison51(
    _ op: BinaryOperator, _ left: Expr, _ right: Expr
) -> Expr {
    expr51(.binary(op, left, right))
}

private func model51() throws -> AnalyzedModel {
    try parseAndAnalyze(
        source: """
            var a = 3
            var b = 0
            func tick() {
                if a > 0 { a -= 1 }
            }
            func nonNegative() -> Bool { a >= 0 && b >= 0 }
            """,
        moduleName: "FastPath")
}

@Test func syntacticFastPathTakesConjunctAndMonotonicity() throws {
    let model = try model51()
    let a = variable51("a")
    let b = variable51("b")
    let invariant = comparison51(
        .and,
        comparison51(.greaterOrEqual, a, int51(0)),
        comparison51(.greaterOrEqual, b, int51(0)))
    // The goal is a conjunct of the assumption.
    #expect(syntacticImplication(
        model: model, assumptions: [invariant],
        goal: comparison51(.greaterOrEqual, a, int51(0))))
    // Monotonicity: a >= 0 implies a > -1 and a + b >= b.
    #expect(syntacticImplication(
        model: model, assumptions: [invariant],
        goal: comparison51(.greater, a, int51(-1))))
    #expect(syntacticImplication(
        model: model, assumptions: [invariant],
        goal: comparison51(
            .greaterOrEqual,
            comparison51(.add, a, b), b)))
    // Bounds from two conjuncts combine: 0 <= a <= 3
    // implies a < 4, and a = 0 implies a <= 0.
    #expect(syntacticImplication(
        model: model,
        assumptions: [
            invariant,
            comparison51(.lessOrEqual, a, int51(3)),
        ],
        goal: comparison51(.less, a, int51(4))))
    #expect(syntacticImplication(
        model: model,
        assumptions: [comparison51(.equal, a, int51(0))],
        goal: comparison51(.lessOrEqual, a, int51(0))))
    // A conjunction goal needs every conjunct; a
    // disjunction goal needs one disjunct.
    #expect(syntacticImplication(
        model: model, assumptions: [invariant],
        goal: comparison51(
            .or,
            comparison51(.greater, a, int51(0)),
            comparison51(.greaterOrEqual, a, int51(0)))))
    #expect(!syntacticImplication(
        model: model, assumptions: [invariant],
        goal: comparison51(
            .and,
            comparison51(.greaterOrEqual, a, int51(0)),
            comparison51(.greater, a, int51(0)))))
}

@Test func syntacticFastPathSplitsDisjunctiveGoals() throws {
    let model = try model51()
    let a = variable51("a")
    let b = variable51("b")
    // The ENABLED shape: a > 0 implies
    // b > 0 \/ (b <= 0 /\ a > 0), by splitting on b > 0.
    let enabled = comparison51(
        .or,
        comparison51(.greater, b, int51(0)),
        comparison51(
            .and,
            comparison51(.lessOrEqual, b, int51(0)),
            comparison51(.greater, a, int51(0))))
    #expect(syntacticImplication(
        model: model,
        assumptions: [comparison51(.greater, a, int51(0))],
        goal: enabled))
    // Without a > 0 the same goal is not syntactic.
    #expect(!syntacticImplication(
        model: model,
        assumptions: [comparison51(.greaterOrEqual, a, int51(0))],
        goal: enabled))
}

@Test func syntacticFastPathLeavesNonlinearShapesToSolver() throws {
    let model = try model51()
    let a = variable51("a")
    // An identical nonlinear conjunct is taken since
    // slice 72: a product reads under its shared abstract
    // key, so the interval fact is about that variable.
    // The outcome is unchanged -- the solver's tangent
    // bundle proves a square nonnegative anyway -- and
    // the fast path still invents no bound from a
    // factor's sign alone.
    let square = comparison51(
        .greaterOrEqual,
        comparison51(.multiply, a, a), int51(0))
    #expect(syntacticImplication(
        model: model, assumptions: [square], goal: square))
    #expect(!syntacticImplication(
        model: model,
        assumptions: [comparison51(.greaterOrEqual, a, int51(0))],
        goal: comparison51(
            .greaterOrEqual,
            comparison51(.multiply, a, variable51("b")),
            int51(0))))
    // A Bool-shaped goal is not a linear comparison.
    #expect(!syntacticImplication(
        model: model,
        assumptions: [variable51("a")],
        goal: variable51("a")))
    // Monotonicity does not invent bounds on other
    // variables.
    #expect(!syntacticImplication(
        model: model,
        assumptions: [comparison51(.greaterOrEqual, a, int51(0))],
        goal: comparison51(
            .greaterOrEqual, variable51("b"), int51(0))))
}

@Test func syntacticFastPathKeepsTemporalOutcomes() throws {
    // The two-counter model still proves only by
    // exhaustion, with the same reason; the countdown
    // still proves by variant.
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
    let countdownResults = try proveTemporal(
        source: countdown, moduleName: "Countdown")
    guard case .proved(let countdownMethod)
        = countdownResults.first?.status
    else {
        Issue.record(
            "expected variant proof, got \(String(describing: countdownResults.first?.status))")
        return
    }
    #expect(countdownMethod.contains("variant"))
}

@Test func syntacticFastPathKeepsInvariantOutcomes() throws {
    // Preservation by monotonicity (guard count > 0 gives
    // count - 1 >= 0) still proves by induction; a
    // genuinely non-inductive invariant still refutes.
    let proved = try prove(
        source: """
            var count = 5
            func decrement() {
                guard count > 0 else { return }
                count -= 1
            }
            func nonNegative() -> Bool { count >= 0 }
            """,
        moduleName: "Countdown")
    #expect(proved.isProved)

    let refuted = try prove(
        source: """
            var count = 5
            func decrement() {
                count -= 1
            }
            func nonNegative() -> Bool { count >= 0 }
            """,
        moduleName: "Countdown")
    guard case .refuted = refuted else {
        Issue.record("expected refutation, got \(refuted)")
        return
    }
}
