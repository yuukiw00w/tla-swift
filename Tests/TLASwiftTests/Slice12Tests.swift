import Foundation
import Testing
@testable import TLASwift

/// The twelfth slice: `ENABLED`, several initial states, and
/// relational `Next` successor construction — the core-semantics
/// gaps the 900-test corpus batch ranked highest. `ENABLED A` is the
/// existential over primed variables, evaluated as an expression;
/// Init and relational actions enumerate candidate values from the
/// finite domains their constraints determine and test the whole
/// predicate, so conjunct order does not matter.
struct Slice12Tests {
    private func module(
        _ body: String, variables: String = "x"
    ) -> String {
        """
        ---- MODULE Slice12 ----
        EXTENDS Integers, FiniteSets, TLC
        VARIABLES \(variables)
        \(body)
        ====
        """
    }

    // MARK: ENABLED

    @Test func enabledTracksTheGuard() throws {
        // ENABLED Step is true exactly while Step's guard holds, in
        // an invariant; the invariant is the equivalence itself.
        let result = try checkTLA(source: module("""
            Init == x = 0
            Step == x < 2 /\\ x' = x + 1
            Stay == x = 2 /\\ x' = x
            Next == Step \\/ Stay
            Inv == (ENABLED Step) <=> (x < 2)
            """))
        #expect(result == .noViolationExhausted(exploredStates: 3))
    }

    @Test func enabledOfRelationalAndDiamondActions() throws {
        // Existential over the primed variable: some next value in
        // 1..3 is greater than x exactly while x < 3. The diamond
        // additionally requires the subscript to change.
        let result = try checkTLA(source: module("""
            Init == x = 0
            Next == x' = x + 1
            Inv == /\\ ((ENABLED (x' > x /\\ x' <= 3)) <=> (x <= 2))
                   /\\ (ENABLED (<<x' = x>>_x)) = FALSE
                   /\\ (ENABLED (<<x' = 1>>_x)) = (x /= 1)
                   /\\ (ENABLED [FALSE]_x) = TRUE
            """), maxStates: 4)
        #expect(result == .noViolationWithinBound(exploredStates: 4, bound: 4))
    }

    @Test func enabledAsActionGuard() throws {
        // The corpus shape: fall back to stuttering when the action
        // is no longer enabled. Deadlock checking must not fire.
        let result = try checkTLA(
            source: module("""
                Init == x = 0
                A == x < 1 /\\ x' = x + 1
                Next == A \\/ (~ENABLED A /\\ x' = x)
                """),
            checkDeadlock: true
        )
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func enabledDisjunctionQuantifierAndUnchanged() throws {
        let result = try checkTLA(source: module("""
            Init == x = 0
            Next == x' = x
            vars == <<x>>
            Inv == /\\ (ENABLED (x = 1 \\/ x = 2)) = FALSE
                   /\\ (ENABLED (\\E i \\in 1..2 : x' = i /\\ i = 2)) = TRUE
                   /\\ (ENABLED (\\A i \\in 1..2 : x' = i)) = FALSE
                   /\\ (ENABLED (UNCHANGED vars)) = TRUE
                   /\\ (ENABLED (x' \\in {1, 2} /\\ x' = 3)) = FALSE
                   /\\ (ENABLED (x' \\subseteq {1})) = TRUE
            """))
        #expect(result == .noViolationExhausted(exploredStates: 1))
    }

    @Test func enabledNonBooleanCrashes() throws {
        // TLC: "In computing ENABLED, TLC expected a boolean
        // expression". A crash, not a silent false.
        let result = try checkTLA(source: module("""
            Init == x = 0
            Next == x' = x
            Inv == ENABLED 1
            """))
        guard case .crashed = result else {
            Issue.record("expected a crash, got \(result)")
            return
        }
    }

    @Test func enabledInfiniteDomainCrashes() throws {
        // x' \in Nat cannot be enumerated; a clear evaluation
        // failure, as in TLC, not a guessed answer.
        let result = try checkTLA(source: module("""
            Init == x = 0
            Next == x' = x
            Inv == ENABLED (x' \\in Nat)
            """))
        guard case .crashed(let crash) = result else {
            Issue.record("expected a crash, got \(result)")
            return
        }
        #expect(crash.message.contains("Nat"))
    }

    // MARK: Several initial states

    @Test func initMembershipEnumeratesInitialStates() throws {
        let result = try checkTLA(source: module("""
            Init == x \\in 1..3
            Next == x' = x
            Inv == x >= 1 /\\ x <= 3
            """))
        #expect(result == .noViolationExhausted(exploredStates: 3))
    }

    @Test func initDisjunctionQuantifierAndBounds() throws {
        // Three spellings of a finite initial set, each checked
        // against an invariant that only the full set satisfies
        // being explored (state count is the witness).
        let disjunction = try checkTLA(source: module("""
            Init == x = 1 \\/ x = 2
            Next == x' = x
            """))
        #expect(disjunction == .noViolationExhausted(exploredStates: 2))

        let quantified = try checkTLA(source: module("""
            Init == \\E i \\in {10, 20} : x = i
            Next == x' = x
            """))
        #expect(quantified == .noViolationExhausted(exploredStates: 2))

        let bounded = try checkTLA(source: module("""
            Init == x > 0 /\\ x <= 3 /\\ x /= 2
            Next == x' = x
            """))
        #expect(bounded == .noViolationExhausted(exploredStates: 2))
    }

    @Test func initDependentVariablesAndGuards() throws {
        // y is determined by x, and a guard filters the product:
        // (1, 2) and (3, 6) survive, (2, 4) does not.
        let result = try checkTLA(source: module("""
            Init == x \\in 1..3 /\\ y = 2 * x /\\ y /= 4
            Next == UNCHANGED <<x, y>>
            """, variables: "x, y"))
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func initCaseAndImplies() throws {
        let caseResult = try checkTLA(source: module("""
            Init == CASE FALSE -> x = 1 [] TRUE -> x = 2
            Next == UNCHANGED x
            Inv == x = 2
            """))
        #expect(caseResult == .noViolationExhausted(exploredStates: 1))

        let implies = try checkTLA(source: module("""
            Init == TRUE => x = 1
            Next == UNCHANGED x
            Inv == x = 1
            """))
        #expect(implies == .noViolationExhausted(exploredStates: 1))
    }

    @Test func initViolationInSecondInitialState() throws {
        // Every initial state is checked, in domain order; the
        // violating one is x = 2 and the trace is just it.
        let result = try checkTLA(source: module("""
            Init == x \\in {1, 2}
            Next == x' = x
            Inv == x < 2
            """))
        guard case .violated(let violation) = result else {
            Issue.record("expected a violation, got \(result)")
            return
        }
        #expect(violation.trace.count == 1)
        #expect(violation.trace.first?.state.first?.value == Value.int(2))
    }

    @Test func initUnboundedOrUndeterminedErrors() throws {
        // No finite domain: a clear semantic error, not a hang or a
        // silently chosen value.
        #expect(throws: TLAError.self) {
            try checkTLA(source: module("""
                Init == x > 0
                Next == x' = x
                """))
        }
        #expect(throws: TLAError.self) {
            try checkTLA(source: module("""
                Init == x \\in Nat
                Next == x' = x
                """))
        }
        #expect(throws: TLAError.self) {
            try checkTLA(source: module("""
                Init == TRUE
                Next == x' = x
                """))
        }
        // An unsatisfiable Init is not an error in TLC: zero
        // initial states, success (corpus checker/init, nineteenth
        // slice; this expectation previously pinned our error).
        let empty = try checkTLA(source: module("""
            Init == x \\in {}
            Next == x' = x
            """))
        #expect(empty == .noViolationExhausted(exploredStates: 0))
    }

    // MARK: Relational Next

    @Test func relationalNextFromBounds() throws {
        // x' > x /\ x' <= 3: successors are every value in between,
        // so from 0 all of 1, 2, 3 are reached in one step.
        let result = try checkTLA(source: module("""
            Init == x = 0
            Next == (x' > x /\\ x' <= 3) \\/ (x = 3 /\\ x' = x)
            Inv == x <= 3
            """))
        #expect(result == .noViolationExhausted(exploredStates: 4))
    }

    @Test func relationalNextFromMembership() throws {
        let result = try checkTLA(source: module("""
            Init == x = 0
            Next == x' \\in {x + 1, x + 2} /\\ x' <= 3
            Inv == x <= 3
            """))
        // 0 -> {1, 2}; 1 -> {2, 3}; 2 -> {3}; 3 -> {} (deadlock not
        // checked): four states.
        #expect(result == .noViolationExhausted(exploredStates: 4))
    }

    @Test func relationalNextMixedWithAssignments() throws {
        // One variable assigned, the other constrained; the
        // constraint may also read the assigned primed variable.
        let result = try checkTLA(
            source: module("""
                Init == x = 0 /\\ y = 0
                Next == x' = x + 1 /\\ y' >= x' /\\ y' <= x' + 1
                Inv == y >= x /\\ y <= x + 1
                """, variables: "x, y"),
            maxStates: 7
        )
        guard case .noViolationWithinBound = result else {
            Issue.record("expected bounded exhaustion, got \(result)")
            return
        }
    }

    @Test func relationalNextDiamondAction() throws {
        // <<A>>_x as Next is A plus a change of x (the corpus
        // angle_next_action shape).
        let result = try checkTLA(source: module("""
            Init == x = 0
            A == x' = 1
            Next == <<A>>_x
            Inv == x = 0
            """))
        guard case .violated(let violation) = result else {
            Issue.record("expected a violation, got \(result)")
            return
        }
        #expect(violation.trace.last?.state.first?.value == Value.int(1))
    }

    @Test func relationalNextUnboundedErrors() {
        // x' > x alone has infinitely many successors: a clear
        // semantic error naming the variable.
        do {
            _ = try checkTLA(source: module("""
                Init == x = 0
                Next == x' > x
                """))
            Issue.record("expected a semantic error")
        } catch {
            #expect(error.description.contains("x'"))
        }
        #expect(throws: TLAError.self) {
            try checkTLA(source: module("""
                Init == x = 0
                Next == x' \\in Nat
                """))
        }
    }
    @Test func primeDistributesOverExpressions() throws {
        // (<<x, y>>)' , C' for a constant C, and Inc(x)' read the
        // next-state values (corpus checker/prime shapes).
        let result = try checkTLA(source: module("""
            Init == x = 0 /\\ y = 0
            C == 3
            Inc(v) == v + 1
            Next == x' = 1 /\\ y' = 2 /\\ <<x, y>>' = <<1, 2>>
                /\\ C' = 3 /\\ Inc(x)' = 2
            Inv == x <= 1
            """, variables: "x, y"))
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func relationalNextDependentMembership() throws {
        // The membership set itself reads an earlier primed
        // variable: y' ranges over 1..2, x' over 1..y'.
        let result = try checkTLA(source: module("""
            Init == x = 0 /\\ y = 0
            Next == y' \\in 1..2 /\\ x' \\in 1..y'
            Inv == x <= y
            """, variables: "x, y"))
        #expect(result == .noViolationExhausted(exploredStates: 4))
    }

    @Test func unchangedThroughOperatorParameter() throws {
        // UNCHANGED p with p bound to x, alongside a conjunct
        // reading x' before the UNCHANGED conjunct is processed.
        let result = try checkTLA(source: module("""
            Init == x = 0
            Op(p) == UNCHANGED p
            Next == PrintT(x') /\\ Op(x)
            Inv == x = 0
            """))
        #expect(result == .noViolationExhausted(exploredStates: 1))
    }
}
