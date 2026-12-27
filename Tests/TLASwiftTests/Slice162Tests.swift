import Testing
@testable import TLASwift

/// Slice 162: remaining-timeout performance. A
/// formula-fairness instance's enabled/taken checks
/// and a `<>[][A]_e` Spec assumption's per-edge check
/// re-evaluated the same generator step for every
/// generated edge from a state (MCCRDT: nine
/// `WF_vars(Gossip(n, o))` instances plus the
/// existential Gossip assumption, per successor).
/// When the step is a generator -- existentials,
/// disjunctions, and conjunctions of equalities
/// assigning variables from before-state values --
/// its solutions are now solved once per state and
/// every edge's taken/satisfies answer is read off
/// that solution set. Anything else (partial
/// assignment, a guard reading the after state, an
/// impure name, a crashing right-hand side) keeps
/// the per-edge evaluation and its exact failure.
/// These tests pin the semantics on both paths.
struct Slice162Tests {
    private func check(
        _ source: String, config: String
    ) throws -> CheckResult {
        try checkTLA(source: source, config: config)
    }

    @Test func gossipFairnessAndAssumptionHold() throws {
        // The MCCRDT shape in miniature: quantified
        // WF over a deterministic Gossip, plus the
        // existential <>[] assumption. Gossip syncs
        // both counters to their max; increments are
        // bounded, so sync recurs forever.
        let result = try check(
            """
            ---- MODULE GossipFair ----
            EXTENDS Integers
            VARIABLES a, b
            vars == <<a, b>>
            Node == {1, 2}
            Max(u, v) == IF u > v THEN u ELSE v
            Gossip(n, o) ==
                LET m == Max(a, b)
                IN /\\ a' = m /\\ b' = m
            Inc(n) ==
                /\\ a' = a + (IF n = 1 /\\ a < 2 THEN 1 ELSE 0)
                /\\ b' = b + (IF n = 2 /\\ b < 2 THEN 1 ELSE 0)
            Init == a = 0 /\\ b = 0
            Next == \\E n, o \\in Node :
                        \\/ Inc(n) \\/ Gossip(n, o)
            Fairness ==
                /\\ \\A n, o \\in Node : WF_vars(Gossip(n, o))
                /\\ <>[][\\E n, o \\in Node :
                        Gossip(n, o)]_vars
            Spec == Init /\\ [][Next]_vars /\\ Fairness
            Converges == []<>(a = b)
            ====
            """,
            config: """
            SPECIFICATION Spec
            PROPERTY Converges
            """)
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored == 9)
    }

    @Test func nondeterministicFairnessDoesNotForceValue()
        throws
    {
        // WF over an existential step: taking the
        // step with k = 1 forever is fair, so
        // []<>(x = 2) fails. The step's solution set
        // has two members; taken must recognise both.
        let result = try check(
            """
            ---- MODULE NondetFair ----
            EXTENDS Integers
            VARIABLE x
            vars == x
            Step == \\E k \\in {1, 2} : x' = k
            Init == x = 0
            Next == x' \\in {0, 1, 2}
            Spec == Init /\\ [][Next]_vars /\\ WF_vars(Step)
            ReachesTwo == []<>(x = 2)
            ====
            """,
            config: """
            SPECIFICATION Spec
            PROPERTY ReachesTwo
            """)
        guard case .temporalViolated = result else {
            Issue.record(
                "expected temporal violation, got \(result)")
            return
        }
    }

    @Test func partialAssignmentFairnessStillWorks() throws {
        // The fair action assigns x only; y is free.
        // No complete solution set exists to derive
        // taken from, so the per-edge path decides.
        let result = try check(
            """
            ---- MODULE PartialFair ----
            EXTENDS Integers
            VARIABLES x, y
            vars == <<x, y>>
            SetX == x' = 1
            Init == x = 0 /\\ y = 0
            Next == x' \\in {0, 1} /\\ y' \\in {0, 1}
            Spec == Init /\\ [][Next]_vars /\\ WF_x(SetX)
            ReachesOne == []<>(x = 1)
            ====
            """,
            config: """
            SPECIFICATION Spec
            PROPERTY ReachesOne
            """)
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored == 4)
    }

    @Test func afterStateGuardFairnessStillWorks() throws {
        // The fair action's guard reads the primed
        // variable: not a generator step, so the
        // per-edge evaluation decides taken.
        let result = try check(
            """
            ---- MODULE GuardFair ----
            EXTENDS Integers
            VARIABLE x
            vars == x
            Up == x' = 1 /\\ x' > x
            Init == x = 0
            Next == x' \\in {0, 1}
            Spec == Init /\\ [][Next]_vars /\\ WF_vars(Up)
            ReachesOne == []<>(x = 1)
            ====
            """,
            config: """
            SPECIFICATION Spec
            PROPERTY ReachesOne
            """)
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored == 2)
    }

    @Test func beforeStateGuardFairnessHolds() throws {
        // The fair action is guarded on the before
        // state only: enabled exactly at x = 0, and
        // taken exactly on the step to x = 1.
        let result = try check(
            """
            ---- MODULE BeforeGuardFair ----
            EXTENDS Integers
            VARIABLE x
            vars == x
            Up == x = 0 /\\ x' = 1
            Init == x = 0
            Next == x' \\in {0, 1}
            Spec == Init /\\ [][Next]_vars /\\ WF_vars(Up)
            ReachesOne == []<>(x = 1)
            ====
            """,
            config: """
            SPECIFICATION Spec
            PROPERTY ReachesOne
            """)
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored == 2)
    }

    @Test func crashingFairnessStepStillCrashes() throws {
        // The fair step's right-hand side divides by
        // zero in the initial state: the enabled
        // check crashes, as before.
        let result = try check(
            """
            ---- MODULE CrashFair ----
            EXTENDS Integers
            VARIABLE x
            vars == x
            Boom == x' = 1 \\div (x - 1)
            Init == x = 1
            Next == x' = 1
            Spec == Init /\\ [][Next]_vars /\\ WF_vars(Boom)
            Stays == []<>(x = 1)
            ====
            """,
            config: """
            SPECIFICATION Spec
            PROPERTY Stays
            """)
        guard case .crashed = result else {
            Issue.record("expected crash, got \(result)")
            return
        }
    }

    @Test func crashingAssumptionStepStillCrashes() throws {
        // The assumption step crashes on the first
        // non-stuttering edge out of x = 1.
        let result = try check(
            """
            ---- MODULE CrashAssumption ----
            EXTENDS Integers
            VARIABLE x
            vars == x
            Boom == x' = 1 \\div (x - 1)
            Init == x = 1
            Next == x' \\in {1, 2}
            Spec == Init /\\ [][Next]_vars
                    /\\ <>[][Boom]_vars
            ReachesTwo == []<>(x = 2)
            ====
            """,
            config: """
            SPECIFICATION Spec
            PROPERTY ReachesTwo
            """)
        guard case .crashed = result else {
            Issue.record("expected crash, got \(result)")
            return
        }
    }
}
