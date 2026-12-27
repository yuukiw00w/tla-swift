import Testing
@testable import TLASwift

/// Slice 160: remaining-timeout performance. MCCRDT's
/// `ReductionNext` binds `n, o` existentially and then
/// disjoins actions, two of which (`Increment(n)`,
/// `IncrementAndReduction(n)`) never read `o`: the
/// solver re-solved them for every `o`, tripling that
/// work per successor. The existential solver now
/// memoises each disjunct's solutions on the binder
/// values the disjunct actually reads (transitively,
/// through operator definitions), within one
/// existential solve, preserving solution order and
/// the empty-domain / domain-error behaviour.
/// GameOfLife's `score` LET `points` binding captures
/// the cell `p`; its box reuse was disabled for
/// captured-environment bindings when the cache held
/// one entry and thrashed, but the cache is
/// multi-entry now, so reuse is re-enabled and
/// measured. These tests pin the semantics.
struct Slice160Tests {
    private func check(
        _ source: String, config: String
    ) throws -> CheckResult {
        try checkTLA(source: source, config: config)
    }

    @Test func existentialDisjunctIgnoringBinder() throws {
        // Inc(n) does not read o; Gossip(n, o) does.
        // Successors of (0,0): Inc gives (1,0),(0,1);
        // Gossip gives (0,0) only. With the bound
        // a+b <= 1 the search exhausts over
        // {(0,0),(1,0),(0,1)}.
        let result = try check(
            """
            ---- MODULE ExistDisjunct ----
            EXTENDS Integers
            VARIABLES a, b
            Node == {1, 2}
            Inc(n) == /\\ a' = a + (IF n = 1 THEN 1 ELSE 0)
                      /\\ b' = b + (IF n = 2 THEN 1 ELSE 0)
            Gossip(n, o) == /\\ a' = IF o = 1 THEN a ELSE b
                            /\\ b' = IF o = 1 THEN b ELSE a
            Init == a = 0 /\\ b = 0
            Next == \\E n, o \\in Node :
                        \\/ (a + b < 1 /\\ Inc(n))
                        \\/ Gossip(n, o)
            Spec == Init /\\ [][Next]_<<a, b>>
            Bounded == a + b <= 1
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT Bounded
            """)
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored == 3)
    }

    @Test func emptyUnusedBinderDomainHasNoSuccessors() throws {
        // The disjunct never reads o, but o's domain
        // is empty, so the existential is false and
        // the initial state has no successor.
        let result = try check(
            """
            ---- MODULE EmptyUnused ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == \\E n \\in {1, 2}, o \\in {} :
                        \\/ x' = n
                        \\/ x' = 3
            Spec == Init /\\ [][Next]_x
            Bounded == x <= 3
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT Bounded
            CHECK_DEADLOCK FALSE
            """)
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored == 1)
    }

    @Test func unusedBinderDomainErrorStillFails() throws {
        // o's domain fails to evaluate; that failure
        // must surface even though no disjunct reads o.
        #expect(throws: TLAError.self) {
            _ = try check(
            """
            ---- MODULE DomainError ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == \\E n \\in {1, 2}, o \\in {1 \\div 0} :
                        \\/ x' = n
                        \\/ x' = 3
            Spec == Init /\\ [][Next]_x
            Bounded == x <= 3
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT Bounded
            CHECK_DEADLOCK FALSE
            """)
        }
    }

    @Test func letBodyReadingBinderNameIsNotCached() throws {
        // The LET binding reads the binder o: the
        // disjunct must be re-solved per o even
        // though only the LET value mentions it.
        // Successors are x' \in {1, 2, 10, 20} from
        // every state, so the space is
        // {0, 1, 2, 10, 20}.
        let result = try check(
            """
            ---- MODULE LetBinder ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == \\E n \\in {1, 2}, o \\in {10, 20} :
                        \\/ (LET y == o IN x' = y)
                        \\/ x' = n
            Spec == Init /\\ [][Next]_x
            Bounded == x <= 20
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT Bounded
            """)
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored == 5)
    }

    @Test func innerBinderShadowingOuterIsCachedSafely() throws {
        // The inner existential binds m, so the
        // first disjunct reads no outer binder and
        // may memoise; its successors still cover
        // both inner values.
        let result = try check(
            """
            ---- MODULE ShadowBinder ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == \\E n \\in {1, 2}, o \\in {10, 20} :
                        \\/ (\\E m \\in {10, 20} : x' = m)
                        \\/ x' = n
            Spec == Init /\\ [][Next]_x
            Bounded == x <= 20
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT Bounded
            """)
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored == 5)
    }

    @Test func letCapturingParameterVariesPerCall() throws {
        // The LET binding captures p, whose value
        // differs per call and repeats across states:
        // a reused box must key on the captured value.
        let result = try check(
            """
            ---- MODULE LetCapture ----
            EXTENDS Integers, FiniteSets
            VARIABLES x
            F(p) == LET pts == {p, p + 1, p + 2}
                    IN Cardinality(pts) + p
            Init == x = 0
            Next == x' = IF x < 4 THEN F(x) ELSE x
            Spec == Init /\\ [][Next]_x
            Bounded == x <= 10
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT Bounded
            """)
        // 0 -> 3 -> 6 -> 6 ... exhausts over {0, 3, 6}.
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored == 3)
    }

    @Test func existentialDisjunctOrderPreserved() throws {
        // Duplicate successors from several binder
        // combinations dedupe to first occurrence;
        // the violation trace must still be the
        // shortest one.
        let result = try check(
            """
            ---- MODULE DisjunctOrder ----
            EXTENDS Integers
            VARIABLES x
            Init == x = 0
            Next == \\E n, o \\in {1, 2, 3} :
                        \\/ x' = x + n
                        \\/ x' = x + o
            Spec == Init /\\ [][Next]_x
            Bounded == x <= 5
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT Bounded
            """)
        guard case .violated(let violation) = result else {
            Issue.record("expected violation, got \(result)")
            return
        }
        // 0 -> 3 -> 6 is a shortest counterexample.
        #expect(violation.trace.count == 3)
    }
}
