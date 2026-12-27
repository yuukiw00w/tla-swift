import Testing
@testable import TLASwift

/// Slice 159: remaining-timeout performance. The
/// profiles stay retain/release bound around
/// EXCEPT evaluation (MCCRDT) and function-
/// constructor application (GameOfLife). The kept
/// changes borrow on those paths: constructor
/// binders/body, binder domains, LET-cache
/// eligibility inputs, and the runtime-marker test
/// no longer copy their arguments, multi-binder
/// loops walk by index instead of zipping binder
/// copies, and EXCEPT writes a dictionary entry's
/// value in place instead of rebuilding the entry
/// (copying its key) per update. Borrowed child
/// accessors on `Expr` were measured and reverted
/// (MCCRDT about +12%): the accessor switch and
/// coroutine per child read cost more in the real
/// dispatch than the pattern-binding retains they
/// removed. These tests pin the semantics of the
/// shapes on those paths -- nested EXCEPT with
/// `@`, nested and tuple-key index, LET and
/// lazy-constructor application, CHOOSE, and the
/// except/conditional/LET index bases.
struct Slice159Tests {
    private func check(
        _ source: String, config: String
    ) throws -> CheckResult {
        try checkTLA(source: source, config: config)
    }

    @Test func nestedExceptWithAtAndMultiUpdate() throws {
        let result = try check(
            """
            ---- MODULE NestedExcept ----
            EXTENDS Integers
            VARIABLES counter
            Node == {"n1", "n2"}
            Init == counter = [n \\in Node |-> [o \\in Node |-> 0]]
            Bump(n, o) ==
                counter' = [counter EXCEPT ![n][o] = @ + 1,
                                          ![o][n] = @ + 2]
            Next == \\E n, o \\in Node : n # o /\\ Bump(n, o)
            Spec == Init /\\ [][Next]_counter
            Bounded == \\A n, o \\in Node : counter[n][o] <= 3
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT Bounded
            """)
        // The invariant fails once a cell passes 3, so
        // a violation (not exhaustion) proves both
        // updates and the `@` reads ran.
        #expect(result.isViolation)
    }

    @Test func tupleKeyIndexAndFunctionConstructor() throws {
        let result = try check(
            """
            ---- MODULE TupleKey ----
            EXTENDS Integers, FiniteSets
            VARIABLES grid
            Pos == {1, 2} \\X {1, 2}
            Score(p) == LET nbrs == {q \\in Pos : q[1] = p[1]}
                            points == {q \\in nbrs : grid[q]}
                        IN Cardinality(points)
            Init == grid = [p \\in Pos |-> p = <<1, 1>>]
            Next == grid' = [p \\in Pos |->
                        (grid[p] /\\ Score(p) \\in {1, 2})
                        \\/ (~grid[p] /\\ Score(p) = 1)]
            Spec == Init /\\ [][Next]_grid
            TypeOK == grid \\in [Pos -> BOOLEAN]
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT TypeOK
            """)
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored > 1)
    }

    @Test func lazyConstructorAndLetIndexBases() throws {
        let result = try check(
            """
            ---- MODULE LazyBases ----
            EXTENDS Integers
            VARIABLES x
            F == [n \\in Nat |-> n + 1]
            Init == x = 0
            Next == x' = (IF x < 2 THEN F ELSE [n \\in Nat |-> n * 2])[x]
                         + (LET g == [n \\in Nat |-> n + 10] IN g[x])
                         + ([F EXCEPT ![1] = 100][x])
            Spec == Init /\\ [][Next]_x
            Small == x <= 200
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT Small
            """)
        #expect(result.isViolation)
    }

    @Test func chooseQuantifierAndSetBuilder() throws {
        let result = try check(
            """
            ---- MODULE ChooseShapes ----
            EXTENDS Integers, FiniteSets
            VARIABLES x
            Init == x = 0
            Next == x' = IF x < 5 THEN CHOOSE n \\in {m \\in 1..5 : m > x} : TRUE ELSE x
            Spec == Init /\\ [][Next]_x
            Bounded == x <= 5
            Done == x = 5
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
        #expect(explored == 6)
    }

    @Test func binaryChainConditionalAndUnary() throws {
        let result = try check(
            """
            ---- MODULE BinaryShapes ----
            EXTENDS Integers, FiniteSets
            VARIABLES x, f
            Init == x = 0 /\\ f = [n \\in {1, 2} |-> n]
            Next == /\\ x' = IF x < 3 /\\ DOMAIN f = {1, 2}
                              THEN x + Cardinality(SUBSET {1, 2}) - 3
                              ELSE x
                    /\\ UNCHANGED f
            Spec == Init /\\ [][Next]_<<x, f>>
            Bounded == x <= 3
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
        #expect(explored == 4)
    }
}
