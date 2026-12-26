import Testing
@testable import TLASwift

/// Slice 142: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng):
/// MCCRDT 6,000 states -- retain/release about
/// 31% combined, EXCEPT evaluation 67% inclusive;
/// GameOfLife full run -- retain/release about
/// 31% combined, function application
/// (evaluateExceptAndControl) 92% inclusive, where
/// every neighbour point re-evaluates the closed
/// constant set expressions in `score` (the
/// neighbour offsets product, `{2, 3}`), checks
/// membership in the constructor's product-of-
/// ranges domain by materialising each range, and
/// looks `grid[<<x, y>>]` up by a generic
/// comparability-plus-equality walk per entry.
/// These tests pin the semantics the faster paths
/// must keep: a closed constant set expression
/// still reads a shadowing binder or LET
/// definition where one is in scope, tuple-key
/// lookup keeps TLC's linear failure order and
/// finds unsorted and dictionary-representation
/// keys, EXCEPT at a tuple key behaves as before,
/// and range membership rejects incomparable
/// probes as before.
struct Slice142Tests {
    private func expectExhausted(
        _ module: String, states: Int = 1,
        config: String = "SPECIFICATION Spec\nINVARIANT TypeOK\n"
    ) throws {
        let result = try checkTLA(
            source: module, config: config)
        #expect(
            result == .noViolationExhausted(
                exploredStates: states),
            "gave \(result)")
    }

    @Test func closedSetReadsShadowingBinder() throws {
        // {i : i \in 1..N} under a binder shadowing
        // the constant N = 3 must read the binder,
        // including when the binder first takes the
        // constant's own value; the same shape
        // outside the binder reads the constant.
        try expectExhausted(
            """
            ---- MODULE Slice142ShadowBinder ----
            EXTENDS Naturals, FiniteSets
            CONSTANT N
            VARIABLE x
            TypeOK == x = 3
                /\\ (\\A N \\in {3, 1, 2} :
                        Cardinality(
                            {i : i \\in 1..N}) = N)
                /\\ Cardinality({i : i \\in 1..N}) = 3
            Init == x = Cardinality({i : i \\in 1..N})
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            config: """
            SPECIFICATION Spec
            CONSTANT N = 3
            INVARIANT TypeOK
            """)
    }

    @Test func closedSetReadsShadowingLet() throws {
        // D \cup {4} is closed over the definition
        // D == {1, 2}: a LET shadowing D around a
        // read of F does not reach into F's body,
        // while the same shape written inside the
        // LET reads the LET definition.
        try expectExhausted(
            """
            ---- MODULE Slice142ShadowLet ----
            EXTENDS Naturals, FiniteSets
            VARIABLE x
            D == {1, 2}
            F == D \\cup {4}
            TypeOK == x = 3
                /\\ Cardinality(
                        LET D == {1, 2, 3} IN F) = 3
                /\\ Cardinality(
                        LET D == {1, 2, 3}
                        IN D \\cup {4}) = 4
                /\\ Cardinality(F) = 3
            Init == x = Cardinality(F)
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """)
    }

    @Test func tupleKeyLookupShapes() throws {
        // Tuple keys in unsorted entry order, a
        // dictionary-representation tuple key
        // (a function on 1..2), and an absent key
        // reached only after comparable entries.
        try expectExhausted(
            """
            ---- MODULE Slice142TupleKeys ----
            EXTENDS Naturals
            VARIABLE x
            F == [p \\in {<<2, 1>>, <<1, 2>>, <<1, 1>>}
                    |-> p[1] * 10 + p[2]]
            G == (<<1, 1>> :> 5) @@ (<<2, 2>> :> 6)
            TypeOK == x = 21 + 12 + 11 + 5 + 6
            Init == x = F[<<2, 1>>] + F[<<1, 2>>]
                + F[<<1, 1>>] + G[<<1, 1>>]
                + G[<<2, 2>>]
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """)
    }

    @Test func tupleKeyLookupFailureOrder() throws {
        // A record key before the match is
        // incomparable with a tuple probe: TLC's
        // linear search fails there instead of
        // reaching the matching entry.
        let result = try? checkTLA(
            source: """
            ---- MODULE Slice142TupleKeyFailure ----
            EXTENDS Naturals
            VARIABLE x
            F == [a |-> 1] @@ (<<1, 1>> :> 2)
            TypeOK == TRUE
            Init == x = F[<<1, 1>>]
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(result?.isCrash ?? true, "gave \(String(describing: result))")
    }

    @Test func exceptAtTupleKey() throws {
        // EXCEPT at a tuple key updates that entry
        // and leaves the function unchanged at an
        // absent tuple key, as TLC warns and keeps
        // the value.
        try expectExhausted(
            """
            ---- MODULE Slice142ExceptTuple ----
            EXTENDS Naturals
            VARIABLE grid
            TypeOK == grid[<<1, 2>>] = 9
                /\\ grid[<<2, 1>>] = 3
            Init == grid =
                [[p \\in {<<1, 2>>, <<2, 1>>}
                    |-> p[1] + p[2]]
                 EXCEPT ![<<1, 2>>] = 9,
                        ![<<9, 9>>] = 0]
            Next == UNCHANGED grid
            Spec == Init /\\ [][Next]_grid
            ====
            """)
    }

    @Test func rangeMembershipShapes() throws {
        // Membership in a range and in a product of
        // ranges, including the empty range and a
        // model-value probe, which compares unequal
        // without failing.
        try expectExhausted(
            """
            ---- MODULE Slice142RangeMember ----
            EXTENDS Naturals
            CONSTANTS Node
            VARIABLE x
            TypeOK == x = 1
            Init == x = IF /\\ 3 \\in 0..5
                           /\\ ~(6 \\in 0..5)
                           /\\ ~(3 \\in 5..0)
                           /\\ <<2, 5>> \\in (0..2) \\X (0..5)
                           /\\ ~(<<3, 5>>
                                  \\in (0..2) \\X (0..5))
                           /\\ \\A n \\in Node :
                                  ~(n \\in 0..5)
                        THEN 1 ELSE 0
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            config: """
            SPECIFICATION Spec
            CONSTANT Node = {n1, n2}
            INVARIANT TypeOK
            """)
    }

    @Test func rangeMembershipIncomparableProbe() throws {
        // A string probe against a range fails, as
        // TLC's linear search compares it with the
        // first integer.
        let result = try? checkTLA(
            source: """
            ---- MODULE Slice142RangeFailure ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == TRUE
            Init == x = IF "a" \\in 0..5 THEN 1 ELSE 0
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(result?.isCrash ?? true, "gave \(String(describing: result))")
    }
}
