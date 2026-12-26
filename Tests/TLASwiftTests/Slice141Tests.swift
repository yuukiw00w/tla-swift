import Testing
@testable import TLASwift

/// Slice 141: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng,
/// bounded runs) showed GameOfLife's recursive
/// `Sum(sc, points)` re-capturing the lazy
/// function-constructor argument at every
/// recursion level -- `capturedBindings` was about
/// 9% inclusive, with a fresh operator box and
/// sorted capture arrays per level -- and MCCRDT
/// in EXCEPT evaluation over model-value keys
/// with a LET operator registered per Gossip.
/// These tests pin the semantics the faster paths
/// must keep: a lazy constructor argument keeps
/// the scope it was written in when it is passed
/// onward under a shadowing binding, a
/// constructor argument still reads the current
/// state, and EXCEPT / function construction over
/// model-value keys with a LET helper behave as
/// before.
struct Slice141Tests {
    private func expectExhausted(
        _ module: String, states: Int
    ) throws {
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(
                exploredStates: states),
            "gave \(result)")
    }

    @Test func lazyConstructorKeepsWrittenScope() throws {
        // The constructor reads y = 7 where it is
        // written; passing it onward under a LET
        // y == 99 must not re-capture y.
        try expectExhausted(
            """
            ---- MODULE Slice141LazyScope ----
            EXTENDS Naturals
            VARIABLE x
            RECURSIVE Apply(_, _)
            Apply(g, n) ==
                IF n = 0 THEN g[1]
                ELSE LET y == 99 IN Apply(g, n - 1)
            TypeOK == x = 7
            Init == x = LET y == 7 IN
                        Apply([i \\in {1} |-> y], 2)
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 1)
    }

    @Test func letConstructorPassedAsArgument() throws {
        // A LET constructor reading a sibling LET
        // binding, passed to a top-level operator:
        // the sibling resolves where the LET is
        // written, not in the callee.
        try expectExhausted(
            """
            ---- MODULE Slice141LetConstructor ----
            EXTENDS Naturals
            VARIABLE x
            Apply(g) == g[1]
            TypeOK == x = 7
            Init == x = LET a == 7
                            f == [i \\in {1} |-> a]
                        IN Apply(f)
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 1)
    }

    @Test func lazyConstructorReadsCurrentState() throws {
        // Sum over a constructor reading the state,
        // GameOfLife's shape in miniature: the
        // successor flips every cell while the sum is 1,
        // then clears it: three states.
        try expectExhausted(
            """
            ---- MODULE Slice141SumConstructor ----
            EXTENDS Naturals
            VARIABLE grid
            RECURSIVE Sum(_, _)
            Sum(f, S) ==
                IF S = {} THEN 0
                ELSE LET p == CHOOSE p \\in S : TRUE
                     IN f[p] + Sum(f, S \\ {p})
            sc[i \\in 1..3] == IF grid[i] THEN 1 ELSE 0
            TypeOK == grid \\in [1..3 -> BOOLEAN]
            Init == grid = [i \\in 1..3 |-> i = 2]
            Next == grid' =
                [i \\in 1..3 |->
                    Sum(sc, {1, 2, 3}) = 1 /\\ ~grid[i]]
            Spec == Init /\\ [][Next]_grid
            ====
            """,
            states: 3)
    }

    @Test func exceptOverModelValueKeys() throws {
        // MCCRDT's shape in miniature: a function
        // over model values, EXCEPT at a nested
        // model-value key, and a LET helper inside
        // a function constructor over the same
        // domain.
        let result = try checkTLA(
            source: """
            ---- MODULE Slice141ExceptModelKeys ----
            EXTENDS Naturals
            CONSTANTS Node
            VARIABLE counter
            TypeOK ==
                counter \\in [Node -> [Node -> Nat]]
            Init == counter =
                [n \\in Node |-> [o \\in Node |-> 0]]
            Increment(n) ==
                counter' =
                    [counter EXCEPT ![n][n] = @ + 1]
            Gossip(n, o) ==
                LET Max(a, b) ==
                        IF a > b THEN a ELSE b
                IN counter' =
                    [counter EXCEPT ![o] =
                        [v \\in Node |->
                            Max(counter[n][v],
                                counter[o][v])]]
            Next ==
                (\\E n \\in Node :
                    counter[n][n] < 1 /\\ Increment(n))
                \\/ (\\E n, o \\in Node : Gossip(n, o))
            Spec == Init /\\ [][Next]_counter
            ====
            """,
            config: """
            SPECIFICATION Spec
            CONSTANT Node = {n1, n2}
            INVARIANT TypeOK
            """)
        #expect(
            result == .noViolationExhausted(
                exploredStates: 9),
            "gave \(result)")
    }
}
