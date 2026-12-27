import Testing
@testable import TLASwift

/// Slice 148: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng,
/// release): MCCRDT 6,000 states -- retain/release
/// about 26% combined plus the deinit slow path,
/// EXCEPT evaluation 68% inclusive; GameOfLife
/// N=3 repeated -- retain/release about 36%
/// combined plus the deinit slow path, the
/// scalar-tuple order walks, the shared cache
/// locks (closed-constant candidates, LET
/// eligibility, operator cached values), and the
/// operator-table box/replace paths among the
/// callers. These tests pin the semantics the
/// slice's fast paths must keep: int-pair tuple
/// key lookup failure order (an incomparable
/// entry before the match still fails, a
/// dictionary-representation tuple still matches,
/// bool tuples scan past), canonical / CHOOSE
/// order of int-pair sets including mixed
/// bool/int tuples, closed-constant candidates
/// under a shadowing binder, LET neighbour sets
/// read repeatedly, and identifier arguments
/// that are lazy constructors staying lazy
/// through a direct call.
struct Slice148Tests {
    private func pair(_ x: Int, _ y: Int) -> Value {
        .array([.int(x), .int(y)])
    }

    private func function(
        _ entries: [(Value, Value)]
    ) -> Value {
        .dictionary(entries.map {
            DictionaryEntry(key: $0.0, value: $0.1)
        })
    }

    @Test func intPairTupleKeyLookup() throws {
        let grid = function([
            (pair(1, 1), .bool(true)),
            (pair(1, 2), .bool(false)),
            (pair(2, 1), .bool(true)),
            (pair(2, 2), .bool(false)),
        ])
        #expect(try tlaApply(grid, key: pair(2, 1))
            == .bool(true))
        #expect(try tlaApply(grid, key: pair(1, 2))
            == .bool(false))
        #expect(throws: TLAError.self) {
            try tlaApply(grid, key: pair(3, 1))
        }
        // The first of duplicate keys wins, as in
        // TLC's linear search.
        let duplicated = function([
            (pair(1, 2), .int(10)),
            (pair(1, 2), .int(20)),
        ])
        #expect(try tlaApply(duplicated, key: pair(1, 2))
            == .int(10))
        // A bool tuple before the match is
        // comparable (bool rank below int) and
        // scans past; an incomparable entry
        // before the match fails.
        let boolFirst = function([
            (.array([.bool(true), .int(9)]), .int(1)),
            (pair(1, 2), .int(2)),
        ])
        #expect(try tlaApply(boolFirst, key: pair(1, 2))
            == .int(2))
        let incomparableFirst = function([
            (.string("s"), .int(1)),
            (pair(1, 2), .int(2)),
        ])
        #expect(throws: TLAError.self) {
            try tlaApply(
                incomparableFirst, key: pair(1, 2))
        }
        // A dictionary-representation tuple key
        // is incomparable with an int-pair probe
        // in the linear search, as TLC's
        // comparison of a record with a tuple is.
        let recordTuple = function([
            (.dictionary([
                DictionaryEntry(
                    key: .string("arg1"), value: .int(1)),
                DictionaryEntry(
                    key: .string("arg2"), value: .int(2)),
            ]), .int(7)),
        ])
        #expect(throws: TLAError.self) {
            try tlaApply(recordTuple, key: pair(1, 2))
        }
    }

    @Test func intPairSetOrder() {
        // Canonical order deduplicates and sorts
        // int pairs lexicographically; a bool
        // tuple sorts before an int tuple of the
        // same length (type rank), as the sort
        // key orders them.
        #expect(canonicalSetElements([
            pair(2, 1), pair(1, 2), pair(2, 1),
            pair(1, 1),
        ]) == [pair(1, 1), pair(1, 2), pair(2, 1)])
        let boolTuple = Value.array([.bool(true), .int(9)])
        #expect(canonicalSetElements([
            pair(1, 2), boolTuple,
        ]) == [boolTuple, pair(1, 2)])
        #expect(chooseOrdered([
            pair(1, 1), pair(1, 2), pair(2, 1),
        ]) == [pair(1, 1), pair(1, 2), pair(2, 1)])
        #expect(chooseOrdered([
            pair(2, 1), pair(1, 2),
        ]) == [pair(1, 2), pair(2, 1)])
    }

    @Test func closedConstantUnderShadowingBinder() throws {
        // A closed-constant candidate reading a
        // constant (1..N) must not serve its
        // cached value under a binder shadowing
        // that constant, in either evaluation
        // order, and an empty-relevant candidate
        // ({2, 3}) stays correct under binders.
        let result = try checkTLA(source: """
            ---- MODULE Slice148Closed ----
            EXTENDS Naturals, FiniteSets
            CONSTANT N
            VARIABLE x
            TypeOK ==
                /\\ (\\A N \\in {5} :
                    Cardinality(1..N) = 5
                    /\\ 2 \\in {2, 3})
                /\\ Cardinality(1..N) = 3
                /\\ (\\A N \\in {1} :
                    Cardinality(1..N) = 1)
                /\\ Cardinality(1..N) = 3
            Init == x = 0
            Next == x' = IF x < 3 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: """
            SPECIFICATION Spec
            CONSTANT N = 3
            INVARIANT TypeOK
            """)
        #expect(
            result == .noViolationExhausted(
                exploredStates: 4),
            "gave \\(result)")
    }

    @Test func letNeighbourSetReadRepeatedly() throws {
        // GameOfLife's score shape in miniature:
        // a capture-free LET set read twice, a
        // capture-dependent LET set built per
        // call, and a parameterless definition
        // read per state.
        let result = try checkTLA(source: """
            ---- MODULE Slice148Score ----
            EXTENDS Integers, FiniteSets
            VARIABLE x
            Pos == {<<a, b>> : a, b \\in 1..2}
            Score(p) ==
                LET nbrs == {-1, 0, 1} \\X {-1, 0, 1}
                    points ==
                        {<<p[1] + d[1], p[2] + d[2]>>
                            : d \\in nbrs}
                IN Cardinality(points \\cap Pos)
                    + Cardinality(nbrs)
            TypeOK ==
                /\\ Score(<<1, 1>>) = 13
                /\\ Score(<<2, 2>>) = 13
                /\\ Cardinality(Pos) = 4
            Init == x = 0
            Next == x' = IF x < 3 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(
                exploredStates: 4),
            "gave \\(result)")
    }

    @Test func lazyConstructorIdentifierArguments() throws {
        // An identifier argument naming a
        // function-constructor definition, or a
        // LET-bound lazy constructor, stays lazy
        // through the call; a plain identifier
        // argument evaluates as a value.
        let result = try checkTLA(source: """
            ---- MODULE Slice148Lazy ----
            EXTENDS Naturals
            VARIABLE x
            F == [a \\in {1, 2} |-> a + 1]
            G(a) == a + 1
            Apply(g(_)) == g(1)
            Inc(a) == a + 1
            TypeOK ==
                /\\ F[1] = 2
                /\\ Apply(G) = 2
                /\\ (LET h(a) == a + 10
                    IN Apply(h) = 11)
                /\\ Inc(x) = x + 1
                /\\ (LET y == 41 IN Inc(y) = 42)
            Init == x = 0
            Next == x' = IF x < 3 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(
                exploredStates: 4),
            "gave \\(result)")
    }
}
