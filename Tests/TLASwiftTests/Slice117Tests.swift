import Foundation
import Testing
@testable import TLASwift

/// Slice 117: remaining timeout performance. The five
/// remaining Examples mismatches are all 60 s timeouts
/// (MCCRDT, GameOfLife, SlidingPuzzles, TransitiveClosure,
/// YoYoAllGraphs). Profiles of all five show the same
/// evaluator overheads: set canonicalisation and
/// comparability validation over already-canonical values,
/// sort-key building for set elements, and name collection
/// (`namesAppearing` / `collectNames`) repeated per
/// substitution and per LET evaluation. These tests pin the
/// semantics the optimisations must preserve.
struct Slice117Tests {
    // MARK: Canonicalisation of already-canonical values

    @Test func canonicalSetElementsKeepsCanonicalOrderAndDedup() {
        // Scalar sets already in canonical order stay as-is;
        // duplicates and disorder still canonicalise.
        #expect(canonicalSetElements([.int(1), .int(2), .int(3)])
            == [.int(1), .int(2), .int(3)])
        #expect(canonicalSetElements([.int(3), .int(1), .int(3)])
            == [.int(1), .int(3)])
        #expect(canonicalSetElements(
            [.string("a"), .string("b")])
            == [.string("a"), .string("b")])
        #expect(canonicalSetElements(
            [.modelValue("n1"), .modelValue("n2")])
            == [.modelValue("n1"), .modelValue("n2")])
        #expect(canonicalSetElements([.bool(false), .bool(true)])
            == [.bool(false), .bool(true)])
        // Sets of sets (YoYo's edge sets, SlidingPuzzles'
        // pieces): canonical input is unchanged, a duplicate
        // still merges, disorder still sorts by size then
        // contents.
        let piece: Value = .set([.array([.int(0), .int(0)]),
                                  .array([.int(0), .int(1)])])
        let single: Value = .set([.array([.int(1), .int(3)])])
        #expect(canonicalSetElements([single, piece])
            == [single, piece])
        #expect(canonicalSetElements([piece, single, piece])
            == [single, piece])
        // Cross-representation duplicates still merge: a
        // tuple and the equal function are one set element.
        let tuple: Value = .array([.int(1), .int(2)])
        let function: Value = .dictionary([
            DictionaryEntry(key: .int(1), value: .int(1)),
            DictionaryEntry(key: .int(2), value: .int(2)),
        ])
        #expect(canonicalSetElements([tuple, function]).count == 1)
        #expect(canonicalSetElements([function, tuple]).count == 1)
        // Optional promotion is an equality reading, not a
        // canonicalisation merge: both spellings stay.
        #expect(canonicalSetElements(
            [.optional(.int(3)), .int(3)]).count == 2)
    }

    @Test func sortedDictionaryEntriesKeepsOrder() {
        let sorted: [DictionaryEntry] = [
            DictionaryEntry(key: .string("phase"),
                            value: .string("down")),
            DictionaryEntry(key: .string("sndr"), value: .int(1)),
            DictionaryEntry(key: .string("val"), value: .int(2)),
        ]
        #expect(sortedDictionaryEntries(sorted) == sorted)
        let shuffled = [sorted[2], sorted[0], sorted[1]]
        #expect(sortedDictionaryEntries(shuffled) == sorted)
        // Equal keys keep input order (stable), as before.
        let equalKeys: [DictionaryEntry] = [
            DictionaryEntry(key: .string("a"), value: .int(1)),
            DictionaryEntry(key: .string("a"), value: .int(2)),
        ]
        #expect(sortedDictionaryEntries(equalKeys) == equalKeys)
    }

    @Test func validateComparableElementsStillRejects() throws {
        // Comparable domains validate; incomparable adjacent
        // elements still throw, including nested in sets and
        // records reached only after a differing component.
        try validateComparableElements([.int(1), .int(2)])
        try validateComparableElements([
            .set([.int(1)]), .set([.int(1), .int(2)]),
        ])
        #expect(throws: TLAError.self) {
            try validateComparableElements([.int(1), .string("a")])
        }
        #expect(throws: TLAError.self) {
            try validateComparableElements([
                .set([.int(1), .string("a")]),
                .set([.int(1), .string("b")]),
            ])
        }
        #expect(throws: TLAError.self) {
            try checkComparable(
                .set([.int(1), .string("a")]),
                .set([.int(1), .string("b")]))
        }
    }

    // MARK: Name collection and substitution

    @Test func namesAppearingCollectsEveryName() {
        // Identifiers, call names, binder names, LET names
        // and parameters, lambda parameters.
        let source = """
            ---- MODULE M ----
            EXTENDS Integers
            Op(x) == LET y == x + z IN \\E w \\in S : F(w, y)
            ====
            """
        var parser = try! TLAParser(source: source)
        let module = try! parser.parseModule()
        let body = module.definitions.first { $0.name == "Op" }!.body
        #expect(namesAppearing(in: body)
            == ["x", "y", "z", "w", "S", "F"])
    }

    @Test func substitutingReachesMemberAccessBase() {
        // `local.0` carries the base name in memberAccess,
        // not an identifier; the relevance scan must count
        // it or the substitution is dropped as irrelevant
        // (the Slice 96 tuple test's crash).
        let access = Expr(
            .memberAccess(typeName: "local", caseName: "0"),
            line: 1)
        #expect(namesAppearing(in: access).contains("local"))
        let replaced = substituting(
            access,
            assignments: [
                (name: "local",
                 value: Expr(.identifier("next"), line: 1))
            ])
        #expect(replaced.kind == .member(
            base: Expr(.identifier("next"), line: 1), name: "0"))
    }

    @Test func substitutingStillAvoidsCapture() throws {
        // Substituting a value mentioning `block` under a
        // LET binding `block` renames the binder instead of
        // capturing (NanoBlockchain's shape).
        let source = """
            ---- MODULE M ----
            EXTENDS Integers
            Op == LET block == 1 IN block + signedBlock
            ====
            """
        var parser = try TLAParser(source: source)
        let module = try parser.parseModule()
        let body = module.definitions.first { $0.name == "Op" }!.body
        let substituted = substituting(body, assignments: [
            (name: "signedBlock",
             value: Expr(.identifier("block"), line: 1)),
        ])
        let names = namesAppearing(in: substituted)
        #expect(names.contains("block"))
        #expect(names.contains { $0.hasPrefix("block__subst") })
        // No capture needed, no rename: the binder keeps its
        // name when the value mentions nothing it binds.
        let plain = substituting(body, assignments: [
            (name: "signedBlock",
             value: Expr(.identifier("other"), line: 1)),
        ])
        #expect(!namesAppearing(in: plain)
            .contains { $0.hasPrefix("block__subst") })
    }

    @Test func triviallyComparableStructuralPairs() throws {
        // Edge sets and message records compare without the
        // full walk; incomparable shapes still fall back to
        // checkComparable and throw there.
        #expect(areTriviallyComparable(
            .set([.int(1), .int(2)]), .set([.int(1), .int(3)])))
        let down: Value = .dictionary([
            DictionaryEntry(key: .string("phase"),
                            value: .string("down")),
            DictionaryEntry(key: .string("sndr"), value: .int(1)),
            DictionaryEntry(key: .string("val"), value: .int(2)),
        ])
        let up: Value = .dictionary([
            DictionaryEntry(key: .string("phase"),
                            value: .string("up")),
            DictionaryEntry(key: .string("sndr"), value: .int(1)),
            DictionaryEntry(key: .string("reply"),
                            value: .string("yes")),
            DictionaryEntry(key: .string("prune"),
                            value: .bool(false)),
        ])
        #expect(areTriviallyComparable(down, up))
        #expect(areTriviallyComparable(.set([down]), .set([up])))
        #expect(!areTriviallyComparable(
            .set([.int(1), .string("a")]),
            .set([.int(1), .string("b")])))
        #expect(throws: TLAError.self) {
            try checkComparable(
                .set([.int(1), .string("a")]),
                .set([.int(1), .string("b")]))
        }
    }

    @Test func undirectedGraphComponentsByReachability() throws {
        // The bundled ConnectedComponents / AreConnectedIn
        // are reachability closures; they must give the
        // maximal-connected-subset reading on disconnected,
        // empty, and loop-edge graphs.
        let source = """
            ---- MODULE Graphs ----
            EXTENDS UndirectedGraphs
            G1 == [node |-> {1, 2, 3, 4},
                   edge |-> {{1, 2}, {2, 3}}]
            G2 == [node |-> {}, edge |-> {}]
            G3 == [node |-> {1, 2}, edge |-> {{1}}]
            ASSUME ConnectedComponents(G1) = {{1, 2, 3}, {4}}
            ASSUME ConnectedComponents(G2) = {}
            ASSUME ConnectedComponents(G3) = {{1}, {2}}
            ASSUME AreConnectedIn(1, 3, G1)
            ASSUME ~AreConnectedIn(1, 4, G1)
            ASSUME AreConnectedIn(1, 1, G1)
            ASSUME ~AreConnectedIn(9, 9, G1)
            ASSUME IsStronglyConnected(
                [node |-> {1, 2}, edge |-> {{1, 2}}])
            ASSUME ~IsStronglyConnected(G1)
            ====
            """
        let result = try checkTLA(
            source: source, config: "", maxStates: 10_000)
        #expect(result == .noViolationExhausted(exploredStates: 0))
    }

    // MARK: End-to-end shapes from the timeout models

    @Test func gameOfLifeShapeChecks() throws {
        // A small GameOfLife: recursive Sum over a lazy
        // function-constructor argument reading state, LET
        // bindings per score, function-set TypeOK.
        let source = """
            ---- MODULE Life ----
            EXTENDS Integers
            CONSTANT N
            VARIABLE grid
            Pos == {<<x, y>> : x, y \\in 1..N}
            TypeOK == grid \\in [Pos -> BOOLEAN]
            RECURSIVE Sum(_, _)
            Sum(f, S) == IF S = {} THEN 0
                         ELSE LET x == CHOOSE x \\in S : TRUE
                              IN f[x] + Sum(f, S \\ {x})
            sc[<<x, y>> \\in (0..N+1) \\X (0..N+1)] ==
                CASE \\/ x = 0 \\/ y = 0 \\/ x > N \\/ y > N
                     \\/ ~grid[<<x, y>>] -> 0
                     [] OTHER -> 1
            score(p) == LET nbrs == {x \\in {-1,0,1} \\X {-1,0,1} :
                                     x /= <<0, 0>>}
                            points == {<<p[1]+x, p[2]+y>> :
                                       <<x, y>> \\in nbrs}
                        IN Sum(sc, points)
            Init == grid \\in [Pos -> BOOLEAN]
            Next == grid' = [p \\in Pos |->
                        IF (grid[p] /\\ score(p) \\in {2, 3})
                           \\/ (~grid[p] /\\ score(p) = 3)
                        THEN TRUE ELSE FALSE]
            Spec == Init /\\ [][Next]_grid
            ====
            """
        let config = """
            CONSTANT N = 2
            INVARIANT TypeOK
            SPECIFICATION Spec
            """
        let result = try checkTLA(
            source: source, config: config,
            maxStates: 10_000, checkDeadlock: true)
        #expect(result == .noViolationExhausted(exploredStates: 16))
    }

    @Test func transitiveClosureShapeChecks() throws {
        // TC1/TC2 agreement over all relations on 0..2, the
        // ASSUME shape TransitiveClosure checks at load.
        let source = """
            ---- MODULE TC ----
            EXTENDS Integers, Sequences, FiniteSets
            Support(R) == {r[1] : r \\in R} \\cup {r[2] : r \\in R}
            TC1(R) ==
              LET BoundedSeq(S, n) == UNION {[1..i -> S] : i \\in 0..n}
                  S == Support(R)
              IN {<<s, t>> \\in S \\X S :
                    \\E p \\in BoundedSeq(S, Cardinality(S)+1) :
                        /\\ Len(p) > 1
                        /\\ p[1] = s
                        /\\ p[Len(p)] = t
                        /\\ \\A i \\in 1..(Len(p)-1) :
                             <<p[i], p[i+1]>> \\in R}
            R ** T == LET SR == Support(R)
                          ST == Support(T)
                      IN {<<r, t>> \\in SR \\X ST :
                            \\E s \\in SR \\cap ST :
                                (<<r, s>> \\in R) /\\ (<<s, t>> \\in T)}
            TC2(R) ==
              LET C[n \\in Nat] == IF n = 0 THEN R
                                   ELSE C[n-1] \\cup (C[n-1] ** R)
              IN IF R = {} THEN {}
                 ELSE C[Cardinality(Support(R)) - 1]
            ASSUME \\A N \\in 0..2 :
                      \\A R \\in SUBSET ((1..N) \\X (1..N)) :
                          TC1(R) = TC2(R)
            ====
            """
        let result = try checkTLA(
            source: source, config: "", maxStates: 10_000)
        #expect(result == .noViolationExhausted(exploredStates: 0))
    }
}
