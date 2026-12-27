import Testing
@testable import TLASwift

/// Slice 149: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng,
/// release): MCCRDT 6,000 states -- EXCEPT
/// evaluation 63% inclusive, retain/release
/// about 25% combined plus the deinit slow
/// path, scalar-key search about 5%, the
/// environment index scan and typed-model-value
/// tests among the callers; GameOfLife N=3
/// repeated -- retain/release about 34%
/// combined plus the deinit slow path, with
/// canonicalisation, CHOOSE ordering, and
/// comparability validation walking the same
/// neighbour-point tuples per cell per state.
/// These tests pin the semantics the slice's
/// fast paths must keep: typed model values
/// compare by their type byte (including the
/// grapheme edge cases), an int-pair set is
/// canonical exactly when strictly increasing,
/// CHOOSE over int pairs picks the first and a
/// mixed bool/int tuple domain keeps the
/// general paths, set difference over int-pair and
/// bool-tuple sets, a binder shadowing a
/// constructor operator reads the bound value
/// at a nested index, and a binder over a
/// bound `Nat` enumerates while an unbound one
/// still fails.
struct Slice149Tests {
    private func pair(_ x: Int, _ y: Int) -> Value {
        .array([.int(x), .int(y)])
    }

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

    @Test func typedModelValueTypeByteDecisions() {
        #expect(typedModelValueTypeByte("a_x")
            == UInt8(ascii: "a"))
        #expect(typedModelValueTypeByte("a_1")
            == UInt8(ascii: "a"))
        #expect(typedModelValueTypeByte("b_12")
            == UInt8(ascii: "b"))
        // Untyped spellings: no underscore at
        // position 1, or nothing after it.
        #expect(typedModelValueTypeByte("n1") == nil)
        #expect(typedModelValueTypeByte("ab_1") == nil)
        #expect(typedModelValueTypeByte("a_") == nil)
        #expect(typedModelValueTypeByte("") == nil)
        // Grapheme edges: a non-ASCII tail still
        // counts graphemes, so a combining mark
        // after the underscore is not typed.
        #expect(typedModelValueTypeByte("a_\u{e9}")
            == UInt8(ascii: "a"))
        #expect(typedModelValueTypeByte("a_\u{301}")
            == nil)
        #expect(typedModelValueTypeByte("\u{e9}_x")
            == nil)
    }

    @Test func typedModelValueComparability() throws {
        // Same type compares, different types and
        // typed-against-ordinary fail, untyped
        // compares unequal to anything.
        try checkComparable(
            .modelValue("a_x"), .modelValue("a_y"))
        #expect(throws: TLAError.self) {
            try checkComparable(
                .modelValue("a_x"), .modelValue("b_y"))
        }
        #expect(throws: TLAError.self) {
            try checkComparable(.modelValue("a_x"), .int(1))
        }
        try checkComparable(.modelValue("n1"), .int(1))
        try validateComparableElements([
            .modelValue("a_x"), .modelValue("a_y"),
            .modelValue("n1"),
        ])
        #expect(throws: TLAError.self) {
            try validateComparableElements([
                .modelValue("a_x"), .modelValue("b_y"),
            ])
        }
        #expect(areTriviallyComparable(
            .modelValue("a_x"), .modelValue("a_y")))
        #expect(!areTriviallyComparable(
            .modelValue("a_x"), .modelValue("b_y")))
        #expect(areTriviallyComparable(
            .modelValue("n1"), .modelValue("a_y")))
        // The equality-path comparison splits on
        // the first underscore whatever its
        // position, unlike the typed test above.
        try checkModelValueComparison(
            .modelValue("n1"), .modelValue("n2"))
        try checkModelValueComparison(
            .modelValue("ab_x"), .modelValue("ab_y"))
        #expect(throws: TLAError.self) {
            try checkModelValueComparison(
                .modelValue("ab_x"), .modelValue("cd_y"))
        }
    }

    @Test func canonicalIntPairSetShape() {
        #expect(isCanonicalIntPairSet([]))
        #expect(isCanonicalIntPairSet([pair(1, 2)]))
        #expect(isCanonicalIntPairSet([
            pair(1, 1), pair(1, 2), pair(2, 1),
        ]))
        // Equal or disordered adjacent pairs are
        // not canonical.
        #expect(!isCanonicalIntPairSet([
            pair(1, 2), pair(1, 2),
        ]))
        #expect(!isCanonicalIntPairSet([
            pair(2, 1), pair(1, 2),
        ]))
        #expect(!isCanonicalIntPairSet([
            pair(1, 2), pair(1, 1),
        ]))
        // Bool leaves and other shapes are not
        // int pairs, however ordered.
        #expect(!isCanonicalIntPairSet([
            .array([.bool(false), .int(1)]),
            .array([.bool(true), .int(1)]),
        ]))
        #expect(!isCanonicalIntPairSet([
            pair(1, 2), .int(3),
        ]))
        #expect(!isCanonicalIntPairSet([.int(3)]))
    }

    @Test func chooseOverIntPairSet() throws {
        // GameOfLife's Sum shape: CHOOSE over a
        // neighbour-point set picks the canonical
        // first, whatever order the literal wrote.
        try expectExhausted(
            """
            ---- MODULE Slice149ChoosePairs ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == x = <<1, 2>>
            Init == x = CHOOSE p \\in
                ({<<2, 1>>, <<1, 2>>, <<1, 1>>}
                    \\ {<<1, 1>>}) :
                TRUE
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 1)
    }

    @Test func chooseOverMixedTupleSet() throws {
        // A mixed bool/int tuple domain is not an
        // int-pair domain, so it keeps the general
        // validation and ordering paths; the
        // canonical first (bool rank below int)
        // is the witness, as before.
        try expectExhausted(
            """
            ---- MODULE Slice149ChooseMixed ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == x = <<TRUE>>
            Init == x = CHOOSE p \\in
                {<<1>>, <<TRUE>>} : TRUE
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 1)
    }

    @Test func setMinusTupleSets() throws {
        try expectExhausted(
            """
            ---- MODULE Slice149SetMinus ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == x =
                {<<1, 1>>, <<2, 1>>}
            Init == x =
                {<<1, 1>>, <<1, 2>>, <<2, 1>>}
                    \\ {<<1, 2>>}
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 1)
        // An absent int pair leaves the set
        // itself; a bool-tuple set keeps the
        // general path's result.
        try expectExhausted(
            """
            ---- MODULE Slice149SetMinusAbsent ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == x =
                {<<FALSE, 2>>}
            Init == (x = {<<FALSE, 2>>})
                /\\ ({<<1, 1>>} \\ {<<9, 9>>}
                    = {<<1, 1>>})
                /\\ ({<<TRUE, 1>>, <<FALSE, 2>>}
                    \\ {<<TRUE, 1>>}
                    = {<<FALSE, 2>>})
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 1)
    }

    @Test func binderShadowingConstructorOperator() throws {
        // A binder binding `f` to a plain function
        // shadows the constructor operator `f` at
        // a nested index: the bound value decides,
        // not the operator's constructor body.
        try expectExhausted(
            """
            ---- MODULE Slice149ShadowConstructor ----
            EXTENDS Naturals
            VARIABLE x
            f == [i \\in {1} |-> [j \\in {1} |-> 99]]
            TypeOK == x = TRUE
            Init == x =
                (\\E f \\in
                    {[i \\in {1} |->
                        [j \\in {1} |-> 7]]} :
                    f[1][1] = 7)
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 1)
        // The unshadowed operator still applies
        // lazily at a nested index.
        try expectExhausted(
            """
            ---- MODULE Slice149LazyConstructor ----
            EXTENDS Naturals
            VARIABLE x
            f == [i \\in {1} |-> [j \\in {1} |-> 99]]
            TypeOK == x = 99
            Init == x = f[1][1]
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 1)
    }

    @Test func binderOverBoundAndUnboundNat() throws {
        // A LET-bound Nat enumerates; the binder
        // domain check must not reject a bound
        // name.
        try expectExhausted(
            """
            ---- MODULE Slice149BoundNat ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == x = TRUE
            Init == x = LET Nat == {1, 2} IN
                (\\E n \\in Nat : n = 2)
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 1)
        // An unbound Nat binder still fails
        // instead of enumerating.
        #expect(throws: TLAError.self) {
            _ = try checkTLA(
                source: """
                ---- MODULE Slice149UnboundNat ----
                EXTENDS Naturals
                VARIABLE x
                TypeOK == x = TRUE
                Init == x = (\\E n \\in Nat : n = 2)
                Next == UNCHANGED x
                Spec == Init /\\ [][Next]_x
                ====
                """,
                config: "SPECIFICATION Spec\n"
                    + "INVARIANT TypeOK\n")
        }
    }
}
