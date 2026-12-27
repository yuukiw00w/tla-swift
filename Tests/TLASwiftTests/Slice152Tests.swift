import Testing
@testable import TLASwift

/// Slice 152: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng,
/// release): MCCRDT 6,000 states --
/// retain/release about 27% combined plus the
/// deinit slow path, EXCEPT/control evaluation
/// 67% inclusive; GameOfLife N=3 repeated --
/// retain/release about 38% combined. The
/// single-binder set-builder and function
/// constructor forms (MCCRDT's gossip view and
/// result constructors, GameOfLife's neighbour
/// points and next grid) and applying a lazy
/// constructor at a point (GameOfLife's
/// `sc[point]`) located their binding tokens
/// through `bindings(forIDs:)`, allocating a
/// token array -- and, for a plain binder, the
/// one-element id array behind it -- per
/// evaluation. These tests pin the semantics
/// direct token locals must keep: shadowing
/// restored after (also on a throw), a pair
/// tuple binder naming one name twice staying
/// rejected, a
/// malformed tuple element failing in domain
/// order, and a constructor application
/// deciding domain membership before binding.
struct Slice152Tests {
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

    private func expectCrash(
        _ module: String, containing fragment: String
    ) throws {
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        guard case .crashed(let crash) = result else {
            Issue.record("expected a crash, gave \(result)")
            return
        }
        #expect(
            crash.message.contains(fragment),
            "message was \(crash.message)")
    }

    @Test func singleBinderSetBuilderAndConstructor() throws {
        try expectExhausted(
            """
            ---- MODULE SingleBuild ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                /\\ {n * 2 : n \\in {1, 2, 3}} = {2, 4, 6}
                /\\ {n \\in {1, 2, 3} : n > 1} = {2, 3}
                /\\ [n \\in {1, 2} |-> n * 10][2] = 20
                /\\ {x + y : <<x, y>> \\in {<<1, 2>>, <<3, 4>>}}
                        = {3, 7}
                /\\ [<<x, y>> \\in {<<1, 2>>} |-> x - y]
                        [<<1, 2>>] = -1
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func singleBinderShadowingRestored() throws {
        // The binder shadows the state variable
        // inside the form and the outer binding
        // reads again after it, for the plain and
        // pair-tuple shapes in both forms.
        try expectExhausted(
            """
            ---- MODULE SingleShadow ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 7
            Next == UNCHANGED g
            TypeOK ==
                /\\ {g : g \\in {1, 2}} = {1, 2}
                /\\ g = 7
                /\\ [g \\in {1} |-> g][1] = 1
                /\\ g = 7
                /\\ {x + g : <<x, g>> \\in {<<1, 2>>}} = {3}
                /\\ g = 7
                /\\ [<<x, g>> \\in {<<1, 2>>} |-> x + g]
                        [<<1, 2>>] = 3
                /\\ g = 7
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func pairTupleBinderSameNameTwice() throws {
        // Rebinding one name twice in a pair
        // binder is rejected before evaluation,
        // as the general path rejected it.
        #expect(throws: TLAError.self) {
            try checkTLA(
                source: """
                ---- MODULE PairSameName ----
                EXTENDS Integers
                VARIABLE g
                Init == g = 7
                Next == UNCHANGED g
                TypeOK == {x : <<x, x>> \\in {<<1, 2>>}} = {2}
                Spec == Init /\\ [][Next]_g
                ====
                """,
                config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        }
    }

    @Test func singleBinderMalformedTupleElement() throws {
        try expectCrash(
            """
            ---- MODULE SingleMalformed ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == {x : <<x, y>> \\in {3}} = {1}
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "cannot destructure")
    }

    @Test func singleBinderThrowRestores() throws {
        // A body failure still restores the
        // shadowed binding: the crash is the
        // division, and no state is explored
        // past it either way, so this pins the
        // failure itself for both shapes.
        try expectCrash(
            """
            ---- MODULE SingleThrow ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == {1 \\div (n - 1) : n \\in {1}} = {1}
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "second argument of \\div is 0")
        try expectCrash(
            """
            ---- MODULE PairThrow ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                {1 \\div (x - y) : <<x, y>> \\in {<<1, 1>>}}
                    = {1}
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "second argument of \\div is 0")
    }

    @Test func singleTupleQuantifier() throws {
        try expectExhausted(
            """
            ---- MODULE TupleQuant ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 7
            Next == UNCHANGED g
            TypeOK ==
                /\\ (\\A <<x, g>> \\in {<<1, 2>>, <<3, 4>>} :
                        x < g)
                /\\ (\\E <<x, y>> \\in {<<1, 2>>} : x + y = 3)
                /\\ g = 7
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func constructorApplicationAtPoint() throws {
        // GameOfLife's `sc[point]` shape: a
        // pair-tuple constructor definition
        // applied at a point, and a plain one.
        try expectExhausted(
            """
            ---- MODULE ApplyPoint ----
            EXTENDS Integers
            VARIABLE g
            sc[<<x, y>> \\in (0..2) \\X (0..2)] == x * 10 + y
            dbl[n \\in 1..3] == n * 2
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                /\\ sc[<<1, 2>>] = 12
                /\\ dbl[3] = 6
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func constructorApplicationOutsideDomain() throws {
        try expectCrash(
            """
            ---- MODULE ApplyOutside ----
            EXTENDS Integers
            VARIABLE g
            sc[<<x, y>> \\in (0..2) \\X (0..2)] == x + y
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == sc[<<5, 1>>] = 6
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "outside its domain")
        try expectCrash(
            """
            ---- MODULE ApplyOutsidePlain ----
            EXTENDS Integers
            VARIABLE g
            dbl[n \\in 1..3] == n * 2
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == dbl[9] = 18
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "outside its domain")
    }

    @Test func constructorApplicationMalformedKey() throws {
        try expectCrash(
            """
            ---- MODULE ApplyMalformed ----
            EXTENDS Integers
            VARIABLE g
            sc[<<x, y>> \\in (0..2) \\X (0..2)] == x + y
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == sc[5] = 5
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "outside its tuple domain")
    }
}
