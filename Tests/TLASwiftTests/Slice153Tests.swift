import Testing
@testable import TLASwift

/// Slice 153: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng,
/// release): MCCRDT 6,000 states --
/// retain/release about 24% combined plus the
/// deinit slow path, EXCEPT/control evaluation
/// 65% inclusive; GameOfLife N=3 repeated --
/// retain/release about 34% combined, with the
/// boolean-chain, LET-install, and operator-call
/// paths among the retain callers. The boolean
/// chain re-walked its left spine copying every
/// node before evaluating, and bound both
/// operands before a short-circuit could spare
/// the right one; `CHOOSE x \in S : TRUE`
/// (GameOfLife's Sum, once per neighbour point)
/// bound the first candidate and evaluated the
/// literal body through the general path; LET
/// evaluation rebuilt its binding-id array per
/// evaluation; and every
/// operator call normalised its result through
/// the declared return type even where that type
/// is a scalar the normaliser returns unchanged.
/// These tests pin the semantics those paths
/// must keep.
struct Slice153Tests {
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

    @Test func chooseLiteralBodyWitnessOrder() throws {
        // The first candidate in CHOOSE order wins
        // for a literal TRUE body, for scalar and
        // tuple domains alike.
        try expectExhausted(
            """
            ---- MODULE ChooseTrue ----
            EXTENDS Integers, Sequences
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                /\\ (CHOOSE x \\in {3, 1, 2} : TRUE) = 1
                /\\ (CHOOSE x \\in {<<2, 1>>, <<1, 2>>} : TRUE)
                        = <<1, 2>>
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func chooseLiteralBodyFailures() throws {
        // A literal FALSE body has no witness, an
        // empty domain has none either, and an
        // incomparable domain still fails before
        // any witness is returned.
        try expectCrash(
            """
            ---- MODULE ChooseFalse ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == (CHOOSE x \\in {1, 2} : FALSE) = 1
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "CHOOSE has no witness")
        try expectCrash(
            """
            ---- MODULE ChooseEmpty ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == (CHOOSE x \\in {} : TRUE) = 1
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "CHOOSE has no witness")
        try expectCrash(
            """
            ---- MODULE ChooseIncomparable ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == (CHOOSE x \\in {1, "a"} : TRUE) = 1
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "compare")
    }

    @Test func chooseLiteralBodyShadowingRestored() throws {
        // The binder shadows the state variable
        // inside the CHOOSE and the outer binding
        // reads again after it.
        try expectExhausted(
            """
            ---- MODULE ChooseShadow ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 7
            Next == UNCHANGED g
            TypeOK ==
                /\\ (CHOOSE g \\in {1, 2} : TRUE) = 1
                /\\ g = 7
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func booleanChainShortCircuit() throws {
        // A deciding left operand spares the right
        // one, including its failures, in both
        // chain shapes and nested mixes. The mixes
        // are parenthesised: SANY rejects adjacent
        // /\ and \/ (both precedence 3) as
        // ambiguous, as slice 157 now does too.
        try expectExhausted(
            """
            ---- MODULE ChainShort ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                /\\ (FALSE /\\ (1 \\div 0 = 0))
                = FALSE
                /\\ (TRUE \\/ (1 \\div 0 = 0))
                /\\ ((TRUE /\\ FALSE) \\/ TRUE)
                /\\ ~((FALSE \\/ FALSE) /\\ TRUE)
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func booleanChainNonBoolOperand() throws {
        try expectCrash(
            """
            ---- MODULE ChainNonBool ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == (g = 0) /\\ (g + 1)
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "requires Bool")
        try expectCrash(
            """
            ---- MODULE ChainNonBoolOr ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == (g = 1) \\/ (g + 1)
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "requires Bool")
    }

    @Test func booleanChainLongSpine() throws {
        // Past the recursive spine cap the array
        // form decides the same chain, in order.
        let conjuncts = (0..<80).map { _ in "TRUE" }
            .joined(separator: " /\\ ")
        let disjuncts = (0..<80).map { _ in "FALSE" }
            .joined(separator: " \\/ ")
        try expectExhausted(
            """
            ---- MODULE ChainLong ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                /\\ (\(conjuncts))
                /\\ ~(\(disjuncts))
                /\\ ~(\(conjuncts) /\\ FALSE)
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func letBindingsKeepScope() throws {
        // Parameterised and sibling-reading LET
        // bindings (MCCRDT's Max, GameOfLife's
        // points) resolve as written, and the
        // outer names read again after the LET.
        try expectExhausted(
            """
            ---- MODULE LetScope ----
            EXTENDS Integers
            VARIABLE g
            Max(a, b) == IF a > b THEN a ELSE b
            Init == g = 7
            Next == UNCHANGED g
            TypeOK ==
                /\\ (LET Max(a, b) ==
                        IF a > b THEN a ELSE b
                        base == 3
                     IN Max(base, g)) = 7
                /\\ (LET g == 1
                        h == g + 1
                     IN h) = 2
                /\\ g = 7
                /\\ Max(1, 2) = 2
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func operatorReturnNormalisationKept() throws {
        // A helper whose declared return type wraps
        // its result (an optional) still
        // normalises; a scalar return is unchanged.
        let result = try check(
            source: """
                var pending: Int? = nil
                var count = 0
                func maybe() -> Int? { 3 }
                func plain() -> Int { 4 }
                func assign() {
                    pending = maybe()
                    count = plain()
                }
                func small() -> Bool {
                    count <= 4
                }
                """,
            moduleName: "Normalise", maxStates: 10)
        #expect(
            result == .noViolationExhausted(
                exploredStates: 2),
            "gave \(result)")
    }
}
