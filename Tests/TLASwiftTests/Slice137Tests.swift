import Testing
@testable import TLASwift

/// Slice 137: remaining timeout performance.
/// GameOfLife's `Sum` reaches `CHOOSE x \in S : TRUE`
/// once per neighbour point, and the scalar CHOOSE
/// path materialised every binder combination before
/// testing the first witness; MCCRDT's EXCEPT and
/// function lookups scan model-value keys through a
/// nested closure per entry, and binder domains
/// revalidate scalar elements through the generic
/// comparability walk. These tests pin the semantics
/// the faster paths must keep: CHOOSE order and
/// normalisation failures, set-difference failure
/// order, EXCEPT on present and absent keys, scalar
/// domain validation, and LET captures reading the
/// current state on every evaluation.
struct Slice137Tests {
    private func expectHolds(
        _ test: String, extends: String = "Naturals, TLC"
    ) throws {
        let result = try checkTLA(
            source: """
                ---- MODULE Slice137Case ----
                EXTENDS \(extends)
                \(test)
                VARIABLE conformance_state
                Init == conformance_state = TRUE
                Next == UNCHANGED conformance_state
                Inv == conformance_state /\\ Test
                ====
                """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 1),
            "\(test) gave \(result)")
    }

    private func expectCrashes(
        _ test: String, extends: String = "Naturals, TLC"
    ) throws {
        let result = try checkTLA(
            source: """
                ---- MODULE Slice137Case ----
                EXTENDS \(extends)
                \(test)
                VARIABLE conformance_state
                Init == conformance_state = TRUE
                Next == UNCHANGED conformance_state
                Inv == conformance_state /\\ Test
                ====
                """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        #expect(result.isCrash, "\(test) gave \(result)")
    }

    @Test func chooseScalarWitnessOrder() throws {
        // The first witness in CHOOSE order wins, as
        // with the materialised combinations.
        try expectHolds(
            "Test == (CHOOSE x \\in {<<2, 1>>, <<1, 2>>} : TRUE)"
                + " = <<1, 2>>",
            extends: "Naturals, Sequences")
        try expectHolds(
            "Test == (CHOOSE x \\in {3, 1, 2} : x > 1) = 2")
    }

    @Test func chooseScalarFailures() throws {
        // Normalising the domain fails before any
        // witness test, and a body with no witness (or
        // a non-Bool body) is an evaluation failure.
        try expectCrashes(
            "Test == (CHOOSE x \\in {1, \"a\"} : TRUE) = 1",
            extends: "Integers")
        try expectCrashes(
            "Test == (CHOOSE x \\in {1, 2} : x > 5) = 1")
        try expectCrashes(
            "Test == (CHOOSE x \\in {1, 2} : x) = 1")
    }

    @Test func scalarTupleSetDifference() throws {
        // The Sum recursion shape: removing the chosen
        // point from the remaining points.
        try expectHolds(
            "Test == ({<<1, 2>>, <<2, 1>>, <<3, 3>>}"
                + " \\ {<<2, 1>>}) = {<<1, 2>>, <<3, 3>>}",
            extends: "Naturals, Sequences")
        try expectHolds(
            "Test == ({<<1, 2>>} \\ {<<9, 9>>})"
                + " = {<<1, 2>>}",
            extends: "Naturals, Sequences")
    }

    @Test func setDifferenceFailureOrder() throws {
        // Membership is tested for every element, so
        // an incomparable element after the removed
        // one still fails.
        try expectCrashes(
            "Test == ({1, \"a\"} \\ {1}) = {\"a\"}",
            extends: "Integers")
    }

    @Test func exceptPresentAndAbsentKeys() throws {
        try expectHolds(
            "Test == [[a |-> [a |-> 1, b |-> 2],"
                + " b |-> [a |-> 3, b |-> 4]]"
                + " EXCEPT ![\"b\"][\"a\"] = @ + 10]"
                + " = [a |-> [a |-> 1, b |-> 2],"
                + " b |-> [a |-> 13, b |-> 4]]")
        // TLC warns and leaves the value unchanged
        // when the EXCEPT key is outside the domain.
        try expectHolds(
            "Test == [[a |-> 1] EXCEPT ![\"b\"] = 2]"
                + " = [a |-> 1]")
    }

    @Test func scalarDomainValidation() throws {
        // One-kind scalar domains and scalar-tuple
        // domains validate; mixed kinds do not.
        try validateComparableElements(
            [.modelValue("n1"), .modelValue("n2")])
        try validateComparableElements(
            [.int(1), .int(2), .int(3)])
        try validateComparableElements(
            [.array([.int(1), .int(2)]),
             .array([.int(2), .int(1)])])
        #expect(throws: TLAError.self) {
            try validateComparableElements(
                [.int(1), .string("a")])
        }
        #expect(throws: TLAError.self) {
            try validateComparableElements(
                [.bool(true), .int(1)])
        }
    }

    @Test func letCaptureReadsCurrentState() throws {
        // A LET binding capturing a state variable
        // reads the current value at every evaluation,
        // however the capture names are cached.
        let result = try checkTLA(source: """
            ---- MODULE LetCapture ----
            EXTENDS Naturals
            VARIABLES x
            F(n) == LET g == x + n IN g + g
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            Inv == F(1) = 2 * (x + 1)
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 3),
            "gave \(result)")
    }
}
