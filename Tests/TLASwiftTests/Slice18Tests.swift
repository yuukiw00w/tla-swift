import Testing
@testable import TLASwift

/// Eighteenth slice: the 74 verdict differences in the 900-test
/// corpus batch, classified and reduced. The frequent shapes were
/// TLC's 32-bit integer overflow, comparison of incomparable
/// values (an evaluation failure in TLC, not FALSE), laziness
/// around EXCEPT/DOMAIN over infinite domains, and TLCGet's
/// "spec"/"action" registers. Each `Test == ...` is checked as an
/// invariant over a dummy variable, as the corpus harness does.
struct Slice18Tests {
    private func checkExpression(
        _ test: String, extends: String = "Integers, Sequences, FiniteSets, TLC"
    ) throws -> CheckResult {
        try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS \(extends)
                CONSTANTS t_1, mv
                \(test)
                VARIABLE conformance_state
                Init == conformance_state = TRUE
                Next == UNCHANGED conformance_state
                Inv == conformance_state /\\ Test
                ====
                """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n"
                + "CONSTANTS t_1 = t_1, mv = mv\n"
        )
    }

    private func expectHolds(
        _ test: String, extends: String = "Integers, Sequences, FiniteSets, TLC"
    ) throws {
        let result = try checkExpression(test, extends: extends)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "\(test) gave \(result)")
    }

    private func expectCrashes(
        _ test: String, extends: String = "Integers, Sequences, FiniteSets, TLC"
    ) throws {
        let result = try checkExpression(test, extends: extends)
        guard case .crashed = result else {
            Issue.record("\(test) gave \(result), expected a crash")
            return
        }
    }

    // MARK: 32-bit integer overflow (TLC semantics)

    @Test func arithmeticOverflowIsACrash() throws {
        try expectCrashes("Test == 2000000000 + 2000000000 = 0")
        try expectCrashes("Test == 0 - (-2147483647 - 1) = 0")
        try expectCrashes("Test == -65536 * 32768 = 0")
        try expectCrashes("Test == -(-2147483647 - 1) = 0")
        try expectCrashes(
            "Test == (0 - 2147483647 - 1) \\div (0 - 1) = 0")
        // In-range arithmetic is unchanged.
        try expectHolds("Test == 2147483647 - 1 = 2147483646")
        try expectHolds("Test == (0 - 2147483647 - 1) = -2147483647 - 1")
    }

    @Test func literalTooBigIsRejected() {
        #expect(throws: TLAError.self) {
            _ = try checkExpression("Test == 2147483648 = 0")
        }
    }

    @Test func cardinalityOverflowIsACrash() throws {
        try expectCrashes(
            "Test == Cardinality([1..32 -> {1, 2}]) = 0",
            extends: "FiniteSets, Naturals")
    }

    // MARK: Incomparable values

    @Test func equalityOfIncomparableValuesCrashes() throws {
        try expectCrashes("Test == TRUE # 1")
        try expectCrashes("Test == 1 = t_1")
        try expectCrashes("Test == (1 :> 1) = [a |-> 1]")
        // Comparable equality still decides.
        try expectHolds("Test == 1 # 2 /\\ TRUE = TRUE /\\ \"a\" # \"b\"")
        try expectHolds("""
            Test == Int # mv /\\ Nat # mv
            """)
    }

    @Test func membershipOfIncomparableProbeCrashes() throws {
        try expectCrashes("Test == \"a\" \\in {1, 2}")
        try expectCrashes("Test == \"a\" \\in 1..2")
        try expectCrashes("Test == [a |-> 1] \\in {1} \\X {2}")
        try expectCrashes("Test == 1 \\in SUBSET {1}")
        try expectCrashes("""
            Test == t_1 \\in STRING
            """, extends: "TLC")
        try expectCrashes(
            "Test == <<1, \"a\">> \\notin [1..2 -> 1..2]",
            extends: "Naturals")
        // A tuple is a function on 1..n.
        try expectHolds(
            "Test == <<1, 2>> \\in [1..2 -> Nat] "
                + "/\\ <<1, 2>> \\in [{1, 2} -> Nat]",
            extends: "Naturals")
    }

    @Test func normalizingIncomparableSetCrashes() throws {
        try expectCrashes(
            "Test == Cardinality({(1 :> 1), (\"a\" :> 1)}) = 2",
            extends: "FiniteSets, TLC")
        try expectCrashes(
            "Test == Cardinality({[a |-> 1], [a |-> \"x\"]}) = 2",
            extends: "FiniteSets, TLC")
        try expectCrashes(
            "Test == Permutations({1, \"a\"}) = {}", extends: "TLC, Naturals")
        try expectCrashes(
            "Test == ToString({1, \"a\"}) = \"\"", extends: "TLC, Naturals")
        try expectCrashes(
            "Test == ((1 :> 2) @@ (\"a\" :> 3))[\"a\"] = 3",
            extends: "TLC")
    }

    // MARK: EXCEPT and DOMAIN laziness

    @Test func exceptOutsideDomainLeavesValueUnchanged() throws {
        try expectHolds("Test == [[a |-> 1] EXCEPT !.b = 0] = [a |-> 1]")
        try expectHolds("Test == [<<1>> EXCEPT ![5] = 0] = <<1>>")
        try expectHolds(
            "Test == [[x \\in Nat |-> x] EXCEPT ![-1] = 0][1] = 1",
            extends: "Naturals")
    }

    @Test func exceptOnLazyFunction() throws {
        try expectHolds(
            "Test == [[x \\in Nat |-> <<x, x>>] EXCEPT ![1][2] = 7][1] "
                + "= <<1, 7>>",
            extends: "Naturals, Sequences")
        try expectHolds(
            "Test == [[x \\in Nat |-> <<x, x>>] EXCEPT "
                + "![1][1] = 5, ![1] = <<0, 0>>][1] = <<0, 0>>",
            extends: "Naturals, Sequences")
    }

    @Test func domainOfLazyFunction() throws {
        try expectHolds(
            "Test == 1 \\in DOMAIN [x \\in Nat |-> 1 \\div 0]",
            extends: "Naturals")
        try expectHolds(
            "Test == <<1, 5>> \\in DOMAIN [x \\in 1..2, y \\in Nat |-> 1 \\div 0]",
            extends: "Naturals")
        try expectHolds(
            "Test == ~ (-1 \\in DOMAIN [x \\in Nat |-> x])",
            extends: "Naturals")
    }

    @Test func subsetEqStopsAtFirstMiss() throws {
        try expectHolds(
            "Test == ~({0, 5} \\subseteq "
                + "{y \\in Nat : IF y = 5 THEN 1 \\div 0 = 0 ELSE FALSE})",
            extends: "Naturals")
    }

    @Test func hugeIntervalsWithoutEnumerating() throws {
        try expectHolds(
            "Test == ({1, 0} \\cap (1..2147483647)) = {1}",
            extends: "Naturals")
        try expectHolds(
            "Test == (1..2147483647) = (1..2147483647)",
            extends: "Naturals")
        try expectHolds(
            "Test == ~ ((1..2147483647) = (1..2147483646))",
            extends: "Naturals")
    }

    // MARK: CHOOSE ordering and laziness

    @Test func choosePrefersSmallerSet() throws {
        try expectHolds(
            "Test == (CHOOSE x \\in {{1, 2}, {3}} : TRUE) = {3}",
            extends: "Naturals")
    }

    @Test func chooseTupleBinderStopsAtWitness() throws {
        try expectHolds(
            "Test == (CHOOSE <<a, b>> \\in {<<1, 2>>, <<1, 2, 3>>} : TRUE) "
                + "= <<1, 2>>",
            extends: "Naturals, Sequences")
    }

    // MARK: TLCGet registers

    @Test func tlcGetSpecActionAndProperty() throws {
        try expectHolds(
            "Test == \"variables\" \\in DOMAIN TLCGet(\"spec\")",
            extends: "TLC")
        try expectHolds(
            "Test == TLCGet(\"action\").name = \"UnnamedAction\"",
            extends: "TLC")
        try expectHolds(
            "Test == TLCGet(\"-Dconformance.unset\") "
                + "= \"-Dconformance.unset\"",
            extends: "TLC")
    }

    // MARK: Standard-module edges

    @Test func standardModuleEdges() throws {
        try expectHolds(
            "Test == RandomSubset(1, {}) = {}", extends: "Randomization")
        try expectHolds(
            "Test == Len(\"a\\nb\") = 3", extends: "Sequences")
        try expectHolds(
            "Test == SubSeq(\"abc\", 3, 2) = \"\"", extends: "Sequences")
        try expectCrashes(
            "Test == SubSeq(<<1, 2>>, 3, 3) = <<>>", extends: "Sequences")
        // Assert evaluates its message argument even on TRUE.
        try expectCrashes(
            "Test == Assert(TRUE, 1 \\div 0)", extends: "TLC, Naturals")
    }

    // MARK: Corpus regressions the first cut introduced

    @Test func comparableChecksStopAtFirstDifference() throws {
        // Domains before values, tuples stop at the first
        // differing component, and only `x_rest` model values are
        // typed (t_ and ab_1 are not).
        try expectHolds(
            "Test == [x \\in {1} |-> \"a\"] # [x \\in {2} |-> 1]")
        try expectHolds(
            "Test == Cardinality({<<1, \"a\">>, <<2, 3>>}) = 2",
            extends: "FiniteSets")
        try expectHolds("Test == [a |-> 1] # <<>>")
        try expectHolds("Test == <<1, 2>> # [a |-> 1]")
        try expectHolds("Test == [i \\in {1, 3} |-> i] # <<1, 3>>")
        try expectHolds("Test == {1} \\X {2} # {1} \\X {2} \\X {3}")
        try expectHolds("Test == \"a\" \\in {\"a\", 1}")
        try expectHolds("Test == \"a\" \\in UNION {1..2, {\"a\"}}")
        try expectHolds(
            "Test == [i \\in 2..3 |-> i] \\notin {2} \\X {3}")
    }

    @Test func lazinessEdges() throws {
        try expectHolds("""
            F(a, b) == IF a THEN 1 ELSE b
            Test == F(TRUE, 1 \\div 0) = 1
            """)
        try expectHolds(
            "Test == LET f == [x \\in 1..2 |-> "
                + "IF x = 1 THEN 7 ELSE 1 \\div 0] IN f[1] = 7")
        try expectCrashes("Test == (SUBSET Nat) \\subseteq (SUBSET Nat)")
        try expectCrashes(
            "Test == SubSeq(\"abc\", 0, 1) = \"\"", extends: "Sequences")
    }

    @Test func semanticRejectionsMatchSANY() throws {
        // These are parse/semantic errors in SANY, not evaluation
        // failures or successes.
        #expect(throws: TLAError.self) {
            _ = try checkExpression("""
                Apply(f(_), a) == f(a)
                Test == Apply(LAMBDA x, y : x, 1) = 1
                """)
        }
        #expect(throws: TLAError.self) {
            _ = try checkExpression("""
                Apply(f(_), a) == f(a)
                Test == Apply(3, 1) = 1
                """)
        }
        #expect(throws: TLAError.self) {
            _ = try checkExpression("""
                RECURSIVE F(_, _)
                F(n) == n
                Test == F(1) = 1
                """)
        }
        try expectHolds(
            "Test == SubSeq(<<1>>, 0 - 1, 0 - 5) = <<>>",
            extends: "Sequences")
    }
}
