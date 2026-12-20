import Foundation
import Testing
@testable import TLASwift

/// The eleventh slice: conformance-corpus expansion. The cases below
/// are the frequent gaps the corpus harness found in the first batch
/// (expressions / standard / checker from tla-ts's conformance suite),
/// reduced to small modules. Each `Test == ...` is checked the way
/// the harness checks an expression test: as an invariant over a
/// dummy state variable, so a false Test is a violation and an
/// evaluation error is a crash.
struct CorpusSliceTests {
    private func checkExpression(
        _ test: String, extends: String = "Integers, Sequences, FiniteSets, TLC"
    ) throws -> CheckResult {
        try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS \(extends)
                \(test)
                VARIABLE conformance_state
                Init == conformance_state = TRUE
                Next == UNCHANGED conformance_state
                Inv == conformance_state /\\ Test
                ====
                """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        )
    }

    private func expectHolds(
        _ test: String, extends: String = "Integers, Sequences, FiniteSets, TLC"
    ) throws {
        let result = try checkExpression(test, extends: extends)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "\(test) gave \(result)")
    }

    // MARK: TLC function operators :> and @@

    @Test func singletonFunctionAndMerge() throws {
        // TLC.tla: a :> b is [x \\in {a} |-> b]; f @@ g is f
        // overridden onto g's domain (f wins where both are defined).
        try expectHolds(#"Test == ("a" :> 1)["a"] = 1"#)
        try expectHolds(#"Test == DOMAIN ("a" :> 1) = {"a"}"#)
        try expectHolds(#"Test == (("a" :> 1) @@ ("b" :> 2))["b"] = 2"#)
        try expectHolds(#"Test == (("a" :> 1) @@ ("a" :> 2))["a"] = 1"#)
        // :> binds tighter than @@, as in SANY: this is two
        // singletons merged, not a singleton of a merge.
        try expectHolds(#"Test == ("a" :> 1 @@ "b" :> 2)["b"] = 2"#)
    }

    @Test func leqGeqAliases() throws {
        try expectHolds(#"Test == 1 \leq 2 /\ 2 \geq 2 /\ ~(3 \leq 2)"#,
                        extends: "Naturals")
    }

    // MARK: LAMBDA and operator parameters

    @Test func selectSeqWithLambda() throws {
        try expectHolds(
            "Test == SelectSeq(<<1, 2, 3>>, LAMBDA e : e # 2) = <<1, 3>>",
            extends: "Sequences, Naturals"
        )
    }

    @Test func sortSeqWithLambda() throws {
        try expectHolds(
            "Test == SortSeq(<<3, 1, 2>>, LAMBDA x, y : x < y) = <<1, 2, 3>>",
            extends: "TLC, Naturals"
        )
    }

    @Test func operatorParameterCapturesEnclosingName() throws {
        try expectHolds("""
            Apply(f(_), a) == f(a)
            G(k) == Apply(LAMBDA x : x + k, 1)
            Test == G(5) = 6
            """, extends: "Integers")
    }

    @Test func operatorNameAsArgument() throws {
        try expectHolds("""
            IsEven(n) == n % 2 = 0
            Test == SelectSeq(<<1, 2, 3, 4>>, IsEven) = <<2, 4>>
            """, extends: "Sequences, Naturals")
    }

    // MARK: TLC builtins ToString and Permutations

    @Test func toStringAndPermutations() throws {
        try expectHolds(#"Test == ToString(42) = "42""#, extends: "TLC, Naturals")
        // Permutations(S) is the set of permutation functions on
        // S (the corpus case permutations_are_bijections), not the
        // set of sequences an earlier slice pinned by mistake.
        try expectHolds(
            "Test == Permutations({1, 2}) = "
                + "{f \\in [{1, 2} -> {1, 2}] "
                + ": \\A w \\in {1, 2} : \\E v \\in {1, 2} : f[v] = w}",
            extends: "TLC, Naturals"
        )
    }

    // MARK: Tuple binders

    @Test func tupleBinderInQuantifierAndSetFilter() throws {
        try expectHolds(
            #"Test == \A <<a, b>> \in {<<1, 2>>, <<3, 4>>} : a < b"#,
            extends: "Integers"
        )
        try expectHolds(
            #"Test == <<1, 2>> \in {<<a, b>> \in 1..2 \X 1..2 : a < b}"#,
            extends: "Integers"
        )
        try expectHolds(
            #"Test == ~ (<<2, 1>> \in {<<a, b>> \in 1..2 \X 1..2 : a < b})"#,
            extends: "Integers"
        )
    }

    @Test func tupleBinderFunctionConstructor() throws {
        try expectHolds(
            "Test == [<<a, b>> \\in {<<1, 2>>} |-> a + b][1, 2] = 3",
            extends: "Integers"
        )
    }

    // MARK: Infinite-set relations decided without enumeration

    @Test func subsetOfInfiniteSet() throws {
        try expectHolds(#"Test == {-1, 1} \subseteq Int"#, extends: "Integers")
        try expectHolds(#"Test == ~ ({-1, 1} \subseteq Nat)"#, extends: "Integers")
        try expectHolds(#"Test == {"a"} \subseteq STRING"#, extends: "TLC")
    }

    @Test func isFiniteSetOfInfiniteSets() throws {
        try expectHolds("Test == ~IsFiniteSet(Seq({1}))",
                        extends: "FiniteSets, Sequences")
        try expectHolds("Test == IsFiniteSet(Seq({}))",
                        extends: "FiniteSets, Sequences")
        try expectHolds("Test == ~IsFiniteSet(Nat)",
                        extends: "FiniteSets, Naturals")
        try expectHolds("Test == IsFiniteSet({1, 2})",
                        extends: "FiniteSets, Naturals")
    }

    @Test func functionWithIntervalDomainIsASequence() throws {
        // A sequence is a function whose domain is 1..n.
        try expectHolds(
            "Test == [i \\in 1..2 |-> i] \\in Seq(Nat)",
            extends: "Sequences, Naturals"
        )
        try expectHolds(
            "Test == ~ ([i \\in 1..2 |-> i] \\in Seq({1}))",
            extends: "Sequences, Naturals"
        )
    }

    // MARK: Lazy function application and filter membership

    @Test func functionConstructorAppliesWithoutEnumerating() throws {
        // [x \\in Nat |-> ...] cannot be enumerated, but applying it
        // at a point only needs the body at that point, as in TLC.
        try expectHolds(
            "Test == [x \\in Nat |-> x + 1][41] = 42",
            extends: "Naturals"
        )
        try expectHolds(
            "Test == (IF TRUE THEN [x \\in 1..2 |-> "
                + "IF x = 1 THEN 7 ELSE 1 \\div 0] ELSE 0)[1] = 7",
            extends: "Integers"
        )
    }

    @Test func filterSetMembershipWithoutEnumerating() throws {
        try expectHolds(
            "Test == <<1, 2>> \\in {<<a, b>> \\in Nat \\X Nat : a < b}",
            extends: "Naturals"
        )
        try expectHolds(
            "Test == ~ (<<2, 1>> \\in {<<a, b>> \\in Nat \\X Nat : a < b})",
            extends: "Naturals"
        )
        try expectHolds(
            "Test == 3 \\in {x \\in Nat : x > 1}",
            extends: "Naturals"
        )
    }

    @Test func cardinalityOfStructuredSets() throws {
        try expectHolds(
            "Test == Cardinality([a : {}, b : Nat]) = 0",
            extends: "FiniteSets, Naturals"
        )
        try expectHolds(
            "Test == Cardinality([{1, 2} -> {3, 4, 5}]) = 9",
            extends: "FiniteSets, Naturals"
        )
        try expectHolds(
            "Test == Cardinality(SUBSET {1, 2, 3}) = 8",
            extends: "FiniteSets, Naturals"
        )
    }

    @Test func sequenceOperatorsOnFunctionForm() throws {
        try expectHolds(
            "Test == Tail([i \\in 1..2 |-> i]) = <<2>>",
            extends: "Sequences, Naturals"
        )
        try expectHolds(
            "Test == Head([i \\in 1..2 |-> i]) = 1",
            extends: "Sequences, Naturals"
        )
        try expectHolds(
            "Test == Len([i \\in 1..2 |-> i]) = 2",
            extends: "Sequences, Naturals"
        )
    }

    // MARK: SANY rebinding rule

    @Test func nestedRebindingIsRejected() throws {
        #expect(throws: TLAError.self) {
            _ = try checkExpression(
                #"Test == \E x \in 1..2 : \E x \in 1..2 : TRUE"#,
                extends: "Integers"
            )
        }
    }
}
