import Testing
@testable import TLASwift

/// The sixteenth slice: infinite sets as values (Nat / Int / STRING /
/// Seq(S)) and the TLC evaluation order for invariants, constraints,
/// and deadlock. Cases are reduced from tla-ts's conformance corpus.
struct Slice16Tests {
    private func checkExpression(
        _ test: String, extends: String = "Integers, Sequences, FiniteSets, TLC"
    ) throws -> CheckResult {
        try checkTLA(
            source: """
                ---- MODULE Slice16Case ----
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

    private func expectCrashes(
        _ test: String, extends: String = "Integers, Sequences, FiniteSets, TLC"
    ) throws {
        let result = try checkExpression(test, extends: extends)
        guard case .crashed = result else {
            Issue.record("\(test) gave \(result), expected a crash")
            return
        }
    }

    // MARK: Infinite sets as values

    @Test func natIntStringAreValues() throws {
        try expectHolds(#"Test == Nat = Nat /\ Nat # Int /\ Int = Int /\ STRING = STRING"#)
        // Nat and Int order among themselves (Nat first); an
        // overridden value mixed with ordinary elements cannot
        // normalize (Slice 22, corpus nat_in_set_with_enum).
        try expectHolds(#"Test == Cardinality({Nat, Nat, Int}) = 2"#)
        try expectHolds(#"Test == (CHOOSE s \in {Int, Nat} : TRUE) = Nat"#)
        try expectCrashes(#"Test == Cardinality({Nat, {1}}) = 2"#)
        // Slice 22: TLC cannot enumerate the left side of
        // \subseteq, so Nat \subseteq Int is an evaluation
        // failure (corpus expressions/sets/binary), not TRUE.
        try expectCrashes(#"Test == Nat \subseteq Int"#)
        try expectHolds(#"Test == ToString(Nat) = "Nat" /\ ToString(Int) = "Int""#)
        try expectHolds(#"Test == ToString(STRING) = "STRING""#, extends: "TLC")
        try expectHolds(#"Test == PrintT(Nat) /\ PrintT(Int)"#)
    }

    @Test func seqIsAValue() throws {
        try expectHolds(#"Test == Seq({1}) = Seq({1}) /\ Seq({1}) # Seq({2})"#,
                        extends: "Sequences, Naturals")
        // Slice 22: Seq({}) is not enumerable in TLC, so it
        // stays symbolic and comparing it with {<<>>} fails.
        try expectCrashes(#"Test == Seq({}) = {<<>>}"#, extends: "Sequences")
        try expectCrashes(#"Test == Seq({1}) = Nat"#, extends: "Sequences, Naturals")
        try expectCrashes(#"Test == Seq({1}) = {}"#, extends: "Sequences, Naturals")
    }

    @Test func functionSetOverNatIsAValue() throws {
        try expectHolds(#"Test == [Nat -> Nat] = [Nat -> Nat]"#)
        try expectHolds(#"Test == [Nat -> {1}] # [Int -> {1}]"#)
        // Slice 22: a singleton range gives one function, so
        // [Nat -> {1}] is finite (corpus is_finite_function_set_
        // infinite_domain_singleton_range).
        try expectHolds(#"Test == IsFiniteSet([Nat -> {1}])"#)
        try expectHolds(#"Test == IsFiniteSet([{} -> Nat])"#)
    }

    @Test func infiniteSetOperations() throws {
        // Intersection with a finite side enumerates that side.
        try expectHolds(#"Test == Cardinality(Nat \cap {1, 2}) = 2"#)
        try expectHolds(#"Test == {x \in ((SUBSET {1}) \cap (SUBSET Nat)) : TRUE} = {{}, {1}}"#)
        try expectHolds(#"Test == IsFiniteSet(Nat \cap {1}) /\ ~IsFiniteSet(Nat \cup {1})"#)
        // Slice 22: IsFiniteSet of a difference of two infinite
        // sets is an evaluation failure in TLC (corpus
        // is_finite_diff_both_infinite).
        try expectCrashes(#"Test == IsFiniteSet(Nat \ Nat)"#)
        try expectHolds(#"Test == ~IsFiniteSet(Nat \ {1})"#)
        try expectHolds(#"Test == IsFiniteSet({} \X Nat) /\ ~IsFiniteSet(Nat \X {1})"#)
        // Cardinality of an infinite set is an evaluation failure.
        try expectCrashes(#"Test == Cardinality(Nat) = 0"#, extends: "Naturals, FiniteSets")
        try expectCrashes(#"Test == Cardinality(Nat \cup {-1}) = 0"#)
        try expectCrashes(#"Test == Cardinality(Nat \X {1}) = 0"#)
    }

    @Test func infiniteValueInStateFails() throws {
        // TLC cannot fingerprint Nat: a variable holding it is an
        // evaluation failure, in the initial state and in a successor.
        let initial = try checkTLA(
            source: """
                ---- MODULE Slice16State ----
                EXTENDS Naturals
                VARIABLE x
                Init == x = Nat
                Next == UNCHANGED x
                ====
                """,
            config: "INIT Init\nNEXT Next\n"
        )
        guard case .crashed(let crash) = initial else {
            Issue.record("initial Nat gave \(initial)")
            return
        }
        #expect(crash.message.contains("contains Nat"), "\(crash.message)")

        let successor = try checkTLA(
            source: """
                ---- MODULE Slice16State ----
                EXTENDS Naturals
                VARIABLE x
                Init == x = 0
                Next == x' = Nat
                ====
                """,
            config: "INIT Init\nNEXT Next\n"
        )
        guard case .crashed = successor else {
            Issue.record("successor Nat gave \(successor)")
            return
        }
    }

    // MARK: Invariant / constraint / deadlock order

    private func checkModel(
        _ body: String, config: String
    ) throws -> CheckResult {
        try checkTLA(
            source: """
                ---- MODULE Slice16Model ----
                EXTENDS Naturals, TLC
                VARIABLE x
                \(body)
                ====
                """,
            config: config
        )
    }

    @Test func invariantCheckedOnConstraintExcludedSuccessor() throws {
        // TLC checks the invariant on a generated successor even when
        // a state or action constraint excludes it.
        for (config, con) in [
            ("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Con\n", "x < 1"),
            ("INIT Init\nNEXT Next\nINVARIANT Inv\nACTION_CONSTRAINT Con\n", "x' < 1"),
        ] {
            let result = try checkModel("""
                Init == x = 0
                Next == x' = x + 1
                Con == \(con)
                Inv == x < 1
                """, config: config)
            guard case .violated(let violation) = result else {
                Issue.record("\(config) gave \(result)")
                return
            }
            #expect(violation.invariant == "Inv")
            #expect(violation.trace.count == 2)
        }
    }

    @Test func invariantCheckedOnConstraintExcludedInitialState() throws {
        let result = try checkModel("""
            Init == x = 1
            Next == UNCHANGED x
            Con == x < 1
            Inv == x < 1
            """, config: "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Con\n")
        guard case .violated = result else {
            Issue.record("excluded initial gave \(result)")
            return
        }
        // Excluded initial states are not distinct states: with the
        // invariant satisfied the search exhausts over zero states.
        let excluded = try checkModel("""
            Init == x = 1
            Next == UNCHANGED x
            Con == x < 1
            Inv == x >= 0
            """, config: "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Con\n")
        #expect(excluded == .noViolationExhausted(exploredStates: 0),
                "all initial excluded gave \(excluded)")
    }

    @Test func stateConstraintBeforeActionConstraint() throws {
        // The action constraint would divide by zero on the excluded
        // successor; TLC never reaches it.
        let result = try checkModel("""
            Init == x = 0
            Next == x' = x + 1
            A == x < 2
            B == 1 \\div (2 - x') >= 0
            """, config: "INIT Init\nNEXT Next\nCONSTRAINT A\nACTION_CONSTRAINT B\n")
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "state-then-action gave \(result)")
    }

    @Test func constraintExcludedSuccessorIsNotDeadlock() throws {
        // Generating a successor counts even when a constraint
        // excludes it: no deadlock (deadlock checking is on here).
        let stateConstraint = try checkModel("""
            Init == x = 0
            Next == x' = x + 1
            Con == x < 1
            """, config: "INIT Init\nNEXT Next\nCONSTRAINT Con\nCHECK_DEADLOCK TRUE\n")
        #expect(stateConstraint == .noViolationExhausted(exploredStates: 1),
                "state constraint gave \(stateConstraint)")

        let actionConstraint = try checkModel("""
            Init == x = 0
            Next == x' = x + 1
            A == x' < 3
            B == x < 1
            """, config: "INIT Init\nNEXT Next\nACTION_CONSTRAINTS A B\nCHECK_DEADLOCK TRUE\n")
        #expect(actionConstraint == .noViolationExhausted(exploredStates: 2),
                "action constraints gave \(actionConstraint)")
    }
}

extension Slice16Tests {
    @Test func membershipTypeMismatchFails() throws {
        // "a" in Nat, TRUE in Int, 1 in STRING, and the union shapes
        // where TLC consults the enumerated side first are
        // evaluation failures; a model value is simply not a member.
        try expectCrashes(#"Test == "a" \in Nat"#)
        try expectCrashes(#"Test == TRUE \in Int"#)
        try expectCrashes(#"Test == 1 \in STRING"#)
        try expectCrashes(#"Test == 1 \in (Nat \cup {"a"})"#)
        try expectCrashes(#"Test == "a" \in (Nat \cup STRING)"#)
        try expectHolds(#"Test == 1 \in UNION {Nat} /\ -1 \notin UNION {Nat}"#)
    }

    @Test func invariantSeesSuccessorLevel() throws {
        // TLCGet("level") in an invariant reads the generated
        // state's level, not the frontier's.
        let result = try checkModel("""
            Init == x = 0
            Next == x' = 1
            Inv == TLCGet("level") < 2
            """, config: "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        guard case .violated = result else {
            Issue.record("level invariant gave \(result)")
            return
        }
    }
}
