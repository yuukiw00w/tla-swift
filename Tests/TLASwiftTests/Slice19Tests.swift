import Testing
@testable import TLASwift

/// Nineteenth slice: the parser/semantic-gap and unsupported
/// signatures of the 900-test corpus batch (59 + 25), classified
/// in Conformance/README.md. The frequent shapes were INSTANCE of
/// standard and inner modules, the `Any` set, `.cfg ALIAS`,
/// unsatisfiable Init (TLC succeeds with zero states), UNCHANGED
/// of a general expression, recursive function definitions, and
/// the Bags/exponent infix operators.
struct Slice19Tests {
    private func checkExpression(
        _ test: String, extends: String = "Integers, Sequences, FiniteSets, TLC",
        extra: String = ""
    ) throws -> CheckResult {
        try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS \(extends)
                \(extra)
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
        _ test: String, extends: String = "Integers, Sequences, FiniteSets, TLC",
        extra: String = ""
    ) throws {
        let result = try checkExpression(test, extends: extends, extra: extra)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "\(test) gave \(result)")
    }

    private func checkModule(
        _ body: String, config: String = "INIT Init\nNEXT Next\n",
        checkDeadlock: Bool = false
    ) throws -> CheckResult {
        try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS Naturals, TLC
                \(body)
                ====
                """,
            config: config, checkDeadlock: checkDeadlock
        )
    }

    // MARK: Any, TLCEval, exponent, Bags infix

    @Test func anySetMembership() throws {
        try expectHolds(
            "Test == 1 \\in Any /\\ \"a\" \\in Any /\\ {} \\in Any "
                + "/\\ TRUE \\in Any /\\ 2 \\in Any \\ {1} /\\ 1 \\notin Any \\ {1}")
        try expectHolds("Test == {1} \\in SUBSET Any /\\ 1 \\in {1} \\cup Any")
        try expectHolds("Test == ~IsFiniteSet(Any)")
        // DOMAIN over Any is Any (printed ANY in TLC); comparing
        // Any itself is an evaluation failure, so probe by
        // membership instead.
        try expectHolds("Test == 1 \\in DOMAIN [x \\in Any |-> 1]")
    }

    @Test func tlcEvalMaterializes() throws {
        try expectHolds("Test == TLCEval([x \\in {1, 3} |-> x]) = (1 :> 1 @@ 3 :> 3)")
        try expectHolds("Test == TLCEval(Nat) = Nat /\\ TLCEval(\"s\") = \"s\"")
        try expectHolds("Test == TLCEval({1, 2} \\X {3}) = {<<1, 3>>, <<2, 3>>}")
    }

    @Test func exponentOperator() throws {
        try expectHolds("Test == 2 ^ (3 ^ 2) = 512 /\\ (2 ^ 3) ^ 2 = 64")
        try expectHolds("Test == 2 ^ 30 = 1073741824 /\\ 5 ^ 0 = 1")
    }

    @Test func bagsInfixOperators() throws {
        try expectHolds(
            "Test == <<1, 2>> (+) <<3>> = <<4, 2>>",
            extends: "Bags, TLC, Naturals")
        try expectHolds(
            "Test == (1 :> 2) \\sqsubseteq (1 :> 2)",
            extends: "Bags, TLC, Naturals")
        try expectHolds(
            "Test == (1 :> 2) (-) (1 :> 2) = EmptyBag",
            extends: "Bags, TLC, Naturals")
    }

    // MARK: Unsatisfiable Init and UNCHANGED of expressions

    @Test func unsatisfiableInitSucceedsWithZeroStates() throws {
        let result = try checkModule("""
            VARIABLE x
            Next == UNCHANGED x
            Init == x = 1 /\\ FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 0),
                "gave \(result)")
    }

    @Test func unchangedGeneralExpression() throws {
        // UNCHANGED e is e' = e: a constant is vacuous, an operator
        // application filters successors whose value changed.
        let constant = try checkModule("""
            VARIABLE x
            Init == x = 0
            Next == UNCHANGED 1 /\\ x' = 1
            """)
        #expect(constant == .noViolationExhausted(exploredStates: 2),
                "gave \(constant)")
        let filtered = try checkModule("""
            VARIABLE x
            Init == x = 0
            Id(v) == v
            Next == x' = 1 /\\ UNCHANGED Id(x)
            """, checkDeadlock: true)
        guard case .deadlocked = filtered else {
            Issue.record("gave \(filtered), expected deadlock")
            return
        }
        let definition = try checkModule("""
            VARIABLE x
            Init == x = 0
            Stay == UNCHANGED x
            Next == Stay
            """)
        #expect(definition == .noViolationExhausted(exploredStates: 1),
                "gave \(definition)")
    }

    // MARK: ALIAS

    @Test func aliasIsAcceptedAndShownInTrace() throws {
        let result = try checkModule("""
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Inv == x < 2
            A == [p |-> x + 10]
            """, config: "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n")
        guard case .violated(let violation) = result else {
            Issue.record("gave \(result), expected violation")
            return
        }
        let last = violation.trace.last?.state ?? []
        #expect(last.contains(VariableValue(name: "p", value: .int(12))),
                "trace state \(last)")
        // A non-record alias is ignored, as in TLC.
        let ignored = try checkModule("""
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Inv == x < 2
            A == 1 + x
            """, config: "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n")
        guard case .violated = ignored else {
            Issue.record("gave \(ignored), expected violation")
            return
        }
    }

    // MARK: INSTANCE

    @Test func instanceOfStandardModule() throws {
        // Slice 155: BagIn follows its definition
        // (e \in DOMAIN B) after tla2tools a121004b,
        // so a zero count is still in the bag.
        try expectHolds(
            "Test == M!BagIn(1, 1 :> 0)", extends: "TLC",
            extra: "M == INSTANCE Bags")
        let result = try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS TLC
                LOCAL INSTANCE Naturals
                Test == 1 + 1 = 2
                VARIABLE conformance_state
                Init == conformance_state = TRUE
                Next == UNCHANGED conformance_state
                Inv == conformance_state /\\ Test
                ====
                """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        )
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func instanceOfInnerModuleWithSubstitution() throws {
        let result = try checkModule("""
            VARIABLE x
            ---- MODULE inner ----
            VARIABLE v
            Stay == UNCHANGED v
            A == v' = 1
            ====
            I == INSTANCE inner WITH v <- x
            Init == x = 0
            Next == I!Stay
            Inv == ENABLED I!A
            """, config: "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    // MARK: Recursive functions, labels, subexpressions

    @Test func recursiveFunctionDefinition() throws {
        try expectHolds(
            "F[x, y \\in 0..3] == IF x = 0 THEN y ELSE F[x - 1, y] + 1\n"
                + "Test == F[2, 3] = 5")
        try expectHolds(
            "F[n \\in Nat] == IF n = 0 THEN 1 ELSE n * F[n - 1]\n"
                + "Test == F[5] = 120",
            extends: "Naturals, TLC")
    }

    @Test func labelsAndSubexpressionReferences() throws {
        let labelled = try checkModule("""
            VARIABLE x
            Next == UNCHANGED x
            Init == lab:: x = 1
            """)
        #expect(labelled == .noViolationExhausted(exploredStates: 1),
                "gave \(labelled)")
        let sub = try checkModule("""
            VARIABLES x, y
            Next == UNCHANGED <<x, y>>
            A == /\\ x = 1
                 /\\ y = 1
            Init == A!1 /\\ y = 2
            """)
        #expect(sub == .noViolationExhausted(exploredStates: 1),
                "gave \(sub)")
    }

    // MARK: Operator arguments and misc syntax

    @Test func builtinOperatorsAsArguments() throws {
        // Slice 155: SANY checks only the last parameter
        // against a RECURSIVE declaration's plain slots
        // (tla-ts #2627 updated its corpus to record
        // this), so a recursive Fold taking an operator
        // parameter before plain ones is accepted, as
        // TLC runs it. Slice 37 had pinned a rejection.
        try expectHolds(
            "Test == Fold(\\cup, {}, {{1}, {2}}) = {1, 2}",
            extra: "RECURSIVE Fold(_, _, _)\n"
                + "Fold(op(_, _), acc, s) == IF s = {} THEN acc "
                + "ELSE LET e == CHOOSE chosen \\in s : TRUE "
                + "IN Fold(op, op(acc, e), s \\ {e})")
        try expectHolds(
            "Test == SortSeq(<<3, 1, 2>>, <) = <<1, 2, 3>>",
            extends: "Sequences, TLC")
    }

    @Test func exceptCommaPathAndUnboundedForms() throws {
        try expectHolds(
            "F == [x, y \\in 1..2 |-> 0]\n"
                + "Test == [F EXCEPT ![1, 2] = 9][1, 2] = 9")
        try expectHolds("Test == FALSE => \\E x : TRUE")
        try expectHolds(
            "F(z) == CHOOSE v : v \\notin z\nTest == TRUE")
    }
}
