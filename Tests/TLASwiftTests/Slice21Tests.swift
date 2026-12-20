import Testing
@testable import TLASwift

/// Twenty-first slice: the corpus batch grows from 900 to 3000
/// (91.5% at the start), which surfaces clusters the smaller stride
/// sample missed. First: TLCGet("config") / ("revision") records,
/// simulation diameter and stats, TLCGetAndSet, and the
/// Randomization boundary semantics TLC actually has.
struct Slice21Tests {
    private func checkModule(
        _ body: String, config: String = "INIT Init\nNEXT Next\n",
        checkDeadlock: Bool = false, options: CheckOptions = CheckOptions(),
        modules: [String: String] = [:]
    ) throws -> CheckResult {
        try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS Naturals, TLC
                \(body)
                ====
                """,
            config: config, checkDeadlock: checkDeadlock,
            options: options, modules: modules
        )
    }

    private func expectHolds(
        _ test: String, extends: String,
        modules: [String: String] = [:]
    ) throws {
        let result = try checkTLA(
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
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            modules: modules
        )
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "\(test) gave \(result)")
    }

    // MARK: TLCGet("config") / ("revision")

    @Test func configRecordInBfs() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0 /\\ TLCGet("config").mode = "bfs"
                /\\ TLCGet("config").deadlock = TRUE
                /\\ TLCGet("config").seed = "4"
                /\\ TLCGet("config").worker = 1
                /\\ DOMAIN TLCGet("config")
                    = {"install", "mode", "deadlock", "seed",
                       "fingerprint", "worker"}
            Next == x' = x
            """,
            checkDeadlock: true
        )
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "\(result)")
    }

    @Test func configRecordDeadlockReflectsFlag() throws {
        var options = CheckOptions()
        options.deadlockChecking = false
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0 /\\ TLCGet("config").deadlock = FALSE
            Next == x' = x
            """,
            options: options
        )
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "\(result)")
    }

    @Test func configRecordInSimulation() throws {
        var options = CheckOptions()
        options.simulation = CheckOptions.Simulation(traces: 2, depth: 3)
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
                /\\ DOMAIN TLCGet("config")
                    = {"install", "mode", "deadlock", "seed",
                       "worker", "traces", "depth", "aril", "sched"}
                /\\ TLCGet("config").mode = "simulate"
                /\\ TLCGet("config").traces = 2
                /\\ TLCGet("config").depth = 3
                /\\ TLCGet("config").sched = "random"
            Next == x' = x + 1
            """,
            options: options
        )
        if case .crashed(let crash) = result {
            Issue.record("simulation crashed: \(crash.message)")
        }
    }

    @Test func revisionRecord() throws {
        try expectHolds(
            "Test == DOMAIN TLCGet(\"revision\")"
                + " = {\"count\", \"timestamp\", \"date\", \"tag\", \"calver\"}",
            extends: "TLC, Naturals"
        )
    }

    @Test func diameterInSimulation() throws {
        var options = CheckOptions()
        options.simulation = CheckOptions.Simulation(traces: 1, depth: 2)
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0 /\\ TLCGet("diameter") = 1
            Next == x' = x + 1
            """,
            options: options
        )
        if case .crashed(let crash) = result {
            Issue.record("simulation crashed: \(crash.message)")
        }
    }

    @Test func statsRetries() throws {
        try expectHolds(
            "Test == TLCGet(\"stats\").retries = -1",
            extends: "TLC, Naturals"
        )
    }

    // MARK: TLCGetAndSet / TestRandomSetOfSubsets / _PrintCounts

    @Test func tlcGetAndSet() throws {
        try expectHolds(
            "Test == TLCSet(61, 5) /\\ TLCGetAndSet(61, +, 2, 0) = 5"
                + " /\\ TLCGet(61) = 7",
            extends: "TLCExt, TLC, Naturals"
        )
        try expectHolds(
            "Test == TLCGetAndSet(62, +, 3, 10) = 10 /\\ TLCGet(62) = 13",
            extends: "TLCExt, TLC, Naturals"
        )
    }

    @Test func testRandomSetOfSubsets() throws {
        // A sequence of five cardinalities of RandomSetOfSubsets.
        try expectHolds(
            "Test == TestRandomSetOfSubsets(0, 1, {1}) = <<0, 0, 0, 0, 0>>"
                + " /\\ \\A i \\in 1..5 :"
                + " TestRandomSetOfSubsets(2, 1, 1..3)[i] <= 2",
            extends: "Randomization, FiniteSets, Naturals"
        )
    }

    @Test func printCountsPostcondition() throws {
        let result = try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS _Possible, TLC, Naturals
                VARIABLE x
                Init == x = 0
                Next == x' = (x + 1) % 3
                Inv == _Track(x >= 0, "t")
                Post == _PrintCounts
                ====
                """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n"
                + "POSTCONDITION Post\n"
        )
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "\(result)")
    }

    // MARK: Randomization boundaries (TLC's enumerator semantics)

    @Test func randomSubsetOversizeReturnsWholeSet() throws {
        try expectHolds(
            "Test == RandomSubset(3, {1, 2}) = {1, 2}"
                + " /\\ RandomSubset(3, 1..2) = {1, 2}",
            extends: "Randomization, FiniteSets, Naturals"
        )
    }

    // MARK: Reals / RealTime / Toolbox / _TLCTrace

    @Test func realsDummyDefinitions() throws {
        try expectHolds(
            "Test == Real = \"Reals\" /\\ {} \\subseteq Real"
                + " /\\ -1 + 2 = 1 /\\ -1 \\in Int",
            extends: "Reals"
        )
    }

    @Test func realTimeDeclaresNow() throws {
        let result = try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS RealTime
                VARIABLE x
                Init == x = 0 /\\ now = 0
                Next == x' = 1 - x /\\ now' = now
                Spec == Init /\\ [][Next]_<<x, now>>
                ====
                """,
            config: "SPECIFICATION Spec\n"
        )
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "\(result)")
    }

    @Test func toolboxTracePosition() throws {
        let result = try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS Toolbox, Naturals, TLC
                VARIABLE x
                Trc == <<"a", "b">>
                Init == x = 0
                Next == x' = IF x < 3 THEN x + 1 ELSE x
                Inv == _TEPosition <= 2 /\\ _TETrace = Trc
                ====
                """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n"
                + "CONSTANT _TETrace <- Trc\n"
        )
        #expect(result == .noViolationExhausted(exploredStates: 4),
                "\(result)")
    }

    @Test func tlcTraceModuleHarmless() throws {
        let result = try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS _TLCTrace, TLC, Naturals, Sequences
                VARIABLE x
                Init == x = 0
                Next == x' = (x + 1) % 3
                ====
                """,
            config: "INIT Init\nNEXT Next\n"
        )
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "\(result)")
    }

    // MARK: Lexer / parser spellings and operator definitions

    @Test func numeralAndOperatorSpellings() throws {
        try expectHolds(
            "Test == \\h7FFFFFFF = 2147483647 /\\ \\H1f = 31"
                + " /\\ \\o17 = 15 /\\ \\b101 = 5"
                + " /\\ 1 \\leq 1 /\\ 1 =< 1 /\\ 1 <= 1 /\\ ~(2 =< 1)",
            extends: "Integers"
        )
        try expectHolds(
            "Test == <<1>> \\circ <<2>> = <<1, 2>>"
                + " /\\ PrintT(\"a\\fb\")",
            extends: "Sequences, Naturals, TLC"
        )
    }

    @Test func negOperatorByName() throws {
        try expectHolds(
            "Apply(Op(_), a) == Op(a)\nTest == Apply(-., 3) = -3",
            extends: "Integers"
        )
        try expectHolds(
            "M == INSTANCE Integers\n"
                + "Test == M!-.(3) = 0 - 3 /\\ 3 \\in M!Int",
            extends: "Naturals"
        )
    }

    @Test func builtinAndByNameShortCircuits() throws {
        try expectHolds(
            "Apply2(f(_, _), a, b) == f(a, b)\n"
                + "Test == Apply2(/\\, FALSE, 1 \\div 0 = 0) = FALSE",
            extends: "Integers"
        )
    }

    @Test func userInfixAndPostfixDefinitions() throws {
        try expectHolds(
            "a + b == 7\nTest == 1 + 2 = 7",
            extends: "TLC"
        )
        try expectHolds(
            "a ^+ == a + 1\nTest == 1^+ = 2",
            extends: "Integers"
        )
    }

    @Test func recursiveFunctionInLet() throws {
        try expectHolds(
            "Test == LET F[n \\in Nat] == IF n = 0 THEN 0"
                + " ELSE F[n - 1] + 1 IN F[3] = 3",
            extends: "Integers"
        )
    }

    @Test func undefinedAliasIsDisplayOnly() throws {
        // TLC only evaluates ALIAS when printing a trace; an
        // undefined alias does not stop a clean run, and a
        // violation is still the outcome when there is one.
        let clean = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x
            """,
            config: "INIT Init\nNEXT Next\nALIAS Nope\n"
        )
        #expect(clean == .noViolationExhausted(exploredStates: 1),
                "\(clean)")
    }

    // MARK: Action extraction shapes from the 3000 batch

    @Test func caseFirstTrueOnly() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == CASE TRUE -> x' = 1 [] TRUE -> x' = 2
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n"
                .replacingOccurrences(of: "INVARIANT Inv\n", with: "")
        )
        // x goes 0 -> 1 -> 1: two states, never 2.
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "\(result)")
    }

    @Test func existsWithStateDependentBound() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == \\E i \\in {x + 1, x + 2} : x' = i
            Inv == x <= 2
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        )
        if case .violated = result {} else {
            Issue.record("expected a violation, got \(result)")
        }
    }

    @Test func existsBoundReadsPrime() throws {
        let result = try checkModule(
            """
            VARIABLES x, y
            Init == x = 0 /\\ y = 0
            Next == x' = 2 /\\ \\E i \\in 1..x' : y' = i
            """)
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "\(result)")
    }

    @Test func membershipAfterAssignment() throws {
        let result = try checkModule(
            """
            VARIABLES x, y
            Init == x = 0 /\\ y = 0
            Next == x' = 1 /\\ x' \\in Nat /\\ y' = 1
            """)
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "\(result)")
    }

    @Test func definitionChainPrimedAndInit() throws {
        let primed = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            A == x
            B == A
            Next == B' \\in {1, 2}
            """)
        #expect(primed == .noViolationExhausted(exploredStates: 3),
                "\(primed)")
        let initial = try checkModule(
            """
            VARIABLE x
            Next == UNCHANGED x
            V == x
            Init == V = 1
            """)
        #expect(initial == .noViolationExhausted(exploredStates: 1),
                "\(initial)")
    }

    @Test func functionLambdaBodyGenerates() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            F == [i \\in 1..2 |-> x' = i]
            Next == F[2]
            """)
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "\(result)")
    }

    @Test func assumeOnlyModule() throws {
        let result = try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS TLC, Naturals
                Test == TLCGet("distinct") = 0
                    /\\ TLCGet("diameter") = 1
                ASSUME Test
                ====
                """,
            config: nil
        )
        // Slice 22: an ASSUME-only module explores no states in
        // TLC (the assumption is the whole run), not one dummy
        // empty state.
        #expect(result == .noViolationExhausted(exploredStates: 0),
                "\(result)")
    }

    @Test func decimalNumeralRejected() throws {
        #expect(throws: TLAError.self) {
            try checkTLA(
                source: """
                    ---- MODULE CorpusCase ----
                    EXTENDS Reals
                    Test == 1.5 = 1.5
                    ====
                    """,
                config: nil
            )
        }
    }

    // MARK: Lazy sets/functions and lenient JSON

    @Test func lazyFilterMembership() throws {
        try expectHolds(
            "S == {x \\in Nat : 1 \\div 0 = 0}\nTest == -1 \\notin S",
            extends: "Integers"
        )
        try expectHolds(
            "H(k) == {y \\in Nat : y > k}\n"
                + "Test == 1 \\in H(0) /\\ 1 \\notin H(1)",
            extends: "Integers"
        )
    }

    @Test func lazyFunctionApplication() throws {
        try expectHolds(
            "Test == [x \\in 1..2 |-> IF x = 1"
                + " THEN [y \\in 1..2 |-> IF y = 1 THEN 7"
                + " ELSE 1 \\div 0] ELSE 1 \\div 0][1][1] = 7",
            extends: "Integers"
        )
        try expectHolds(
            "Test == [k \\in 1..2 |-> [y \\in Nat |-> y + k]][2][1] = 3",
            extends: "Integers"
        )
        try expectHolds(
            "F[n \\in Nat] == IF n = 0 THEN 0 ELSE F[n - 1]\n"
                + "Test == DOMAIN F = Nat",
            extends: "Integers"
        )
        try expectHolds(
            "Test == DOMAIN [x \\in 1..2, y \\in {\"a\"} |-> 0]"
                + " = {<<1, \"a\">>, <<2, \"a\">>}",
            extends: "Integers"
        )
    }

    @Test func cardinalityOfProduct() throws {
        try expectHolds(
            "Test == Cardinality((1..30000) \\X (1..30000))"
                + " = 900000000",
            extends: "Integers, FiniteSets"
        )
    }

    @Test func randomSetOfSubsetsBoundaries() throws {
        // n = 0 or k beyond the subsets available collapse, as in
        // TLC: the picks are all the empty set / the whole set.
        try expectHolds(
            "Test == RandomSetOfSubsets(3, 0, {1, 2}) = {{}}"
                + " /\\ RandomSetOfSubsets(3, 2, {1, 2}) = {{1, 2}}"
                + " /\\ RandomSetOfSubsets(4, 0, {1, 2}) = {{}}",
            extends: "Randomization, FiniteSets, Naturals"
        )
    }
}
