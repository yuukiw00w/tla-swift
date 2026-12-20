import Testing
@testable import TLASwift

/// Twentieth slice: corpus harness `args:` / `includes:` support
/// (102 of the 106 skips in the 900 batch). The harness copies
/// included files beside the module and passes TLC's CLI arguments
/// through, so the CLI and checker grew the modes those arguments
/// name: module loading for EXTENDS / INSTANCE of a sibling file,
/// the TLC override modules the corpus ships as stubs
/// (TransitiveClosure, IOUtils, AnySet), `-continue`, `-dfid`,
/// `-simulate` / `-generate`, and the display-only flags.
struct Slice20Tests {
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

    // MARK: Module loading (includes:)

    @Test func extendsLoadsSiblingModule() throws {
        try expectHolds(
            "Test == Foo = \"a user module\" /\\ Double(3) = 6",
            extends: "Strings, Naturals",
            modules: ["Strings": """
                ---- MODULE Strings ----
                Foo == "a user module"
                Double(n) == n + n
                ====
                """]
        )
    }

    @Test func extendsLoadsTransitively() throws {
        try expectHolds(
            "Test == Value = 7",
            extends: "Outer, Naturals",
            modules: [
                "Outer": """
                    ---- MODULE Outer ----
                    EXTENDS Inner
                    Value == Base + 1
                    ====
                    """,
                "Inner": """
                    ---- MODULE Inner ----
                    Base == 6
                    ====
                    """,
            ]
        )
    }

    @Test func instanceLoadsSiblingModule() throws {
        let result = try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS Naturals
                VARIABLE x
                INSTANCE Counter WITH limit <- 2
                Init == x = 0
                Next == Step
                ====
                """,
            config: "INIT Init\nNEXT Next\n",
            modules: ["Counter": """
                ---- MODULE Counter ----
                CONSTANT limit
                VARIABLE x
                Step == x < limit /\\ x' = x + 1
                ====
                """]
        )
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func missingModuleIsAClearError() {
        #expect(throws: TLAError.self) {
            try checkTLA(source: """
                ---- MODULE CorpusCase ----
                EXTENDS NoSuchModule
                VARIABLE x
                Init == x = 0
                Next == x' = x
                ====
                """, config: "INIT Init\nNEXT Next\n")
        }
    }

    // MARK: TLC override modules shipped as stubs

    @Test func warshallTransitiveClosure() throws {
        try expectHolds(
            "Test == Warshall({<<1, 2>>, <<2, 3>>})"
                + " = {<<1, 2>>, <<2, 3>>, <<1, 3>>}",
            extends: "TransitiveClosure, Naturals")
        try expectHolds(
            "Test == Warshall({}) = {} /\\ Warshall({<<1, 1>>}) = {<<1, 1>>}",
            extends: "TransitiveClosure, Naturals")
        // An element that is not a pair is an evaluation failure.
        let bad = try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS TransitiveClosure, Naturals
                Test == Warshall({<<1>>}) = {}
                VARIABLE conformance_state
                Init == conformance_state = TRUE
                Next == UNCHANGED conformance_state
                Inv == conformance_state /\\ Test
                ====
                """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        #expect(bad.isCrash, "gave \(bad)")
    }

    @Test func ioUtilsSerializeValidation() throws {
        // Unknown open option, missing format, and a non-record
        // options argument are evaluation failures, as in TLC.
        for options in [
            "[format |-> \"NDJSON\", charset |-> \"UTF-8\","
                + " openOptions |-> <<\"NOPE\">>]",
            "[a |-> 1]",
            "3",
        ] {
            let result = try checkTLA(
                source: """
                    ---- MODULE CorpusCase ----
                    EXTENDS Json, IOUtils, TLC, Naturals
                    Test == Serialize(<<1>>, "out", \(options))
                    VARIABLE conformance_state
                    Init == conformance_state = TRUE
                    Next == UNCHANGED conformance_state
                    Inv == conformance_state /\\ Test
                    ====
                    """,
                config: "INIT Init\nNEXT Next\nINVARIANT Inv\n")
            #expect(result.isCrash, "\(options) gave \(result)")
        }
    }

    @Test func randomSubsetSet() throws {
        // Slice 22: the shipped Randomization.tla does not
        // declare RandomSubsetSet; a stub beside the module
        // licenses it (as the corpus includes one).
        let stub = ["Randomization": """
            ---- MODULE Randomization ----
            RandomSubsetSet(k, p, S) == {}
            ====
            """]
        try expectHolds(
            "Test == RandomSubsetSet(0, \"0.5\", {1, 2}) = {}",
            extends: "Randomization, FiniteSets, Naturals",
            modules: stub)
        try expectHolds(
            "Test == RandomSubsetSet(3, \"0\", {1, 2}) = {{}}",
            extends: "Randomization, FiniteSets, Naturals",
            modules: stub)
        try expectHolds(
            "Test == RandomSubsetSet(1, \"NaN\", {1}) \\subseteq {{}, {1}}",
            extends: "Randomization, FiniteSets, Naturals",
            modules: stub)
    }

    @Test func anySetExtends() throws {
        // Slice 22: AnySet.tla does not ship; the corpus stub
        // beside the module licenses EXTENDS AnySet.
        try expectHolds(
            "Test == 1 \\in ANY /\\ \"a\" \\in ANY",
            extends: "AnySet, TLC",
            modules: ["AnySet": """
                ---- MODULE AnySet ----
                ANY == {}
                ====
                """])
    }

    // MARK: -continue

    @Test func continueExploresPastViolations() throws {
        var options = CheckOptions()
        options.continueAfterViolation = true
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Inv == x = 0
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            options: options)
        // The first violation is still the reported outcome, but
        // the search ran to exhaustion (3 states) instead of
        // stopping at the violating successor.
        guard case .violated(let violation) = result else {
            Issue.record("expected a violation, got \(result)")
            return
        }
        #expect(violation.exploredStates == 3)
    }

    @Test func continueStillStopsAtDeadlock() throws {
        var options = CheckOptions()
        options.continueAfterViolation = true
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x < 1 /\\ x' = x + 1
            Inv == x = 0
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            checkDeadlock: true, options: options)
        #expect(result.isViolation, "gave \(result)")
    }

    // MARK: -dfid

    @Test func dfidBoundsDepth() throws {
        var options = CheckOptions()
        options.depthFirstDepth = 3
        // x reaches 2 at level 3; the invariant x < 2 breaks there,
        // inside a depth-3 search.
        let found = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Inv == x < 2
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            options: options)
        #expect(found.isViolation, "gave \(found)")
        // A depth-2 search never generates x = 2.
        options.depthFirstDepth = 2
        let missed = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Inv == x < 2
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            options: options)
        #expect(!missed.isViolation && !missed.isCrash, "gave \(missed)")
    }

    // MARK: -simulate / -generate

    @Test func simulateRunsTracesToDepth() throws {
        var options = CheckOptions()
        options.simulation = CheckOptions.Simulation(traces: 1, depth: 5)
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 3
            """,
            options: options)
        #expect(result == .noViolationExhausted(exploredStates: 6),
                "gave \(result)")
    }

    @Test func simulateFindsInvariantViolation() throws {
        var options = CheckOptions()
        options.simulation = CheckOptions.Simulation(traces: 1, depth: 5)
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Inv == x < 2
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            options: options)
        #expect(result.isViolation, "gave \(result)")
    }

    @Test func simulateDeadlockAndUnboundedDepth() throws {
        var options = CheckOptions()
        options.simulation = CheckOptions.Simulation(traces: 1, depth: -1)
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x < 2 /\\ x' = x + 1
            """,
            checkDeadlock: true, options: options)
        guard case .deadlocked = result else {
            Issue.record("expected deadlock, got \(result)")
            return
        }
    }

    @Test func simulateNoInitialStatesIsAnError() throws {
        var options = CheckOptions()
        options.simulation = CheckOptions.Simulation(traces: 1, depth: 5)
        let result = try checkModule(
            """
            VARIABLE x
            Init == x \\in {}
            Next == x' = x
            """,
            options: options)
        #expect(result.isCrash, "gave \(result)")
    }

    @Test func pickSuccessorInNextDefersToSeenSuccessor() throws {
        // PickSuccessor(x' = 99) before x' is assigned: the
        // finished successor x = 0 is already seen, so the guard
        // is skipped and the run succeeds (the correct outcome
        // where TLC throws a NullPointerException).
        let result = try checkTLA(
            source: """
                ---- MODULE PickCase ----
                EXTENDS TLCExt, TLC, Naturals
                VARIABLE x
                Init == x = 0
                Next == /\\ PickSuccessor(x' = 99)
                        /\\ x' = 0
                ====
                """,
            config: "INIT Init\nNEXT Next\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func tupleBinderDestructuresEqualFunction() throws {
        // [i \in 1..2 |-> i] equals <<1, 2>>, so a tuple binder
        // destructures it (TLC rejects it; a flagged TLC bug).
        try expectHolds(
            "Test == \\E <<a, b>> \\in {[i \\in 1..2 |-> i]} : a = 1",
            extends: "Integers")
    }

    // MARK: _POSSIBLE / _RL_REWARD config entries

    @Test func possibleUnwitnessedFails() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 3
            Pred == x = 5
            """,
            config: "INIT Init\nNEXT Next\n_POSSIBLE Pred\n")
        #expect(result.isViolation, "gave \(result)")
        let witnessed = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 3
            Pred == x = 2
            """,
            config: "INIT Init\nNEXT Next\n_POSSIBLE Pred\n")
        #expect(!witnessed.isViolation, "gave \(witnessed)")
    }
}
