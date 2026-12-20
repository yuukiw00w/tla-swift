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
