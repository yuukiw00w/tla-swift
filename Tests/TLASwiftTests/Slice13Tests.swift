import Foundation
import Testing
@testable import TLASwift

/// The thirteenth slice: the standard modules the 900-test corpus
/// batch hits most (TLCExt, Json, then Bags and Randomization as
/// capacity allowed), `.cfg` POSTCONDITION, and the TLC registers
/// (`TLCGet`/`TLCSet`) those need. Cases are derived from the corpus
/// tests in tla-ts's conformance suite, reduced to small modules and
/// checked the way the corpus harness checks an expression test.
@Suite(.serialized)
struct Slice13Tests {
    private func checkExpression(
        _ test: String, extends: String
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

    private func expectHolds(_ test: String, extends: String) throws {
        let result = try checkExpression(test, extends: extends)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "\(test) gave \(result)")
    }

    private func expectCrash(_ test: String, extends: String) throws {
        let result = try checkExpression(test, extends: extends)
        #expect(result.isCrash, "\(test) gave \(result)")
    }

    // MARK: Json

    @Test func toJsonScalarsAndFunctions() throws {
        // Json.tla: a function on 1..n is a JSON array, any other
        // function is an object whose keys print bare (strings) or
        // via ToString (everything else); a set is an array in
        // canonical order; a record is an object.
        try expectHolds(
            "Test == ToJson(\"a b\" :> 1) = \"{\\\"a b\\\":1}\"",
            extends: "Json, TLC, Naturals")
        try expectHolds(
            #"Test == ToJson([i \in 1..2 |-> i]) = "[1,2]""#,
            extends: "Json, TLC, Naturals")
        try expectHolds(
            "Test == ToJson([i \\in 0..1 |-> i]) = \"{\\\"0\\\":0,\\\"1\\\":1}\"",
            extends: "Json, TLC, Naturals")
        try expectHolds(
            "Test == ToJson([a |-> [b |-> {2, 1}]]) = \"{\\\"a\\\":{\\\"b\\\":[1,2]}}\"",
            extends: "Json, TLC, Naturals")
        try expectHolds(
            "Test == ToJson(TRUE :> 1) = \"{\\\"TRUE\\\":1}\"",
            extends: "Json, TLC, Naturals")
        try expectHolds(
            "Test == ToJson(<<1>> :> 1) = \"{\\\"<<1>>\\\":1}\"",
            extends: "Json, TLC, Naturals")
        try expectHolds(
            #"Test == ToJson(3..1) = "[]""#,
            extends: "Json, TLC, Naturals")
        try expectHolds(
            "Test == ToJson(\"\\\\\") = \"\\\"\\\\\\\\\\\"\"",
            extends: "Json, TLC, Naturals")
        // Slice 22: a record is no array (corpus array_record).
        try expectCrash(
            "Test == ToJsonArray([a |-> 1]) = \"\"",
            extends: "Json, TLC, Naturals")
        try expectHolds(
            "Test == ToJsonObject(<<<<1>>>>) = \"{\\\"0\\\":[1]}\"",
            extends: "Json, TLC, Naturals")
    }

    @Test func toJsonRejectsInfiniteSets() throws {
        try expectCrash(
            #"Test == ToJson(Nat) = """#, extends: "Json, TLC, Naturals")
        try expectCrash(
            #"Test == ToJsonArray(Nat) = """#, extends: "Json, TLC, Naturals")
        try expectCrash(
            #"Test == ToJsonObject("a") = """#, extends: "Json, TLC, Naturals")
        try expectCrash(
            "Test == JsonDeserialize(1) = 0", extends: "Json, TLC, Naturals")
    }

    @Test func jsonSerializeRoundTrip() throws {
        // Serialize writes a real file (relative to the working
        // directory, as TLC does); the harness runs each test in a
        // temp directory. Here the file lands in a temp directory
        // too, via an absolute path.
        let directory = FileManager.default.temporaryDirectory
            .appendingPathComponent("tla-swift-json-\(UUID().uuidString)")
        try FileManager.default.createDirectory(
            at: directory, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: directory) }
        let path = directory.appendingPathComponent("sub/out.json").path
        let ndPath = directory.appendingPathComponent("out.ndjson").path
        try expectHolds(
            """
            Test == JsonSerialize("\(path)", "a" :> 1)
                    /\\ JsonDeserialize("\(path)") = [a |-> 1]
            """,
            extends: "Json, TLC, Naturals")
        try expectHolds(
            """
            Test == ndJsonSerialize("\(ndPath)", <<{2, 1}, "x">>)
                    /\\ ndJsonDeserialize("\(ndPath)") = <<<<1, 2>>, "x">>
            """,
            extends: "Json, TLC, Naturals")
        #expect(FileManager.default.fileExists(atPath: path))
    }

    // MARK: TLCExt

    @Test func assertEqAndAssertError() throws {
        try expectHolds(
            "Test == AssertEq(1, 1) /\\ ~AssertEq(1, 2)",
            extends: "TLCExt, TLC, Naturals")
        try expectCrash(
            "Test == AssertEq(1 \\div 0, 1)", extends: "TLCExt, TLC, Naturals")
        // AssertError(err, exp) is TRUE exactly when evaluating exp
        // fails with err; a lazy function body is not forced.
        try expectHolds(
            #"Test == AssertError("The second argument of \\div is 0.", 1 \div 0)"#,
            extends: "TLCExt, TLC, Naturals")
        try expectHolds(
            #"Test == ~AssertError("", 1 \div 0)"#,
            extends: "TLCExt, TLC, Naturals")
        // A function constructor with a finite domain is forced, so
        // the failing body is seen by AssertError.
        try expectHolds(
            #"Test == AssertError("The second argument of \\div is 0.", [i \in 1..1 |-> i \div 0])"#,
            extends: "TLCExt, TLC, Naturals")
        try expectHolds(
            #"Test == AssertError("The second argument of \\div is 0.", <<1, 1 \div 0>>)"#,
            extends: "TLCExt, TLC, Naturals")
    }

    @Test func tlcCacheAndFingerprint() throws {
        try expectHolds(
            "Test == TLCCache(1 + 1, 0) = 2", extends: "TLCExt, TLC, Naturals")
        try expectCrash(
            "Test == TLCCache(1, 1 \\div 0) = 1",
            extends: "TLCExt, TLC, Naturals")
        // A tuple and the equal function, and an interval and the
        // equal set, have one fingerprint (TLCFP is a function of
        // the value, not of how it was written).
        try expectHolds(
            "Test == TLCFP(<<1, 2>>) = TLCFP([i \\in 1..2 |-> i])",
            extends: "TLCExt, TLC, Naturals")
        try expectHolds(
            "Test == TLCFP(1..3) = TLCFP({1, 2, 3})",
            extends: "TLCExt, TLC, Naturals")
        try expectHolds(
            "Test == TLCFP(1) # TLCFP(2)", extends: "TLCExt, TLC, Naturals")
    }

    @Test func tlcModelValueAndEvalDefinition() throws {
        try expectHolds(
            #"Test == TLCModelValue("abc") = TLCModelValue("abc")"#,
            extends: "TLCExt, TLC, Naturals")
        try expectHolds(
            #"Test == TLCModelValue("") = TLCModelValue("")"#,
            extends: "TLCExt, TLC, Naturals")
        try expectHolds(
            #"Test == TLCModelValue("a") # 1"#,
            extends: "TLCExt, TLC, Naturals")
        // Typed model values (name contains "_") of different types
        // cannot even be compared in TLC.
        try expectCrash(
            #"Test == TLCModelValue("T_a") = TLCModelValue("U_a")"#,
            extends: "TLCExt, TLC, Naturals")
        try expectHolds(
            """
            D == 41
            Test == TLCEvalDefinition("D") = 41
            """,
            extends: "TLCExt, TLC, Naturals")
        try expectCrash(
            """
            F(a, b) == a
            Test == TLCEvalDefinition("F") = 0
            """,
            extends: "TLCExt, TLC, Naturals")
    }

    @Test func registersAndGetOrDefault() throws {
        try expectHolds(
            #"Test == TLCGetOrDefault(50, "d") = "d""#,
            extends: "TLCExt, TLC, Naturals")
        try expectHolds(
            #"Test == TLCGetOrDefault(-1, "d") = "d""#,
            extends: "TLCExt, TLC, Integers")
        try expectHolds(
            "Test == TLCSet(52, 1) /\\ TLCGetOrDefault(52, 2) = 1",
            extends: "TLCExt, TLC, Naturals")
        try expectHolds(
            "Test == TLCSet(53, 7) /\\ TLCGet(53) = 7",
            extends: "TLCExt, TLC, Naturals")
        // An unset numbered register is an evaluation failure.
        try expectCrash(
            "Test == TLCGet(99) = 0", extends: "TLCExt, TLC, Naturals")
    }

    @Test func traceAndCounterExample() throws {
        let module = """
            ---- MODULE TraceCase ----
            EXTENDS TLCExt, TLC, Naturals, Sequences
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 3
            Inv == Len(Trace) = TLCGet("level")
            ====
            """
        let result = try checkTLA(
            source: module, config: "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "got \(result)")
        // Outside a counterexample, CounterExample is the empty one
        // and ToTrace of a lookalike record is an error.
        try expectHolds(
            "Test == PrintT(CounterExample)", extends: "TLCExt, TLC, Naturals")
        try expectCrash(
            "Test == ToTrace([state |-> {}, action |-> {}]) = <<>>",
            extends: "TLCExt, TLC, Naturals")
    }

    @Test func pickSuccessor() throws {
        // PickSuccessor(TRUE) in an action constraint never prompts;
        // a successor that was already seen skips the guard too, so
        // this run needs no stdin. PickSuccessor in Next before the
        // primed variables are assigned is an evaluation failure
        // when its guard reads them.
        let module = """
            ---- MODULE PickCase ----
            EXTENDS TLCExt, TLC, Naturals, Sequences
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 3
            Act == PickSuccessor(x' # 0)
            ====
            """
        let result = try checkTLA(
            source: module,
            config: "INIT Init\nNEXT Next\nACTION_CONSTRAINT Act\n")
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "got \(result)")
    }

    // MARK: Bags

    @Test func bags() throws {
        let extends = "Bags, TLC, Integers"
        try expectHolds("Test == BagToSet(EmptyBag) = {}", extends: extends)
        try expectHolds(
            "Test == SetToBag(1..3) = <<1, 1, 1>>", extends: extends)
        try expectHolds(
            "Test == BagUnion({}) = EmptyBag", extends: extends)
        try expectHolds(
            "Test == BagUnion({1 :> 1, 1 :> 2}) = (1 :> 3)",
            extends: extends)
        try expectHolds(
            "Test == BagCardinality(1 :> 2 @@ 2 :> 3) = 5",
            extends: extends)
        try expectHolds(
            "Test == CopiesIn(1, 1 :> 0) = 0 /\\ CopiesIn(1, 1 :> -1) = -1",
            extends: extends)
        try expectHolds(
            "Test == BagIn(2, <<1, 1>>) /\\ ~BagIn(3, <<1, 1>>)",
            extends: extends)
        try expectHolds("Test == ~IsABag(3)", extends: extends)
        try expectHolds(
            "Test == IsABag([a |-> 1]) /\\ ~IsABag([a |-> 0])",
            extends: extends)
        try expectHolds("Test == ~IsABag(1 :> 0)", extends: extends)
        try expectHolds(
            "Test == BagOfAll(LAMBDA x : x + 1, 1 :> 2) = (2 :> 2)",
            extends: extends)
        try expectCrash("Test == BagIn(1, 3)", extends: extends)
        try expectCrash("Test == CopiesIn(1, 3) = 0", extends: extends)
        try expectCrash(
            "Test == BagCardinality(1 :> -1) = 0", extends: extends)
        try expectCrash(
            "Test == BagUnion({1 :> 1, 3}) = EmptyBag", extends: extends)
    }

    // MARK: Randomization

    @Test func randomization() throws {
        let extends = "Randomization, FiniteSets, Integers, TLC"
        // RandomSubset(k, S) is some k-subset of S; the checker
        // picks deterministically (canonical order), so properties
        // that hold for every pick are what a model may rely on.
        try expectHolds(
            "Test == RandomSubset(2, {1, 2}) = {1, 2}", extends: extends)
        try expectHolds(
            "Test == RandomSubset(0, {1, 2}) = {}", extends: extends)
        try expectHolds(
            "Test == Cardinality(RandomSubset(2, {1, 2, 3})) = 2",
            extends: extends)
        try expectHolds(
            "Test == Cardinality(RandomSubset(2, SUBSET {1, 2})) = 2",
            extends: extends)
        try expectHolds(
            "Test == Cardinality(RandomSetOfSubsets(4, 2, 1..6)) = 4",
            extends: extends)
        // TLC returns {} for RandomSubset(1, {}) rather than
        // failing (its RandomSubsetEmptyTest; corpus-verified in
        // slice 18, where this expectation was corrected).
        try expectHolds(
            "Test == RandomSubset(1, {}) = {}", extends: extends)
        try expectCrash(
            "Test == RandomSetOfSubsets(5, 1, {1, 2}) = {}",
            extends: extends)
        try expectCrash(
            "Test == RandomSetOfSubsets(1, 3, {1, 2}) = {}",
            extends: extends)
        try expectCrash(
            "Test == RandomSetOfSubsets(-1, 1, {1}) = {}",
            extends: extends)
        try expectCrash(
            "Test == RandomSubset(1, {x \\in Nat : x > 0}) = {}",
            extends: extends)
    }

    // MARK: POSTCONDITION

    private let postModule = """
        ---- MODULE PostCase ----
        EXTENDS Naturals, TLC, TLCExt, Sequences
        VARIABLE x
        Init == x = 0
        Next == x' = (x + 1) % 2
        Inv == x >= 0
        Post == TLCGet("level") = 0
        ====
        """

    @Test func postconditionTrueLeavesSuccess() throws {
        let result = try checkTLA(
            source: postModule,
            config: "INIT Init\nNEXT Next\nPOSTCONDITION Post\n")
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "got \(result)")
    }

    @Test func postconditionFalseIsReported() throws {
        let falseModule = postModule.replacingOccurrences(
            of: "Post == TLCGet(\"level\") = 0",
            with: "Post == TLCGet(\"distinct\") = 0")
        let falseResult = try checkTLA(
            source: falseModule,
            config: "INIT Init\nNEXT Next\nPOSTCONDITION Post\n")
        guard case .postconditionViolated(let violation) = falseResult else {
            Issue.record("expected postcondition violation, got \(falseResult)")
            return
        }
        #expect(violation.name == "Post")
        #expect(violation.exploredStates == 2)
    }

    @Test func postconditionReadingVariableCrashes() throws {
        // A postcondition has no state: reading a variable (or a
        // primed variable) is an evaluation failure, as in TLC.
        let module = postModule.replacingOccurrences(
            of: "Post == TLCGet(\"level\") = 0", with: "Post == x = 0")
        let result = try checkTLA(
            source: module,
            config: "INIT Init\nNEXT Next\nPOSTCONDITION Post\n")
        #expect(result.isCrash, "got \(result)")
    }

    @Test func postconditionRunsAfterViolation() throws {
        // CounterExample is available to the postcondition even when
        // the run failed; the verdict stays the invariant violation.
        let module = postModule.replacingOccurrences(
            of: "Inv == x >= 0", with: "Inv == x > 0"
        ).replacingOccurrences(
            of: "Post == TLCGet(\"level\") = 0",
            with: "Post == PrintT(CounterExample)")
        let result = try checkTLA(
            source: module,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n")
        guard case .violated = result else {
            Issue.record("expected invariant violation, got \(result)")
            return
        }
    }

    @Test func postconditionUnknownNameIsAnError() throws {
        #expect(throws: TLAError.self) {
            try checkTLA(
                source: postModule,
                config: "INIT Init\nNEXT Next\nPOSTCONDITION Missing\n")
        }
    }
}
