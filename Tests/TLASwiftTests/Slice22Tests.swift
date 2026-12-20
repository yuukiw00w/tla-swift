import Testing
@testable import TLASwift

/// Twenty-second slice: the corpus batch grows to every eligible
/// test in expressions/standard/checker (3280; the 6000 limit is
/// above the eligible count), 94.5% at the start. First: checker
/// mode verdict semantics (-continue / -dfid / -invlevel),
/// ASSUME-context handling, and TLCExt/TLCGet edges.
struct Slice22Tests {
    private func checkModule(
        _ body: String, config: String = "INIT Init\nNEXT Next\n",
        extends: String = "Integers, TLC",
        checkDeadlock: Bool = false, options: CheckOptions = CheckOptions(),
        modules: [String: String] = [:]
    ) throws -> CheckResult {
        try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS \(extends)
                \(body)
                ====
                """,
            config: config, checkDeadlock: checkDeadlock,
            options: options, modules: modules
        )
    }

    private func expectHolds(
        _ test: String, extends: String = "Naturals, TLC, TLCExt",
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

    private func expectCrashes(
        _ test: String, extends: String = "Naturals, TLC, TLCExt",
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
        #expect(result.isCrash, "\(test) gave \(result)")
    }

    // MARK: -continue / -dfid / -invlevel

    @Test func continueStopsAtInvariantCrash() throws {
        var options = CheckOptions()
        options.continueAfterViolation = true
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Inv == 1 \\div (1 - x) >= 0
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            options: options
        )
        #expect(result.isCrash, "\(result)")
        #expect(result.exploredStates == 2, "\(result)")
    }

    @Test func continueLivenessFailureWinsOverRecordedViolation() throws {
        var options = CheckOptions()
        options.continueAfterViolation = true
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            Inv == x = 0
            Prop == <>(x = 5)
            """,
            config: "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n",
            options: options
        )
        guard case .temporalViolated = result else {
            Issue.record("expected temporal violation, got \(result)")
            return
        }
    }

    @Test func continueFalsePostconditionWinsOverRecordedViolation() throws {
        var options = CheckOptions()
        options.continueAfterViolation = true
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Inv == x = 0
            Post == TLCGet("level") = 1
            """,
            config: """
                INIT Init
                NEXT Next
                INVARIANT Inv
                POSTCONDITION Post
                """,
            options: options
        )
        guard case .postconditionViolated = result else {
            Issue.record("expected postcondition violation, got \(result)")
            return
        }
    }

    @Test func dfidReachingLimitIsSuccessNotBound() throws {
        var options = CheckOptions()
        options.depthFirstDepth = 3
        let exact = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            """,
            options: options
        )
        #expect(exact == .noViolationExhausted(exploredStates: 3),
                "\(exact)")
        let cut = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            """,
            options: options
        )
        #expect(cut == .noViolationExhausted(exploredStates: 3),
                "\(cut)")
    }

    @Test func dfidOneIsRejected() throws {
        var options = CheckOptions()
        options.depthFirstDepth = 1
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                VARIABLE x
                Init == x = 0
                Next == x' = (x + 1) % 3
                """,
                options: options
            )
        }
    }

    @Test func dfidRefusesLivenessProperty() throws {
        var options = CheckOptions()
        options.depthFirstDepth = 10
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                VARIABLE x
                Init == x = 0
                Next == x' = IF x < 2 THEN x + 1 ELSE x
                Spec == Init /\\ [][Next]_x
                Prop == <>(x = 2)
                """,
                config: "SPECIFICATION Spec\nPROPERTY Prop\n",
                options: options
            )
        }
    }

    @Test func dfidImpliedActionErrorIsActionViolation() throws {
        var options = CheckOptions()
        options.depthFirstDepth = 10
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Prop == [][1 \\div (1 - x') >= 0]_x
            """,
            config: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            options: options
        )
        guard case .actionViolated = result else {
            Issue.record("expected action violation, got \(result)")
            return
        }
    }

    @Test func impliedActionConjunctionSplits() throws {
        var options = CheckOptions()
        options.depthFirstDepth = 10
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Prop == [][x' = x + 1]_x /\\ [][x' < 2]_x
            """,
            config: "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            options: options
        )
        guard case .actionViolated = result else {
            Issue.record("expected action violation, got \(result)")
            return
        }
    }

    @Test func dfidInitOnlyIsSuccess() throws {
        var options = CheckOptions()
        options.depthFirstDepth = 10
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            """,
            config: "INIT Init\n",
            checkDeadlock: true,
            options: options
        )
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "\(result)")
    }

    @Test func invlevelFailsAtFirstStateAtLevel() throws {
        var options = CheckOptions()
        options.invariantLevel = 2
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 3
            """,
            options: options
        )
        guard case .violated(let violation) = result else {
            Issue.record("expected violation, got \(result)")
            return
        }
        #expect(violation.trace.count == 2, "\(result)")
    }

    // MARK: ASSUME-only modules

    @Test func assumeOnlyModuleSucceedsWithoutDeadlock() throws {
        let result = try checkModule(
            """
            Test == TLCGet("level") = 0
            ASSUME Test
            """,
            config: "",
            checkDeadlock: true
        )
        #expect(result == .noViolationExhausted(exploredStates: 0),
                "\(result)")
    }

    @Test func assumeReferencedDefinitionIsNotAnInvariant() throws {
        // With a real spec present, a definition used only by an
        // ASSUME must not be inferred as an invariant (it would be
        // re-evaluated at level 1 and fail).
        let result = try checkModule(
            """
            VARIABLE x
            Test == TLCGet("level") = 0
            ASSUME Test
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            """,
            config: "",
            checkDeadlock: true
        )
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "\(result)")
    }

    @Test func assumeStatsWorkerIsZero() throws {
        let result = try checkModule(
            """
            Test == TLCGet("stats").worker = 0
                /\\ TLCGet("stats").distinct = 0
            ASSUME Test
            """,
            config: ""
        )
        #expect(result == .noViolationExhausted(exploredStates: 0),
                "\(result)")
    }

    // MARK: AssertError / messages / registers

    @Test func assertErrorRequiresLiteralString() throws {
        try expectCrashes(
            """
            Msg == "The second argument of \\\\div is 0."
            Test == ~AssertError(Msg, 1 \\div 0)
            """
        )
        try expectCrashes(
            """
            Test == ~AssertError(
                "The second argument of \\\\div is 0." \\o "", 1 \\div 0)
            """
        )
        try expectHolds(
            """
            Test == AssertError(
                "The second argument of \\\\div is 0.", 1 \\div 0)
            """
        )
    }

    @Test func assertErrorExactMessages() throws {
        try expectHolds(
            """
            Test == AssertError("The first argument of Assert evaluated to FALSE; the second argument was:\\n\\"m\\"", Assert(FALSE, "m"))
            """
        )
        try expectHolds(
            """
            Test == AssertError(
                "Attempted to apply Head to the empty sequence.",
                Head(<<>>))
            """,
            extends: "Sequences, TLC, TLCExt"
        )
        try expectHolds(
            """
            Test == AssertError("The argument of Len should be a sequence, but instead it is:\\n3", Len(3))
            """,
            extends: "Sequences, TLC, TLCExt"
        )
    }

    @Test func tlcSetSystemProperty() throws {
        try expectHolds(
            """
            Test == TLCSet("-Dname", 1) /\\ TLCGet("-Dname") = "1"
            """
        )
        try expectHolds(
            """
            Test == TLCSet("-Dname", "v")
                /\\ TLCGet("-Dname") = "\\"v\\""
            """
        )
        try expectHolds(
            """
            Test == TLCSet("-Dname", <<1, 2>>)
                /\\ TLCGet("-Dname") = "<<1, 2>>"
            """
        )
    }

    @Test func tlcFpInfiniteSetFails() throws {
        try expectCrashes("Test == TLCFP(Nat) = TLCFP(Nat)")
    }

    @Test func getOrDefaultOnlyConsultsRegisters() throws {
        try expectHolds(
            """
            Test == TLCGetOrDefault("level", "d") = "d"
                /\\ TLCGetOrDefault("s:unset", "d") = "d"
                /\\ TLCSet("s:set", 7)
                /\\ TLCGetOrDefault("s:set", "d") = 7
            """
        )
    }

    @Test func constantPostconditionRejected() throws {
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                VARIABLE x
                Init == x = 0
                Next == x' = x
                Post == TRUE
                """,
                config: "INIT Init\nNEXT Next\nPOSTCONDITION Post\n"
            )
        }
    }

    // MARK: Simulation modes and TLCGet records

    private func simulate(
        _ body: String, config: String, traces: Int = 1, depth: Int = 5,
        checkDeadlock: Bool = true, reward: Bool = false
    ) throws -> CheckResult {
        var options = CheckOptions()
        options.simulation = .init(traces: traces, depth: depth)
        options.simulation?.reinforcementLearning = reward
        return try checkModule(
            body, config: config, checkDeadlock: checkDeadlock,
            options: options)
    }

    @Test func simulateConstraintFilteredSuccessorIsDeadlock() throws {
        let state = try simulate(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Con == x < 2
            """,
            config: "INIT Init\nNEXT Next\nCONSTRAINT Con\n")
        guard case .deadlocked = state else {
            Issue.record("expected deadlock, got \(state)")
            return
        }
        let action = try simulate(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Con == x' < 2
            """,
            config: "INIT Init\nNEXT Next\nACTION_CONSTRAINT Con\n")
        guard case .deadlocked = action else {
            Issue.record("expected deadlock, got \(action)")
            return
        }
    }

    @Test func simulateConstraintRemovingAllInitialCrashes() throws {
        let result = try simulate(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x
            Con == x > 0
            """,
            config: "INIT Init\nNEXT Next\nCONSTRAINT Con\n")
        #expect(result.isCrash, "\(result)")
    }

    @Test func simulateStatsFields() throws {
        let result = try simulate(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
                /\\ TLCGet("stats").distinctvalues = -1
                /\\ TLCGet("stats").distinct = -1
                /\\ TLCGet("stats").behavior.id >= 1
                /\\ TLCGet("stats").levelmean >= 0
                /\\ TLCGet("stats").levelvariance >= 0
            """,
            config: "INIT Init\nNEXT Next\n", traces: 2, depth: 2,
            checkDeadlock: false)
        #expect(result == .noViolationExhausted(exploredStates: 6),
                "\(result)")
    }

    @Test func specAndActionRecords() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 3
            Inv == {v.name : v \\in TLCGet("spec").invariants} = {"Inv"}
                /\\ {v.name : v \\in TLCGet("spec").inits} = {"Init"}
                /\\ DOMAIN TLCGet("action").location
                    = {"beginLine", "beginColumn", "endLine",
                       "endColumn", "module"}
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "\(result)")
    }

    @Test func simulateLivenessViolation() throws {
        let result = try simulate(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            Prop == <>(x = 1)
            """,
            config: "SPECIFICATION Spec\nPROPERTY Prop\n",
            depth: 3, checkDeadlock: false)
        guard case .temporalViolated = result else {
            Issue.record("expected temporal violation, got \(result)")
            return
        }
    }

    @Test func simulateRewardReadsPrimed() throws {
        let result = try simulate(
            """
            VARIABLE x
            Init == x = 0
            A == x' = (x + 1) % 3
            B == x' = x
            Next == A \\/ B
            Reward == x'
            """,
            config: "INIT Init\nNEXT Next\n_RL_REWARD Reward\n",
            traces: 2, depth: 4, checkDeadlock: false, reward: true)
        #expect(!result.isCrash, "\(result)")
    }

    @Test func traceWithUnassignedVariableFails() throws {
        // In Init the failure surfaces from lowering (a thrown
        // error, as other Init evaluation failures do).
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                VARIABLE x
                Init == Trace = <<>> /\\ x = 0
                Next == UNCHANGED x
                """,
                extends: "TLCExt, TLC, Sequences")
        }
        let post = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x
            Post == PrintT(Trace)
            """,
            config: "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
            extends: "TLCExt, TLC, Naturals, Sequences")
        #expect(post.isCrash, "\(post)")
    }

    @Test func stepPredicatePrimesInsideTuple() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 3
            Act == PrintT(<<x, x', Trace>>)
                /\\ PrintT(<<TLCGet("level"), TLCGet("level")'>>)
            """,
            config: "INIT Init\nNEXT Next\nACTION_CONSTRAINT Act\n",
            extends: "TLCExt, TLC, Naturals, Sequences")
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "\(result)")
    }

    @Test func cacheIsPerStateForStateLevel() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 3
            Inv == TLCCache(Print(x, x), 0) = x
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            extends: "TLCExt, TLC, Naturals, Sequences")
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "\(result)")
    }

    // MARK: Membership, SANY, Bags, finiteness, Json, CHOOSE

    @Test func structuredMembershipTypeErrors() throws {
        // Wrong-typed elements throw; an untyped model value is
        // simply not a member.
        try expectCrashes(
            "Test == 1 \\in Seq(Nat)", extends: "Sequences, Naturals")
        try expectCrashes(
            "Test == 1 \\in [a : Nat]", extends: "Naturals")
        try expectCrashes(
            "Test == <<1>> \\in [a : Nat]", extends: "Naturals")
        try expectCrashes(
            "Test == 1 \\in [Nat -> Nat]", extends: "Naturals")
        try expectHolds(
            "Test == TLCModelValue(\"mv\") \\notin {1} \\X {2}",
            extends: "Integers, TLC")
        try expectHolds(
            "Test == <<1, 2>> \\in {<<a, b>> \\in Seq(Nat) : TRUE}",
            extends: "Sequences, Naturals")
        try expectCrashes(
            "Test == <<1>> \\in {<<a, b>> \\in Seq(Nat) : TRUE}",
            extends: "Sequences, Naturals")
    }

    @Test func sanySemanticRejections() throws {
        // LAMBDA as a value, recursive operator with an operator
        // parameter, undeclared recursion, duplicate record field.
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                F == LAMBDA x : x
                VARIABLE x
                Init == x = 0
                Next == x' = x
                """, extends: "Integers")
        }
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                RECURSIVE Map(_, _)
                Map(s, f(_)) == s
                VARIABLE x
                Init == x = 0
                Next == x' = x
                """, extends: "Integers")
        }
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                R(n) == IF n = 0 THEN 0 ELSE R(n - 1)
                VARIABLE x
                Init == x = 0
                Next == x' = x
                """, extends: "Integers")
        }
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                Test == [a |-> 1, a |-> 2]
                VARIABLE x
                Init == x = 0
                Next == x' = x
                """, extends: "Integers")
        }
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                RECURSIVE Missing(_)
                VARIABLE x
                Init == x = 0
                Next == x' = x
                """, extends: "Integers")
        }
    }

    @Test func bagsUncheckedMerge() throws {
        try expectHolds(
            "Test == BagOfAll(LAMBDA x : x, 1 :> \"a\") = (1 :> \"a\")",
            extends: "Bags, TLC, Naturals")
        try expectHolds(
            "Test == BagUnion({3}) = 3",
            extends: "Bags, TLC, Naturals")
        try expectCrashes(
            "Test == BagCardinality(1 :> 0) = 0",
            extends: "Bags, TLC, Naturals")
        try expectCrashes(
            "Test == BagUnion({1 :> 2147483647, 1 :> 1}) = EmptyBag",
            extends: "Bags, TLC, Naturals")
    }

    @Test func finitenessAndCardinalityEdges() throws {
        try expectHolds(
            "Test == IsFiniteSet(<<1>>)",
            extends: "FiniteSets, Naturals")
        try expectHolds(
            "Test == IsFiniteSet([i \\in 1..2 |-> i])",
            extends: "FiniteSets, Naturals")
        try expectCrashes(
            "Test == Cardinality(Seq({})) = 1",
            extends: "FiniteSets, Sequences")
        try expectCrashes(
            "Test == IsFiniteSet(Nat \\cap Nat)",
            extends: "FiniteSets, Naturals")
        try expectCrashes(
            "Test == IsFiniteSet(Nat \\ Nat)",
            extends: "FiniteSets, Naturals")
        try expectHolds(
            "Test == Cardinality([Nat -> {}]) = 0",
            extends: "FiniteSets, Naturals")
        try expectHolds(
            "Test == IsFiniteSet([Nat -> {1, 2}]) = FALSE",
            extends: "FiniteSets, Naturals")
    }

    @Test func jsonEdges() throws {
        try expectHolds(
            "Test == ToJsonObject([i \\in {} |-> i]) = \"[]\"",
            extends: "Json, TLC, Naturals")
        try expectCrashes(
            "Test == ToJson({1, \"a\"}) = \"\"",
            extends: "Json, TLC, Naturals")
    }

    @Test func chooseNormalizationAndLazySubset() throws {
        try expectCrashes(
            "Test == (CHOOSE x \\in {1, \"a\"} : TRUE) = 1",
            extends: "Integers")
        try expectHolds(
            "Test == (CHOOSE s \\in SUBSET (1..30) : s # {}) = {1}",
            extends: "Integers")
        try expectHolds(
            "Test == (CHOOSE s \\in SUBSET (1..30) : TRUE) = {}",
            extends: "Integers")
    }

    @Test func subSeqBoundsAndHeadString() throws {
        try expectHolds(
            "Test == SubSeq(<<1, 2>>, 9, 3) = <<>>",
            extends: "Sequences, Naturals")
        try expectCrashes(
            "Test == SubSeq(<<1, 2>>, 1, 3) = <<1, 2>>",
            extends: "Sequences, Naturals")
        try expectCrashes(
            "Test == SubSeq(\"abc\", 1, 4) = \"abc\"",
            extends: "Sequences, Naturals")
        try expectCrashes(
            "Test == Head(\"abc\") = \"a\"",
            extends: "Sequences, Naturals")
    }

    @Test func setRepresentationEdges() throws {
        try expectHolds(
            "Test == ({1} \\X {2}) \\X {3} = {<<<<1, 2>>, 3>>}",
            extends: "Integers")
        try expectHolds(
            "Test == Cardinality({<<1, 2>>, [i \\in 1..2 |-> i], "
                + "(1 :> 1 @@ 2 :> 2)}) = 1",
            extends: "Integers, FiniteSets, TLC")
        try expectCrashes(
            "Test == Nat \\subseteq Int", extends: "Integers")
    }

    @Test func infixDefinitionByNameAndDepth() throws {
        try expectHolds(
            """
            Apply2(f(_, _), a, b) == f(a, b)
            a ++ b == a * 10 + b
            Test == Apply2(++, 1, 2) = 12
            """, extends: "Integers")
        try expectHolds(
            """
            RECURSIVE R(_)
            R(n) == IF n = 0 THEN 0 ELSE 1 + R(n - 1)
            Test == R(500) = 500
            """, extends: "Integers")
    }

    // MARK: Batch 4 (config validation, module availability, misc)

    @Test func configValidation() throws {
        // Constant FALSE invariant/constraint/Init, duplicate
        // CHECK_DEADLOCK, parameterized ACTION_CONSTRAINT,
        // temporal _POSSIBLE, ENABLED in ASSUME.
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                VARIABLE x
                Init == x = 0
                Next == x' = x
                Inv == FALSE
                """, config: "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        }
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                VARIABLE x
                Init == FALSE
                Next == UNCHANGED x
                """)
        }
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                VARIABLE x
                Init == x = 0
                Next == x' = x
                """,
                config: "INIT Init\nNEXT Next\n"
                    + "CHECK_DEADLOCK TRUE\nCHECK_DEADLOCK FALSE\n")
        }
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                VARIABLE x
                Init == x = 0
                Next == x' = x + 1
                Con(v) == v
                """,
                config: "INIT Init\nNEXT Next\n"
                    + "ACTION_CONSTRAINT Con\n")
        }
        #expect(throws: TLAError.self) {
            _ = try checkModule(
                """
                VARIABLE x
                ASSUME ENABLED TRUE
                Init == x = 0
                Next == x' = x
                """)
        }
    }

    @Test func moduleAvailabilityAndScope() throws {
        #expect(throws: TLAError.self) {
            _ = try checkTLA(
                source: """
                    ---- MODULE M ----
                    EXTENDS AnySet
                    Test == TRUE
                    ====
                    """, config: nil)
        }
        #expect(throws: TLAError.self) {
            _ = try expectHolds(
                "Test == RandomSubsetSet(0, \"0\", {1}) = {}",
                extends: "Randomization, FiniteSets, Naturals")
        }
        #expect(throws: TLAError.self) {
            _ = try expectHolds(
                "Test == LET a == b  b == 1 IN a = 1",
                extends: "Integers")
        }
        #expect(throws: TLAError.self) {
            _ = try expectHolds(
                "Test == \\E x \\in 1..2, y \\in 1..x : TRUE",
                extends: "Integers")
        }
        #expect(throws: TLAError.self) {
            _ = try expectHolds(
                "F(a) == a\nInc(x) == x\nTest == F(Inc) = 1",
                extends: "Integers")
        }
        #expect(throws: TLAError.self) {
            _ = try expectHolds(
                "Test == -1 = 0", extends: "Naturals")
        }
    }

    @Test func miscBatch4Semantics() throws {
        try expectCrashes(
            "Test == 7 % -2 = 1", extends: "Integers")
        try expectHolds(
            "Test == <<1, 2>> @@ <<3, 4, 5>> = <<1, 2, 5>>",
            extends: "TLC, Naturals")
        try expectCrashes(
            "Test == ((1 :> 2) @@ (\"a\" :> 3))[1] = 2",
            extends: "Integers, TLC")
        try expectCrashes(
            "Test == PrintT({1, \"a\"})", extends: "TLC, Naturals")
        try expectCrashes(
            "Test == PrintT(Nat \\cup {1})", extends: "TLC, Naturals")
        try expectHolds(
            "Test == ToString(1..3) = \"1..3\"",
            extends: "TLC, Naturals")
        try expectCrashes(
            "Test == ToJsonArray([a |-> 1]) = \"\"",
            extends: "Json, TLC, Naturals")
        try expectHolds(
            "Test == \\E <<a, b>> \\in {<<1, 2>>, <<1, 2, 3>>} : a = 1",
            extends: "Integers")
        // Named INSTANCE arithmetic operator.
        let named = try checkTLA(
            source: """
                ---- MODULE M ----
                EXTENDS TLC
                N == INSTANCE Naturals
                Test == N!+(1, 2) = 3 /\\ 3 \\in N!Nat
                ASSUME Test
                ====
                """, config: nil)
        #expect(named == .noViolationExhausted(exploredStates: 0),
                "\(named)")
    }

    @Test func possibleActionPredicateWitnessed() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 3
            Pred == x = 2 /\\ x' = 0
            """,
            config: "INIT Init\nNEXT Next\n_POSSIBLE Pred\n")
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "\(result)")
    }

    @Test func tupleBinderInNext() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Inv == x = 0
            A(i) == x' = i
            Next == \\E <<i, j>> \\in {<<1, 2>>} : A(i + j)
            """,
            config: "INIT Init\nNEXT Next\n")
        // x goes 0 -> 3 -> 3 ...: two states, no invariant named.
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "\(result)")
    }
}
