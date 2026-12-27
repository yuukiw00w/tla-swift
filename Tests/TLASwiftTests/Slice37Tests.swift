import Testing
@testable import TLASwift

/// Thirty-seventh slice: the corpus remainder. Of the 37 failures
/// in the full 3280 batch, 17 are the predicate solver's logical
/// semantics where TLC fails on left-to-right evaluation order
/// (deliberate deviation, kept). The rest are fixed here: primed
/// expressions reached lazily, CHOOSE ordering (string/model-value
/// intern order), lazy-function edges, and assorted TLC semantics.
struct Slice37Tests {
    private func checkModule(
        _ body: String, config: String = "INIT Init\nNEXT Next\n",
        extends: String = "Integers, TLC",
        options: CheckOptions = CheckOptions()
    ) throws -> CheckResult {
        try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS \(extends)
                \(body)
                ====
                """,
            config: config, options: options
        )
    }

    private func expectHolds(
        _ test: String, extends: String = "Naturals, TLC, TLCExt",
        config: String = ""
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
            config: config + "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        )
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "\(test) gave \(result)")
    }

    private func expectCrashes(
        _ test: String, extends: String = "Naturals, TLC, TLCExt",
        config: String = ""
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
            config: config + "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        )
        #expect(result.isCrash, "\(test) gave \(result)")
    }

    // MARK: Primed expressions reached lazily

    @Test func enabledOfLambdaApplication() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x
            F == [i \\in 1..2 |-> x' = i]
            Inv == PrintT(ENABLED F[1])
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            extends: "Naturals, TLC"
        )
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func definitionContainingPrimeAssigns() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            V == x'
            Next == V = 1 /\\ PrintT(x')
            """,
            extends: "Naturals, TLC"
        )
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func primedArgumentReadLazily() throws {
        let result = try checkModule(
            """
            VARIABLE x
            F(a) == a'
            Init == x = 0
            Next == /\\ x < 2
                    /\\ x' = x + 1
                    /\\ F(x) = x + 1
            Spec == Init /\\ [][Next]_x
            """,
            config: "SPECIFICATION Spec\n",
            extends: "Integers"
        )
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    // MARK: CHOOSE ordering

    @Test func chooseStringFirstAppearanceOrder() throws {
        try expectHolds(
            "Test == (CHOOSE x \\in {\"zzq\", \"zza\"} : TRUE) = \"zzq\"",
            extends: "Integers"
        )
    }

    @Test func chooseStringEarlierDefinitionFlipsOrder() throws {
        try expectHolds(
            """
            First == "zzs"
            Test == (CHOOSE x \\in {"zzr", "zzs"} : TRUE) = First
            """,
            extends: "Integers"
        )
    }

    @Test func chooseRuntimeStringComesLast() throws {
        try expectHolds(
            "Test == (CHOOSE x \\in {\"zzb\" \\o \"zzc\", \"zzd\"} : TRUE) = \"zzd\"",
            extends: "Integers, Sequences"
        )
    }

    @Test func chooseModelValuesByNameToken() throws {
        let result = try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS Integers
                CONSTANT mvb, mva
                Test == (CHOOSE x \\in {mva, mvb} : TRUE) = mvb
                ASSUME Test
                ====
                """,
            config: "CONSTANT mvb = mvb\nCONSTANT mva = mva\n"
        )
        #expect(result == .noViolationExhausted(exploredStates: 0),
                "gave \(result)")
    }

    // MARK: Lazy function edges

    @Test func exceptOnLazyFunctionChangedKey() throws {
        try expectHolds(
            "Test == LET f == [[x \\in Nat |-> x] EXCEPT ![1] = 7] "
                + "IN f[1] = 7 /\\ f[2] = 2",
            extends: "Integers"
        )
    }

    @Test func domainForcesReducibleFunction() throws {
        try expectCrashes(
            "Test == DOMAIN [x \\in 1..2 |-> 1 \\div 0] = 1..2",
            extends: "Integers"
        )
    }

    @Test func selectFieldOfStringFunctionCrashes() throws {
        try expectCrashes(
            "Test == [s \\in STRING |-> s].a = \"a\"",
            extends: "Integers"
        )
    }

    @Test func tupleBinderLazyAcceptsFunction() throws {
        try expectHolds(
            "Test == [<<a, b>> \\in Nat \\X Nat |-> a + b]"
                + "[[i \\in 1..2 |-> i]] = 3",
            extends: "Integers"
        )
    }

    @Test func domainOfNonReducibleFunctionSkipsBody() throws {
        // A product or SUBSET domain is not reducible: DOMAIN
        // does not run the body, unlike an interval domain.
        try expectHolds(
            "Test == DOMAIN [p \\in {1} \\X {2} |-> 1 \\div 0] "
                + "= {<<1, 2>>}",
            extends: "Integers"
        )
        try expectHolds(
            "Test == DOMAIN [x \\in SUBSET {1} |-> 1 \\div 0] "
                + "= {{}, {1}}",
            extends: "Integers"
        )
    }

    @Test func lambdaApplyInInitIsNotGenerator() throws {
        #expect(throws: TLAError.self) {
            try checkModule(
                """
                VARIABLE x
                Next == UNCHANGED x
                F == [i \\in 1..2 |-> x = i]
                Init == F[2] /\\ PrintT(x)
                """,
                extends: "Naturals, TLC"
            )
        }
    }

    @Test func lambdaApplyOutsideDomainInNextCrashes() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            F == [i \\in 1..2 |-> x' = i]
            Next == F[3]
            """,
            extends: "Naturals, TLC"
        )
        #expect(result.isCrash, "gave \(result)")
    }

    @Test func tupleBinderWithPlain() throws {
        try expectHolds(
            "Test == [<<a, b>> \\in {<<1, 2>>}, c \\in {3} |-> a + b + c]"
                + "[<<1, 2>>, 3] = 6",
            extends: "Integers"
        )
    }

    // MARK: Assorted TLC semantics

    @Test func natWithStringSetIncomparable() throws {
        try expectCrashes(
            "Test == Cardinality({Nat, STRING}) = 2",
            extends: "Integers, FiniteSets"
        )
    }

    @Test func typedModelValueRejectedAgainstRecord() throws {
        try expectCrashes(
            """
            CONSTANT t_1
            Test == [a |-> 1] # t_1
            """,
            extends: "Integers",
            config: "CONSTANT t_1 = t_1\n"
        )
    }

    @Test func unionLazyMemberSmallerSetFirst() throws {
        try expectCrashes(
            "Test == 1 \\in UNION {1..2, {\"a\"}}",
            extends: "Integers"
        )
    }

    @Test func duplicateAnyInSetFails() throws {
        try expectCrashes(
            "Test == Cardinality({Any, Any}) = 1",
            extends: "TLC, FiniteSets"
        )
    }

    @Test func bagDiffOverflowChecked() throws {
        try expectCrashes(
            "Test == (1 :> 2147483647) (-) (1 :> -1) = EmptyBag",
            extends: "Bags, TLC, Integers"
        )
    }

    @Test func randomElementFunctionSet() throws {
        try expectHolds(
            "Test == PrintT(RandomElement([1..5 -> 1..100]))",
            extends: "TLC, Naturals"
        )
    }

    @Test func recursiveOperatorParameterArityChecked() throws {
        // Slice 155: SANY checks only the last parameter
        // against a RECURSIVE declaration's plain slots
        // (tla-ts #2627), so Map(f(_), s) is accepted and
        // runs, as in TLC. This test pinned a rejection
        // when the corpus recorded correct: for it.
        let result = try checkTLA(
            source: """
                ---- MODULE CorpusCase ----
                EXTENDS Integers, Sequences
                RECURSIVE Map(_, _)
                Map(f(_), s) == IF s = <<>> THEN <<>> ELSE <<f(Head(s))>> \\o Map(f, Tail(s))
                Test == Map(LAMBDA x : x + 1, <<1, 2>>) = <<2, 3>>
                VARIABLE conformance_state
                Init == conformance_state = TRUE
                Next == UNCHANGED conformance_state
                Inv == conformance_state /\\ Test
                ====
                """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        )
        #expect(
            result == .noViolationExhausted(exploredStates: 1),
            "gave \(result)")
    }
}
