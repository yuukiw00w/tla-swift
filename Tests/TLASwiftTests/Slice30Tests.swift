import Testing
@testable import TLASwift

/// Thirtieth slice: evaluator speed. The model is prepared for
/// checking once — constant operators and constant subexpressions
/// fold to literals, small scalar operators inline at identifier /
/// literal arguments — and the hot loops stop copying the
/// environment dictionary per binder element / argument
/// combination. None of it may change a verdict, a state count, a
/// trace, or an error: folding never evaluates an impure or
/// failing expression at preparation time, never folds through a
/// shadowing binder, and never folds a set literal whose
/// membership search order is observable.
struct Slice30Tests {
    private func identifiers(in expression: Expr) -> [String] {
        var names: [String] = []
        if case .identifier(let name) = expression.kind {
            names.append(name)
        }
        for child in expressionChildren(of: expression) {
            names += identifiers(in: child)
        }
        return names
    }

    private func calls(in expression: Expr) -> [String] {
        var names: [String] = []
        if case .functionCall(let name, _) = expression.kind {
            names.append(name)
        }
        for child in expressionChildren(of: expression) {
            names += calls(in: child)
        }
        return names
    }

    private func prepared(
        _ source: String, config: String? = nil
    ) throws -> AnalyzedModel {
        let parsedConfig = try config.map { try parseTLAConfig(source: $0) }
        let lowered = try lowerTLAModule(
            source: source, config: parsedConfig, modules: [:])
        return preparedForChecking(lowered.model)
    }

    @Test func constantOperatorFoldsToLiteral() throws {
        let model = try prepared("""
            ---- MODULE Fold ----
            CONSTANT Participants
            VARIABLES messages
            Messages == [kind : {"prepared"}, from : Participants]
                        \\cup [kind : {"commit", "abort"}]
            TypeOK == messages \\subseteq Messages
            Init == messages = {}
            Next == messages' = messages \\cup {[kind |-> "commit"]}
            Spec == Init /\\ [][Next]_messages
            ====
            """, config: """
            SPECIFICATION Spec
            CONSTANT Participants = {p1, p2}
            INVARIANT TypeOK
            """)
        let invariant = try #require(model.invariants.first)
        #expect(!identifiers(in: invariant.expression).contains("Messages"))
        let result = try checkTLA(source: """
            ---- MODULE Fold ----
            CONSTANT Participants
            VARIABLES messages
            Messages == [kind : {"prepared"}, from : Participants]
                        \\cup [kind : {"commit", "abort"}]
            TypeOK == messages \\subseteq Messages
            Init == messages = {}
            Next == messages' = messages \\cup {[kind |-> "commit"]}
            Spec == Init /\\ [][Next]_messages
            ====
            """, config: """
            SPECIFICATION Spec
            CONSTANT Participants = {p1, p2}
            INVARIANT TypeOK
            """, maxStates: 100)
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func shadowingBinderIsNotFolded() throws {
        // The binder shadows the constant operator; folding the
        // identifier inside would change the meaning.
        let model = try prepared("""
            ---- MODULE Shadow ----
            VARIABLES x
            Limit == 3
            TypeOK == \\A Limit \\in {1, 2} : Limit < x + 2
            Init == x = 1
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT TypeOK
            """)
        let invariant = try #require(model.invariants.first)
        #expect(identifiers(in: invariant.expression).contains("Limit"))
    }

    @Test func impureAndFailingConstantsAreNotFolded() throws {
        // PrintT must not run at preparation time, and a failing
        // constant that is never used must not fail the check.
        let model = try prepared("""
            ---- MODULE Impure ----
            EXTENDS TLC
            VARIABLES x
            Noisy == PrintT("hi")
            Boom == 1 \\div 0
            TypeOK == x >= 0
            Init == x = 0
            Next == x' = x + 1
            Spec == Init /\\ [][Next]_x
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT TypeOK
            """)
        let noisy = try #require(
            model.allOperators.first { $0.name == "Noisy" })
        #expect(calls(in: noisy.expression).contains("PrintT"))
        let result = try checkTLA(source: """
            ---- MODULE Impure ----
            EXTENDS TLC
            VARIABLES x
            Noisy == PrintT("hi")
            Boom == 1 \\div 0
            TypeOK == x >= 0
            Init == x = 0
            Next == x' = x + 1
            Spec == Init /\\ [][Next]_x
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT TypeOK
            """, maxStates: 3)
        #expect(result.exploredStates == 3)
    }

    @Test func incomparableSetLiteralKeepsSourceOrderSearch() throws {
        // "a" \in {"a", 1} succeeds because TLC searches the
        // enumeration in source order; folding the set literal to
        // a canonical set value would compare against 1 first.
        let result = try checkTLA(source: """
            ---- MODULE Order ----
            VARIABLES x
            TypeOK == "a" \\in {"a", 1}
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT TypeOK
            """, maxStates: 10)
        #expect(result == .noViolationExhausted(exploredStates: 1))
    }

    @Test func smallScalarOperatorInlines() throws {
        let model = try prepared("""
            ---- MODULE Inline ----
            CONSTANT Count
            VARIABLES phase
            Right(seat) == (seat + 1) % Count
            TypeOK == \\A seat \\in 0..(Count - 1) :
                        phase[Right(seat)] = phase[seat]
            Init == phase = [seat \\in 0..(Count - 1) |-> 0]
            Next == phase' = phase
            Spec == Init /\\ [][Next]_phase
            ====
            """, config: """
            SPECIFICATION Spec
            CONSTANT Count = 3
            INVARIANT TypeOK
            """)
        let invariant = try #require(model.invariants.first)
        #expect(!calls(in: invariant.expression).contains("Right"))
        // The constant range folded too.
        #expect(!identifiers(in: invariant.expression).contains("Count"))
    }

    @Test func captureByBinderBlocksInlining() throws {
        // Inlining Pick(x) would capture the argument x by the
        // body's binder x.
        let model = try prepared("""
            ---- MODULE Capture ----
            VARIABLES x, y
            Pick(v) == CHOOSE x \\in {1, 2} : x > v
            TypeOK == y = Pick(x)
            Init == x = 0 /\\ y = 1
            Next == x' = x /\\ y' = y
            Spec == Init /\\ [][Next]_<<x, y>>
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT TypeOK
            """)
        let invariant = try #require(model.invariants.first)
        #expect(calls(in: invariant.expression).contains("Pick"))
    }

    @Test func shapeSensitiveSemanticsSurvivePreparation() throws {
        // Membership in a product expression rejects a record
        // probe; folding the product to a literal set would
        // quietly answer FALSE instead.
        let product = try checkTLA(source: """
            ---- MODULE Product ----
            VARIABLES x
            TypeOK == [a |-> 1] \\in {1} \\X {2}
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT TypeOK
            """, maxStates: 10)
        #expect(product.isCrash)
        // ToJsonArray rejects a record literal by shape.
        let json = try checkTLA(source: """
            ---- MODULE Json ----
            EXTENDS Json
            VARIABLES x
            TypeOK == ToJsonArray([a |-> 1]) = ""
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT TypeOK
            """, maxStates: 10)
        #expect(json.isCrash)
        // AssertError requires a literal string node; folding
        // Msg to its value would make it accept.
        let assertError = try checkTLA(source: """
            ---- MODULE Assert ----
            EXTENDS TLC
            VARIABLES x
            Msg == "The second argument of \\\\div is 0."
            TypeOK == ~AssertError(Msg, 1 \\div 0)
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT TypeOK
            """, maxStates: 10)
        #expect(assertError.isCrash)
    }

    @Test func fastHashAgreesWithEquality() {
        let values: [Value] = [
            .int(3), .int(-3), .bool(true), .string("thinking"),
            .modelValue("p1"),
            .dictionary([
                DictionaryEntry(key: .int(0), value: .string("a")),
                DictionaryEntry(key: .int(1), value: .string("b")),
            ]),
            .set([.modelValue("p1"), .modelValue("p2")]),
            .array([.int(1), .int(2)]),
            .optional(.int(1)), .optional(nil),
            .enumeration(typeName: "Account", caseName: "alice"),
        ]
        for value in values {
            #expect(fastValueHash(value) == fastValueHash(value))
        }
        // Distinct scalar values hash distinctly in practice.
        #expect(fastValueHash(.int(1)) != fastValueHash(.int(2)))
        #expect(fastValueHash(.string("a")) != fastValueHash(.string("b")))
        #expect(fastValueHash(.bool(true)) != fastValueHash(.bool(false)))
        #expect(
            fastStateHash([.int(1), .int(2)])
                != fastStateHash([.int(2), .int(1)]))
    }

    @Test func canonicalOrderUnchangedForScalarSets() {
        #expect(canonicalSetElements([.int(3), .int(-1), .int(3), .int(0)])
            == [.int(-1), .int(0), .int(3)])
        #expect(canonicalSetElements(
            [.string("b"), .string("a"), .string("b")])
            == [.string("a"), .string("b")])
        #expect(canonicalSetElements(
            [.modelValue("p2"), .modelValue("p10"), .modelValue("p1")])
            == [.modelValue("p1"), .modelValue("p10"), .modelValue("p2")])
        #expect(canonicalSetElements([.bool(true), .bool(false)])
            == [.bool(false), .bool(true)])
    }

    @Test func workersAgreeOnPreparedModel() throws {
        let source = """
            ---- MODULE Workers ----
            CONSTANT Count
            VARIABLES phase, owner
            Seats == 0..(Count - 1)
            Right(seat) == (seat + 1) % Count
            TypeOK == phase \\in [Seats -> {"thinking", "eating"}]
                      /\\ owner \\in [Seats -> Seats \\cup {Count}]
            Init == phase = [seat \\in Seats |-> "thinking"]
                    /\\ owner = [fork \\in Seats |-> Count]
            Eat(seat) == phase[seat] = "thinking"
                         /\\ owner[seat] = Count
                         /\\ owner[Right(seat)] = Count
                         /\\ phase' = [phase EXCEPT ![seat] = "eating"]
                         /\\ owner' = [owner EXCEPT ![seat] = seat,
                                                   ![Right(seat)] = seat]
            Next == \\E seat \\in Seats : Eat(seat)
            Spec == Init /\\ [][Next]_<<phase, owner>>
            NoShared == \\A seat \\in Seats :
                          phase[seat] = "eating" =>
                            owner[seat] = seat
                            /\\ owner[Right(seat)] = seat
            ====
            """
        let config = """
            SPECIFICATION Spec
            CONSTANT Count = 4
            INVARIANTS TypeOK NoShared
            CHECK_DEADLOCK FALSE
            """
        var serial = CheckOptions()
        serial.workers = 1
        var parallel = CheckOptions()
        parallel.workers = 2
        let serialResult = try checkTLA(
            source: source, config: config, maxStates: 100_000,
            options: serial)
        let parallelResult = try checkTLA(
            source: source, config: config, maxStates: 100_000,
            options: parallel)
        #expect(serialResult == parallelResult)
        #expect(serialResult.exploredStates > 1)
    }
}
