import Foundation
import Testing
@testable import TLASwift

/// Slice 132: remaining timeout performance. Profiling
/// the four remaining Examples timeouts (gprofng,
/// bounded runs) showed retain/release throughout:
/// GameOfLife's TypeOK membership scanning its domain
/// per entry through copying comparisons, SlidingPuzzles'
/// CHOOSE building intern-aware sort keys for sets of
/// tuples, YoYoAllGraphs' substitution and name sets,
/// and MCCRDT's EXCEPT / function-constructor /
/// environment binding traffic. These tests pin the
/// semantics the faster paths preserve.
struct Slice132Tests {
    @Test func environmentInstallRestoresDuplicatesAndUnbound() {
        // Installing captured-then-parameter bindings in
        // one pass: the later binding wins, and restore
        // puts back exactly what was there before,
        // including an unbound name.
        var environment = Environment()
        let first = NameInterner.id(for: "slice132first")
        let second = NameInterner.id(for: "slice132second")
        environment.set(.int(1), forID: first)
        let installed = environment.install([
            (id: first, value: .int(2)),
            (id: second, value: .int(3)),
            (id: first, value: .int(4)),
        ])
        #expect(environment.value(forID: first) == .int(4))
        #expect(environment.value(forID: second) == .int(3))
        environment.restoreInstalled(installed)
        #expect(environment.value(forID: first) == .int(1))
        #expect(environment.value(forID: second) == nil)
    }

    @Test func environmentBindingTokenRebindsAndRestores() {
        // A binder loop rebinds through one token; the
        // previous binding (or absence) returns on
        // restore, and other entries are untouched.
        var environment = Environment()
        let bound = NameInterner.id(for: "slice132bound")
        let other = NameInterner.id(for: "slice132other")
        environment.set(.string("keep"), forID: other)
        let token = environment.binding(forID: bound)
        for value in 0..<4 {
            environment.set(.int(value), for: token)
            #expect(
                environment.value(forID: bound) == .int(value))
        }
        environment.restore(token)
        #expect(environment.value(forID: bound) == nil)
        #expect(
            environment.value(forID: other) == .string("keep"))

        environment.set(.int(9), forID: bound)
        let shadow = environment.binding(forID: bound)
        environment.set(.int(10), for: shadow)
        environment.restore(shadow)
        #expect(environment.value(forID: bound) == .int(9))
    }

    @Test func letBindingCarriesInternedIDs() {
        let binding = TLALetBinding(
            name: "slice132let", parameters: ["a", "b"],
            value: Expr(.identifier("a"), line: 1))
        #expect(
            binding.nameID
                == NameInterner.id(for: "slice132let"))
        #expect(
            binding.parameterIDs == [
                NameInterner.id(for: "a"),
                NameInterner.id(for: "b"),
            ])
    }

    @Test func capturedOperatorReusesItsBox() throws {
        // Capturing an operator keeps the very box in
        // scope, so installing it per call neither
        // allocates a fresh box nor drops its memoised
        // value.
        let analyzed = AnalyzedOperator(
            name: "Slice132Op", kind: .helper, parameters: [],
            returnType: .int,
            expression: Expr(.literal(.int(7)), line: 1),
            line: 1)
        let operators = OperatorTable([analyzed])
        let body = Expr(
            .identifier("Slice132Op"), line: 1)
        let captured = capturedBindings(
            forBody: body, excludingIDs: [],
            environment: Environment(), operators: operators)
        #expect(captured.operators.count == 1)
        #expect(
            captured.operators[0].box
                === operators.box(
                    id: NameInterner.id(for: "Slice132Op")))
        #expect(captured.operators[0].binding.name == "Slice132Op")
    }

    @Test func chooseOrderedSetOfTuplesIsCanonical() {
        // SlidingPuzzles' pieces: sets of scalar tuples
        // order canonically, duplicates aside, exactly
        // as the intern-aware key order did.
        func piece(_ points: [(Int, Int)]) -> Value {
            .set(points.map {
                .array([.int($0.0), .int($0.1)])
            })
        }
        let small = piece([(0, 0)])
        let wide = piece([(0, 0), (1, 0)])
        let tall = piece([(0, 0), (0, 1)])
        #expect(
            chooseOrdered([wide, small, tall])
                == [small, tall, wide])
        #expect(
            chooseOrdered([small, tall, wide])
                == [small, tall, wide])
    }

    @Test func functionSetMembershipExactDomain() throws {
        // GameOfLife's TypeOK shape: entries already in
        // domain order are members; a key outside the
        // domain is not, and a value incomparable with
        // the codomain fails as TLC's search does.
        let domain = Expr(
            .setLiteral([
                Expr(
                    .literal(.array([.int(1), .int(1)])),
                    line: 1),
                Expr(
                    .literal(.array([.int(1), .int(2)])),
                    line: 1),
            ]),
            line: 1)
        let codomain = Expr(
            .setLiteral([
                Expr(.literal(.bool(false)), line: 1),
                Expr(.literal(.bool(true)), line: 1),
            ]),
            line: 1)
        let setExpression = Expr(
            .functionSet(domain: domain, codomain: codomain),
            line: 1)
        var environment = Environment()
        var operators = OperatorTable()
        func member(_ element: Value) throws(TLAError) -> Bool? {
            try structuredSetMembership(
                element: element, setExpression: setExpression,
                environment: &environment,
                operators: &operators, depth: 0)
        }
        let grid: Value = .dictionary([
            DictionaryEntry(
                key: .array([.int(1), .int(1)]),
                value: .bool(true)),
            DictionaryEntry(
                key: .array([.int(1), .int(2)]),
                value: .bool(false)),
        ])
        #expect(try member(grid) == true)
        let wrongValue: Value = .dictionary([
            DictionaryEntry(
                key: .array([.int(1), .int(1)]),
                value: .int(3)),
            DictionaryEntry(
                key: .array([.int(1), .int(2)]),
                value: .bool(false)),
        ])
        #expect(throws: TLAError.self) {
            try member(wrongValue)
        }
        let wrongKey: Value = .dictionary([
            DictionaryEntry(
                key: .array([.int(1), .int(1)]),
                value: .bool(true)),
            DictionaryEntry(
                key: .array([.int(2), .int(2)]),
                value: .bool(false)),
        ])
        #expect(try member(wrongKey) == false)
    }

    @Test func functionSetMembershipIncomparableDomainStillFails()
        throws
    {
        // A domain whose elements do not compare: the
        // linear search reaches the incomparable element
        // before the match and fails, as TLC does. An
        // exact-order shortcut must not skip that.
        let setExpression = Expr(
            .functionSet(
                domain: Expr(
                    .setLiteral([
                        Expr(.literal(.int(1)), line: 1),
                        Expr(.literal(.string("a")), line: 1),
                    ]),
                    line: 1),
                codomain: Expr(
                    .setLiteral([
                        Expr(.literal(.bool(true)), line: 1)
                    ]),
                    line: 1)),
            line: 1)
        var environment = Environment()
        var operators = OperatorTable()
        let element: Value = .dictionary([
            DictionaryEntry(key: .int(1), value: .bool(true)),
            DictionaryEntry(
                key: .string("a"), value: .bool(true)),
        ])
        #expect(throws: TLAError.self) {
            try structuredSetMembership(
                element: element, setExpression: setExpression,
                environment: &environment,
                operators: &operators, depth: 0)
        }
    }

    @Test func functionSetEnumerationIsCanonical() throws {
        // [Pos -> BOOLEAN] enumerates in canonical
        // order: the same set value canonicalisation
        // would produce, first spelling kept.
        let source = """
            ---- MODULE Slice132FunctionSet ----
            VARIABLE grid
            Pos == {<<1, 2>>, <<1, 1>>}
            Init == grid \\in [Pos -> BOOLEAN]
            Next == UNCHANGED grid
            Spec == Init /\\ [][Next]_grid
            Inv == grid \\in [Pos -> BOOLEAN]
            ====
            """
        let result = try checkTLA(
            source: source,
            config: """
                SPECIFICATION Spec
                INVARIANT Inv
                CHECK_DEADLOCK FALSE
                """)
        #expect(
            result == .noViolationExhausted(exploredStates: 4))
    }

    @Test func structuredComparisonsKeepTheirAnswers() {
        // The copying comparisons' answers, pinned:
        // tuple/set/dictionary equality, optional
        // promotion, and trivial comparability.
        let tuple: Value = .array([.int(1), .bool(true)])
        #expect(valuesEqual(tuple, tuple))
        #expect(
            !valuesEqual(
                tuple, .array([.int(1), .bool(false)])))
        #expect(
            valuesEqual(
                .set([.int(1), .int(2)]),
                .set([.int(2), .int(1)])))
        #expect(valuesEqual(.optional(.int(3)), .int(3)))
        #expect(!valuesEqual(.optional(nil), .int(3)))
        #expect(valuesEqual(.optional(nil), .optional(nil)))
        let record: Value = .dictionary([
            DictionaryEntry(key: .string("a"), value: .int(1)),
            DictionaryEntry(key: .string("b"), value: .int(2)),
        ])
        let reordered: Value = .dictionary([
            DictionaryEntry(key: .string("b"), value: .int(2)),
            DictionaryEntry(key: .string("a"), value: .int(1)),
        ])
        #expect(valuesEqual(record, reordered))
        #expect(areTriviallyComparable(tuple, tuple))
        #expect(
            areTriviallyComparable(
                .set([tuple]), .set([tuple])))
        #expect(!areTriviallyComparable(.int(1), .string("a")))
        #expect(
            !areTriviallyComparable(
                .array([.int(1)]), .array([.string("a")])))
    }

    @Test func letExceptAndConstructorSemantics() throws {
        // MCCRDT's shape in miniature: a LET operator,
        // a nested EXCEPT, and a function constructor
        // over a model-value domain.
        let source = """
            ---- MODULE Slice132Except ----
            CONSTANT Node
            VARIABLE counter
            Init == counter = [n \\in Node |-> [o \\in Node |-> 0]]
            Inc(n) == counter' = [counter EXCEPT ![n][n] = @ + 1]
            Next == \\E n \\in Node :
                /\\ counter[n][n] < 1
                /\\ LET Max(a, b) == IF a > b THEN a ELSE b
                   IN Inc(n) /\\ Max(counter[n][n], 0) = counter[n][n]
            Spec == Init /\\ [][Next]_counter
            Inv == counter \\in [Node -> [Node -> Nat]]
            ====
            """
        let result = try checkTLA(
            source: source,
            config: """
                SPECIFICATION Spec
                CONSTANT Node = {n1, n2}
                INVARIANT Inv
                CHECK_DEADLOCK FALSE
                """)
        #expect(
            result == .noViolationExhausted(exploredStates: 4))
    }
}
