import Testing
@testable import TLASwift

/// Slice 143: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng):
/// MCCRDT 3,000 states -- EXCEPT evaluation 63%
/// inclusive, retain/release about 14% combined;
/// GameOfLife full run -- function application
/// 89% inclusive, retain/release about 14%
/// combined. Two memoisation paths cost more
/// than they save on these models: GameOfLife's
/// `score(p)` is called once per cell per state
/// (the boolean chain short-circuits), so its
/// state memo fingerprints the whole grid per
/// call and never hits; MCCRDT's LET `Max(a, b)`
/// is a single IF, cheaper than the call memo's
/// locks and argument hashing. Memoisation is
/// now adaptive (a box whose cache only misses
/// stops paying for it) and a straight-line
/// cheap body never call-memoises. The call
/// path also installs parameters directly when
/// nothing is captured, boolean chains evaluate
/// without an operand array, and single-binder
/// set builders / function constructors /
/// quantifiers iterate their domain directly.
/// These tests pin the semantics: values stay
/// exact whether a cache is live, disabled, or
/// never engaged, deferred and lazy arguments
/// keep their meaning, and chain order and
/// short-circuiting are unchanged.
struct Slice143Tests {
    private func ident(_ name: String) -> Expr {
        Expr(.identifier(name), line: 1)
    }

    private func call(
        _ name: String, _ arguments: [Expr]
    ) -> Expr {
        Expr(
            .functionCall(
                name: name,
                arguments: arguments.map {
                    CallArgument(label: nil, value: $0)
                }),
            line: 1)
    }

    private func intLiteral(_ value: Int) -> Expr {
        Expr(.literal(.int(value)), line: 1)
    }

    private func helper(
        _ name: String, parameters: [String], body: Expr
    ) -> AnalyzedOperator {
        AnalyzedOperator(
            name: name, kind: .helper,
            parameters: parameters.map {
                AnalyzedParameter(
                    label: nil, name: $0, type: .int, line: 1)
            },
            returnType: .int, expression: body, line: 1)
    }

    @Test func stateMemoDisablesAfterOnlyMisses() throws {
        // F(n) == x + n with x different at every
        // call: the state memo can never hit, so
        // after a run of misses the box must stop
        // fingerprinting (plan stored ineligible),
        // while every value stays exact.
        let body = Expr(
            .binary(.add, ident("x"), ident("n")), line: 1)
        var operators = OperatorTable([
            helper("Slice143F", parameters: ["n"], body: body)
        ])
        operators.constantNames = []
        operators.constantValues = [:]
        let box = operators.box(
            id: NameInterner.id(for: "Slice143F"))!
        for state in 0..<600 {
            var environment = Environment()
            environment.set(
                .int(state), forID: NameInterner.id(for: "x"))
            let value = try evaluate(
                call("Slice143F", [intLiteral(1)]),
                environment: &environment,
                operators: &operators)
            #expect(value == .int(state + 1))
        }
        if case .some(.none) = box.storedStateMemoPlan() {
        } else {
            Issue.record("state memo plan was not disabled")
        }
    }

    @Test func stateMemoSurvivesTemporalHits() throws {
        // The same call repeated in one state hits
        // after the first miss; hits reset the miss
        // run, so the plan stays live however often
        // the pattern repeats.
        let body = Expr(
            .binary(.add, ident("x"), ident("n")), line: 1)
        var operators = OperatorTable([
            helper("Slice143G", parameters: ["n"], body: body)
        ])
        operators.constantNames = []
        operators.constantValues = [:]
        let box = operators.box(
            id: NameInterner.id(for: "Slice143G"))!
        for _ in 0..<600 {
            var environment = Environment()
            environment.set(
                .int(7), forID: NameInterner.id(for: "x"))
            let value = try evaluate(
                call("Slice143G", [intLiteral(1)]),
                environment: &environment,
                operators: &operators)
            #expect(value == .int(8))
        }
        if case .some(.some) = box.storedStateMemoPlan() {
        } else {
            Issue.record("state memo plan did not stay live")
        }
    }

    @Test func cheapStraightLineBodySkipsCallMemo() throws {
        // Max(a, b) == IF a > b THEN a ELSE b: one
        // comparison is cheaper than the call
        // memo's locks and argument hashing, so
        // the box must decide ineligible, with the
        // values unchanged.
        let body = Expr(
            .conditional(
                condition: Expr(
                    .binary(
                        .greater, ident("a"), ident("b")),
                    line: 1),
                then: ident("a"), else: ident("b")),
            line: 1)
        var operators = OperatorTable([
            helper(
                "Slice143Max", parameters: ["a", "b"],
                body: body)
        ])
        operators.constantNames = []
        operators.constantValues = [:]
        let box = operators.box(
            id: NameInterner.id(for: "Slice143Max"))!
        var environment = Environment()
        #expect(
            try evaluate(
                call(
                    "Slice143Max",
                    [intLiteral(3), intLiteral(9)]),
                environment: &environment,
                operators: &operators) == .int(9))
        #expect(
            try evaluate(
                call(
                    "Slice143Max",
                    [intLiteral(9), intLiteral(3)]),
                environment: &environment,
                operators: &operators) == .int(9))
        #expect(box.callEligibilityValue() == false)
    }

    @Test func callMemoDisablesAfterOnlyMisses() throws {
        // A body worth memoising (CHOOSE over the
        // argument set) whose arguments never
        // repeat: after a run of misses the call
        // memo disables itself, values exact.
        // MinOf(S) == CHOOSE x \in S : \A y \in S : x =< y
        let chooseBody = Expr(
            .quantified(
                isUniversal: true,
                binders: [TLABinder(name: "y", domain: ident("S"))],
                body: Expr(
                    .binary(
                        .lessOrEqual, ident("x"), ident("y")),
                    line: 1)),
            line: 1)
        let body = Expr(
            .choose(
                binder: TLABinder(name: "x", domain: ident("S")),
                body: chooseBody),
            line: 1)
        var operators = OperatorTable([
            AnalyzedOperator(
                name: "Slice143Min", kind: .helper,
                parameters: [
                    AnalyzedParameter(
                        label: nil, name: "S", type: .int,
                        line: 1)
                ],
                returnType: .int, expression: body, line: 1)
        ])
        operators.constantNames = []
        operators.constantValues = [:]
        let box = operators.box(
            id: NameInterner.id(for: "Slice143Min"))!
        for state in 0..<600 {
            var environment = Environment()
            let argument = Expr(
                .setLiteral([
                    intLiteral(state), intLiteral(state + 1),
                ]),
                line: 1)
            let value = try evaluate(
                call("Slice143Min", [argument]),
                environment: &environment,
                operators: &operators)
            #expect(value == .int(state))
        }
        #expect(box.callEligibilityValue() == false)
    }

    @Test func deferredAndLazyArgumentsKeepMeaning() throws {
        // A failing argument the body never reads
        // stays deferred, and a function-constructor
        // definition passed to a plain parameter
        // stays lazy (applies at a point).
        let result = try checkTLA(source: """
            ---- MODULE Slice143Args ----
            EXTENDS Naturals
            VARIABLE x
            F(a, b) == a
            G(f) == f[2]
            sc[p \\in {1, 2}] == p * 10
            TypeOK == x = 21
            Init == x = F(1, 1 \\div 0) + G(sc)
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 1),
            "gave \(result)")
    }

    @Test func lazyConstructorReadsCurrentState() throws {
        // sc[p] reads the current x through its
        // captures at every application, including
        // outside the constructor's domain failing
        // as before.
        let result = try checkTLA(source: """
            ---- MODULE Slice143Lazy ----
            EXTENDS Naturals
            VARIABLE x
            sc[p \\in {1, 2}] == x + p
            G(f) == f[1] + f[2]
            TypeOK == G(sc) = 2 * x + 3
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 3),
            "gave \(result)")
        let outside = try? checkTLA(source: """
            ---- MODULE Slice143LazyOutside ----
            EXTENDS Naturals
            VARIABLE x
            sc[p \\in {1, 2}] == x + p
            G(f) == f[3]
            TypeOK == TRUE
            Init == x = G(sc)
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            outside?.isCrash ?? true,
            "gave \(String(describing: outside))")
    }

    @Test func booleanChainOrderAndShortCircuit() throws {
        // Left-to-right short-circuiting: the
        // failing operand is never reached once
        // the chain is decided, a non-Bool operand
        // still fails, and a long chain evaluates
        // in order.
        let result = try checkTLA(source: """
            ---- MODULE Slice143Chain ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == x = 1
            Init == x = IF (FALSE /\\ (1 \\div 0 = 0))
                           \\/ (TRUE \\/ (1 \\div 0 = 0))
                        THEN 1 ELSE 0
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 1),
            "gave \(result)")
        let long = (0..<100).map { _ in "TRUE" }
            .joined(separator: " /\\ ")
        let longResult = try checkTLA(source: """
            ---- MODULE Slice143LongChain ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == x = 1
            Init == x = IF \(long) THEN 1 ELSE 0
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            longResult
                == .noViolationExhausted(exploredStates: 1),
            "gave \(longResult)")
        let nonBool = try? checkTLA(source: """
            ---- MODULE Slice143ChainType ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == TRUE
            Init == x = IF TRUE /\\ 1 THEN 1 ELSE 0
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            nonBool?.isCrash ?? true,
            "gave \(String(describing: nonBool))")
    }

    @Test func singleBinderShapesKeepMeaning() throws {
        // Single-binder set builder (tuple binder),
        // function constructor (tuple binder), and
        // quantifier, including an empty domain.
        let result = try checkTLA(source: """
            ---- MODULE Slice143Binders ----
            EXTENDS Naturals, FiniteSets
            VARIABLE x
            TypeOK == x = 12
            Init == x =
                Cardinality(
                    {<<a, b>> : <<a, b>> \\in
                        {<<1, 2>>, <<3, 4>>}})
                + [<<a, b>> \\in {<<1, 2>>} |-> a + b]
                    [<<1, 2>>]
                + (IF \\A n \\in {1, 2, 3} : n > 0
                   THEN 7 ELSE 0)
                + Cardinality({n : n \\in {}})
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 1),
            "gave \(result)")
    }
}
