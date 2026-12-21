import Testing
@testable import TLASwift

/// Thirty-third slice: retain/release reduction. A gprofng
/// profile of philosophers after name interning still had
/// `swift_retain`/`swift_release` at roughly a third of CPU
/// (plus the `Value` witness copy/destroy routines): the
/// evaluator copied the environment and operator table per
/// operator call and binder scope — a copy retains every
/// entry's value, and the first write copy-on-writes the
/// backing store — and copied `AnalyzedOperator` out of the
/// table to test for presence. The evaluator now threads one
/// environment and operator table by `inout` (trail-based
/// scoping): parameters, binders, LET bindings, and operator
/// arguments bind in place and restore on scope exit,
/// including on a throw. Arguments still evaluate in the
/// caller's bindings, binder domains in the unbound
/// environment, and parallel workers each trail on their own
/// copies, so verdicts, state counts, and traces are
/// unchanged for any worker count. `borrowing` parameters on
/// the evaluator family and a presence check that does not
/// copy the operator out of the table remove the remaining
/// per-read copies.
struct Slice33Tests {
    private func runTLA(
        _ source: String, config: String, workers: Int = 1
    ) throws -> CheckResult {
        var options = CheckOptions()
        options.workers = workers
        return try checkTLA(
            source: source, config: config,
            maxStates: 100_000, options: options)
    }

    // MARK: Trail save/restore

    @Test func savedValuesRestoreBindings() {
        var environment = Environment(["x": .int(1), "y": .int(2)])
        let xID = NameInterner.id(for: "x")
        let zID = NameInterner.id(for: "z")
        let saved = environment.savedValues(forIDs: [xID, zID])
        environment.set(.int(10), forID: xID)
        environment.set(.int(30), forID: zID)
        #expect(environment["x"] == .int(10))
        #expect(environment["z"] == .int(30))
        environment.restore(saved)
        #expect(environment["x"] == .int(1))
        #expect(environment["y"] == .int(2))
        #expect(environment["z"] == nil)
    }

    @Test func operatorTableContainsDoesNotDisturbBindings() {
        let analyzedOperator = AnalyzedOperator(
            name: "Inc", kind: .helper, parameters: [],
            returnType: .int,
            expression: Expr(.literal(.int(1)), line: 1), line: 1)
        var operators = OperatorTable([analyzedOperator])
        #expect(operators.contains(name: "Inc"))
        #expect(!operators.contains(name: "Dec"))
        let saved = operators.savedOperators(
            forIDs: [analyzedOperator.nameID])
        operators[analyzedOperator.nameID] = nil
        #expect(!operators.contains(name: "Inc"))
        operators.restore(saved)
        #expect(operators.contains(name: "Inc"))
    }

    // MARK: Shadowing restores the outer binding

    @Test func operatorParameterShadowsAndRestores() throws {
        // Inc's parameter is named like the state variable:
        // the call binds it, and the invariant's later read of
        // x must see the state value again, not the argument.
        let source = """
            ---- MODULE Trail ----
            EXTENDS Integers
            VARIABLE x
            Init == x = 1
            Inc(x) == x + 1
            Next == x' = Inc(x) /\\ x < 3
            Inv == x >= 1 /\\ Inc(10) = 11 /\\ x <= 3
            Spec == Init /\\ [][Next]_x
            ====
            """
        let config = """
            SPECIFICATION Spec
            INVARIANT Inv
            """
        let serial = try runTLA(source, config: config)
        let parallel = try runTLA(source, config: config, workers: 2)
        #expect(serial == parallel)
        guard case .noViolationExhausted(exploredStates: let explored) = serial else {
            Issue.record("expected no violation, got \\(serial)")
            return
        }
        #expect(explored == 3)
    }

    @Test func binderShadowsAndRestores() throws {
        // The quantifier binder shadows x; the conjunction
        // after it reads the state x.
        let source = """
            ---- MODULE TrailBinder ----
            EXTENDS Integers
            VARIABLE x
            Init == x = 2
            Next == x' = x + 1 /\\ x < 4
            Inv == (\\A x \\in {1, 2, 3} : x >= 1) /\\ x >= 2 /\\ x <= 4
            Spec == Init /\\ [][Next]_x
            ====
            """
        let config = """
            SPECIFICATION Spec
            INVARIANT Inv
            """
        let result = try runTLA(source, config: config)
        guard case .noViolationExhausted(exploredStates: let explored) = result else {
            Issue.record("expected no violation, got \\(result)")
            return
        }
        #expect(explored == 3)
    }

    @Test func nestedCallsWithSameParameterName() throws {
        // Inner and outer calls bind the same parameter name;
        // the outer binding must survive the inner call.
        let source = """
            ---- MODULE TrailNested ----
            EXTENDS Integers
            VARIABLE x
            Init == x = 0
            Double(n) == n + n
            Quad(n) == Double(n) + Double(n + 1) - 2
            Next == x' = Quad(x) /\\ x < 2
            Inv == Quad(3) = 12 /\\ x <= 4
            Spec == Init /\\ [][Next]_x
            ====
            """
        let config = """
            SPECIFICATION Spec
            INVARIANT Inv
            """
        let result = try runTLA(source, config: config)
        guard case .noViolationExhausted = result else {
            Issue.record("expected no violation, got \\(result)")
            return
        }
    }

    @Test func letBindingShadowsOperatorAndRestores() throws {
        let source = """
            ---- MODULE TrailLet ----
            EXTENDS Integers
            VARIABLE x
            Init == x = 1
            F(v) == v + 100
            Next == x' = x + 1 /\\ x < 3
            Inv == (LET F(v) == v + 1 IN F(x) = x + 1) /\\ F(x) = x + 100
            Spec == Init /\\ [][Next]_x
            ====
            """
        let config = """
            SPECIFICATION Spec
            INVARIANT Inv
            """
        let result = try runTLA(source, config: config)
        guard case .noViolationExhausted(exploredStates: let explored) = result else {
            Issue.record("expected no violation, got \\(result)")
            return
        }
        #expect(explored == 3)
    }

    @Test func operatorArgumentApplicationRestores() throws {
        // SelectSeq binds its predicate's parameter per
        // element; a state variable of the same name must
        // read its state value afterwards.
        let source = """
            ---- MODULE TrailSelect ----
            EXTENDS Integers, Sequences
            VARIABLE e
            Init == e = 7
            Next == e' = e
            Inv == SelectSeq(<<1, 2, 3>>, LAMBDA e : e > 1) = <<2, 3>>
                /\\ e = 7
            Spec == Init /\\ [][Next]_e
            ====
            """
        let config = """
            SPECIFICATION Spec
            INVARIANT Inv
            """
        let result = try runTLA(source, config: config)
        guard case .noViolationExhausted(exploredStates: let explored) = result else {
            Issue.record("expected no violation, got \\(result)")
            return
        }
        #expect(explored == 1)
    }

    @Test func throwInsideOperatorRestoresBindings() throws {
        // A trap inside an operator body must not leave its
        // parameter bound in the caller's environment.
        let parameter = AnalyzedParameter(
            label: nil, name: "x", type: .int, line: 1)
        let boom = AnalyzedOperator(
            name: "Boom", kind: .helper, parameters: [parameter],
            returnType: .int,
            expression: Expr(
                .binary(
                    .divide, Expr(.identifier("x"), line: 1),
                    Expr(.literal(.int(0)), line: 1)),
                line: 1),
            line: 1)
        var environment = Environment(["x": .int(5)])
        var operators = OperatorTable([boom])
        let call = Expr(
            .functionCall(
                name: "Boom",
                arguments: [
                    CallArgument(
                        label: nil,
                        value: Expr(.literal(.int(9)), line: 1))
                ]),
            line: 1)
        #expect(throws: TLAError.self) {
            try evaluate(
                call, environment: &environment,
                operators: &operators)
        }
        #expect(environment["x"] == .int(5))
    }
}
