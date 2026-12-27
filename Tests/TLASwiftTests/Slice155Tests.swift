import Testing
@testable import TLASwift

/// Slice 155: Mac verification of slices
/// 92-154 and upstream follow-up. tla-ts
/// commit 5f61a42ed (#2627, 2026-12-22)
/// changed its TLC corpus to record SANY's
/// actual behaviour for a RECURSIVE operator
/// whose definition takes an operator
/// parameter: SANY's Generator overwrites its
/// paramsMatch flag per parameter, so only
/// the last parameter is checked against the
/// declaration's plain slots. An operator
/// parameter before a plain last one is
/// accepted and works in TLC; one in last
/// position is still rejected. Matching the
/// tools (and the updated corpus) instead of
/// the earlier correct:-rejection reading.
struct Slice155Tests {
    private func expectExhausted(
        _ module: String, states: Int
    ) throws {
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(
                exploredStates: states),
            "gave \(result)")
    }

    @Test func recursiveOperatorParameterBeforeLast()
        throws
    {
        // The updated corpus module
        // definition_operator_param_last_only:
        // F(G(_), y) under RECURSIVE F(_, _).
        try expectExhausted(
            """
            ---- MODULE RecursiveOpParam ----
            RECURSIVE F(_, _)
            F(G(_), y) == y
            VARIABLES x
            Init == x = F(LAMBDA a : a, 1)
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            TypeOK == x = 1
            ====
            """, states: 1)
    }

    @Test func recursiveMapWithOperatorParameter()
        throws
    {
        // The updated corpus expression
        // operator_parameter_last_param_plain:
        // a recursive Map over a sequence.
        try expectExhausted(
            """
            ---- MODULE RecursiveMap ----
            EXTENDS Integers, Sequences
            RECURSIVE Map(_, _)
            Map(f(_), s) ==
                IF s = <<>> THEN <<>>
                ELSE <<f(Head(s))>> \\o Map(f, Tail(s))
            VARIABLES x
            Init == x = Map(LAMBDA n : n + 1, <<1, 2>>)
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            TypeOK == x = <<2, 3>>
            ====
            """, states: 1)
    }

    @Test func recursiveOperatorParameterLastRejected()
    {
        // The last parameter is the one SANY
        // checks, so an operator parameter there
        // is still an arity mismatch.
        #expect(throws: TLAError.self) {
            _ = try checkTLA(
                source: """
                    ---- MODULE RecursiveOpParamLast ----
                    RECURSIVE F(_, _)
                    F(y, G(_)) == y
                    VARIABLES x
                    Init == x = F(1, LAMBDA a : a)
                    Next == x' = x
                    Spec == Init /\\ [][Next]_x
                    TypeOK == x = 1
                    ====
                    """,
                config:
                    "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        }
    }

    @Test func recursiveArityMismatchStillRejected() {
        #expect(throws: TLAError.self) {
            _ = try checkTLA(
                source: """
                    ---- MODULE RecursiveArity ----
                    RECURSIVE F(_, _)
                    F(G(_)) == G(1)
                    VARIABLES x
                    Init == x = F(LAMBDA a : a)
                    Next == x' = x
                    Spec == Init /\\ [][Next]_x
                    TypeOK == x = 1
                    ====
                    """,
                config:
                    "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        }
    }

    // tla2tools a121004b (2026-12-24) fixed
    // Bags!BagIn to follow its definition,
    // e \in DOMAIN B: a zero or negative count
    // still counts as in the bag. The old Java
    // override required count > 0.
    @Test func bagInFollowsDomainDefinition() throws {
        try expectExhausted(
            """
            ---- MODULE BagInDomain ----
            EXTENDS Bags, Integers
            VARIABLES x
            Init == x = BagIn(2, [n \\in {2} |-> -1])
                /\\ BagIn(1, 1 :> 0)
                /\\ ~BagIn(3, 1 :> 0)
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            TypeOK == x = TRUE
            ====
            """, states: 1)
    }

    // tla2tools fb60cad5 / 52a6ba2d
    // (2026-12-27) reject a negative divisor
    // for \div, as % already was. A negative
    // dividend still floors: (0-1) \div 2 = -1.
    @Test func tlaDivideNegativeDivisorCrashes() throws {
        let result = try checkTLA(
            source: """
                ---- MODULE DivNegativeDivisor ----
                EXTENDS Integers
                VARIABLES x
                Init == x = 0
                Next == x' = 1 \\div (0 - 2)
                Spec == Init /\\ [][Next]_x
                TypeOK == x = 0
                ====
                """,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        guard case .crashed(let crash) = result else {
            Issue.record("expected a crash, gave \(result)")
            return
        }
        #expect(
            crash.message.contains(
                "second argument of \\div should be "
                    + "a positive number"),
            "message was \(crash.message)")
    }

    @Test func tlaDivideNegativeDividendFloors() throws {
        try expectExhausted(
            """
            ---- MODULE DivNegativeDividend ----
            EXTENDS Naturals
            VARIABLES x
            Init == x = (0 - 1) \\div 2
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            TypeOK == x + 1 = 0
            ====
            """, states: 1)
    }

    // Swift / and % keep truncating semantics
    // for a negative divisor; the generated
    // TLA+ must not hand TLC a negative
    // divisor now that it rejects one.
    @Test func swiftDivideNegativeDivisor() throws {
        let source = """
            var result = 0
            func set(to value: Int) {
                result = value / (0 - 2)
            }
            func bounded() -> Bool {
                result >= -1 && result <= 1
            }
            """
        let result = try check(
            source: source, moduleName: "DivNeg",
            maxStates: 100)
        #expect(
            result == .noViolationExhausted(
                exploredStates: 3),
            "gave \(result)")
        let tla = try compile(
            source: source, moduleName: "DivNeg")
        #expect(
            !tla.contains("\\div (0 - 2)")
                && !tla.contains("% (0 - 2)"),
            "generated TLA+ hands TLC a negative divisor")
    }
}
