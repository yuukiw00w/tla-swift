import Foundation
import Testing
@testable import TLASwift

/// Slice 136: remaining timeout performance. The four
/// remaining Examples timeouts re-evaluate the same
/// state-dependent operators within one state
/// (GameOfLife's `score(p)` twice per cell,
/// SlidingPuzzles' `move`/`update` through the solver's
/// domain and leaf reads), recompute LET cache
/// eligibility on every LET evaluation, and rebuild the
/// solver's definition expansions (target rewriting,
/// argument substitution, LET folding) at every
/// successor. Parameterised pure operators now memoise
/// by argument values plus the environment values of
/// every free name their body transitively reads, and
/// the expansion/eligibility walks cache by expression
/// identity. These tests pin the soundness edges: a
/// changed state variable, a binder shadowing a read
/// name, and impure or primed bodies must never be
/// served from the cache.
struct Slice136Tests {
    @Test func stateDependentOperatorTracksState() throws {
        // F(n) reads x: memoising by n alone would serve
        // F(1) = 1 in every state and break the invariant
        // once x moves.
        let result = try checkTLA(source: """
            ---- MODULE StateMemo ----
            EXTENDS Naturals
            VARIABLES x
            F(n) == x + n
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            Inv == F(1) = x + 1 /\\ F(1) + F(1) = 2 * x + 2
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 3),
            "gave \(result)")
    }

    @Test func binderShadowingReadNameIsKeyed() throws {
        // H(n) reads x; under a binder named x the read
        // is the binder's value, outside it the state's.
        // Both readings occur in every state, so a cache
        // that ignored the environment would conflate
        // them.
        let result = try checkTLA(source: """
            ---- MODULE BinderMemo ----
            EXTENDS Naturals
            VARIABLES x
            H(n) == x + n
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            Inv == H(1) = x + 1
                   /\\ (\\E x \\in {10} : H(1) = 11)
                   /\\ H(1) = x + 1
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 3),
            "gave \(result)")
    }

    @Test func repeatedScoreShapeStaysCorrect() throws {
        // The GameOfLife shape in miniature: a recursive
        // operator parameter, a function-constructor
        // definition reading the state, and the same
        // call twice per cell.
        let result = try checkTLA(source: """
            ---- MODULE ScoreShape ----
            EXTENDS Naturals
            VARIABLES grid
            RECURSIVE Sum(_, _)
            Sum(f, S) == IF S = {} THEN 0
                         ELSE LET x == CHOOSE x \\in S : TRUE
                              IN f[x] + Sum(f, S \\ {x})
            sc[p \\in {1, 2}] == IF grid[p] THEN 1 ELSE 0
            score(p) == Sum(sc, {1, 2}) + p
            Init == grid = [p \\in {1, 2} |-> p = 1]
            Next == grid' = [p \\in {1, 2} |->
                        score(p) + score(p) > 2]
            Spec == Init /\\ [][Next]_grid
            Inv == grid \\in [{1, 2} -> BOOLEAN]
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 2),
            "gave \(result)")
    }

    private func plan(
        _ body: Expr, parameters: [String] = ["n"],
        operators: OperatorTable = OperatorTable([])
    ) -> [(id: Int, box: ObjectIdentifier?)]? {
        let box = OperatorBox(AnalyzedOperator(
            name: "F", kind: .helper,
            parameters: parameters.map {
                AnalyzedParameter(
                    label: nil, name: $0, type: .int, line: 1)
            },
            returnType: .int, expression: body, line: 1))
        return stateMemoPlan(box, operators: operators)
    }

    private func ident(_ name: String) -> Expr {
        Expr(.identifier(name), line: 1)
    }

    private func call(_ name: String, _ argument: Expr) -> Expr {
        Expr(
            .functionCall(
                name: name,
                arguments: [
                    CallArgument(label: nil, value: argument)
                ]),
            line: 1)
    }

    @Test func impureBodyHasNoStateMemoPlan() {
        // PrintT must run per call.
        #expect(plan(call("PrintT", ident("n"))) == nil)
        #expect(plan(call("RandomElement", ident("n"))) == nil)
        #expect(plan(ident("Trace")) == nil)
    }

    @Test func primedBodyHasNoStateMemoPlan() {
        let primed = Expr(
            .binary(
                .equal, Expr(.prime(ident("x")), line: 1),
                ident("n")),
            line: 1)
        #expect(plan(primed) == nil)
    }

    @Test func stateReadingBodyHasPlanKeyedByFreeNames() {
        // x + n: n is the parameter (keyed by argument),
        // x is the free read the plan must key on.
        let body = Expr(
            .binary(.add, ident("x"), ident("n")), line: 1)
        let entries = plan(body)
        #expect(entries?.map(\.id) == [NameInterner.id(for: "x")])
    }

    @Test func solverExpansionWithLetAndParameters() throws {
        // The YoYo shape in miniature: parameterised
        // action definitions with LET bindings, solved
        // at every state; cached expansions must not
        // leak one state's bindings into another.
        let result = try checkTLA(source: """
            ---- MODULE ExpandShape ----
            EXTENDS Naturals
            VARIABLES x, y
            Down(n) == LET m == x + n
                       IN x' = m /\\ y' = y
            Up(n) == LET m == y + n
                     IN y' = m /\\ x' = x
            Init == x = 0 /\\ y = 0
            Next == \\E n \\in {1} : Down(n) \\/ Up(n)
            Spec == Init /\\ [][Next]_<<x, y>>
            Constraint == x <= 2 /\\ y <= 2
            Inv == x <= 3 /\\ y <= 3
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT Inv
            CONSTRAINT Constraint
            """)
        #expect(
            result == .noViolationExhausted(exploredStates: 9),
            "gave \(result)")
    }
}
