import Foundation
import Testing
@testable import TLASwift

/// Slice 120: remaining timeout performance. The five
/// remaining Examples mismatches are 60 s timeouts
/// (MCCRDT, GameOfLife, SlidingPuzzles,
/// TransitiveClosure, YoYoAllGraphs). TransitiveClosure's
/// ASSUME enumerates every relation on 0..3 and evaluates
/// TC1(R) once per (s, t) pair in its second ASSUME, but
/// TC1 could not memoise by argument: its body calls the
/// LET operator BoundedSeq, and a call to a bound name
/// read as a caller-supplied operator parameter, so the
/// purity check refused. A LET operator is not
/// caller-supplied; it is pure exactly when its body is.
/// These tests pin that reading and its soundness edges.
struct Slice120Tests {
    private func ident(_ name: String) -> Expr {
        Expr(.identifier(name), line: 1)
    }

    private func call(_ name: String, _ argument: Expr) -> Expr {
        Expr(
            .functionCall(
                name: name,
                arguments: [CallArgument(label: nil, value: argument)]),
            line: 1)
    }

    private func letOperator(
        name: String = "G", parameters: [String] = ["y"],
        operatorParameters: [String: Int] = [:], value: Expr,
        body: Expr
    ) -> Expr {
        Expr(
            .letIn(
                bindings: [TLALetBinding(
                    name: name, parameters: parameters, value: value,
                    operatorParameters: operatorParameters)],
                body: body),
            line: 1)
    }

    private func closed(
        _ expression: Expr, bound: Set<String> = ["x"],
        variables: [String] = []
    ) -> Bool {
        isClosedConstantExpression(
            expression, bound: bound, operators: OperatorTable([]),
            constantNames: [], variables: variables, visited: [])
    }

    @Test func pureLetOperatorCallIsClosed() {
        // LET G(y) == y + 1 IN G(x), x a parameter: the
        // BoundedSeq shape. Pure, so the enclosing operator
        // may memoise by argument.
        let expression = letOperator(
            value: Expr(
                .binary(.add, ident("y"),
                        Expr(.literal(.int(1)), line: 1)),
                line: 1),
            body: call("G", ident("x")))
        #expect(closed(expression))
    }

    @Test func recursiveLetOperatorCallIsClosed() {
        // LET G(y) == IF y = 0 THEN 0 ELSE G(y - 1) IN G(x):
        // the TCR shape in TC4. Recursion through the LET
        // binding does not by itself break purity.
        let expression = letOperator(
            value: Expr(
                .conditional(
                    condition: Expr(
                        .binary(.equal, ident("y"),
                                Expr(.literal(.int(0)), line: 1)),
                        line: 1),
                    then: Expr(.literal(.int(0)), line: 1),
                    else: call(
                        "G",
                        Expr(
                            .binary(.subtract, ident("y"),
                                    Expr(.literal(.int(1)), line: 1)),
                            line: 1))),
                line: 1),
            body: call("G", ident("x")))
        #expect(closed(expression))
    }

    @Test func letOperatorReadingVariableIsNotClosed() {
        // LET G(y) == y + n IN G(x) with n a state
        // variable: memoising by x alone would go stale.
        let expression = letOperator(
            value: Expr(.binary(.add, ident("y"), ident("n")), line: 1),
            body: call("G", ident("x")))
        #expect(!closed(expression, variables: ["n"]))
    }

    @Test func letOperatorWithImpureBodyIsNotClosed() {
        // LET G(y) == PrintT(y) IN G(x): the side effect
        // must run per call, not once per argument.
        let expression = letOperator(
            value: call("PrintT", ident("y")),
            body: call("G", ident("x")))
        #expect(!closed(expression))
    }

    @Test func letOperatorParameterUseIsNotClosed() {
        // LET G(op(_)) == op(1) IN G(x): op is supplied by
        // the caller of G, so G's value is not determined
        // by the enclosing arguments alone.
        let expression = letOperator(
            parameters: ["op"], operatorParameters: ["op": 1],
            value: call("op", Expr(.literal(.int(1)), line: 1)),
            body: call("G", ident("x")))
        #expect(!closed(expression))
    }

    @Test func boundOperatorParameterCallIsNotClosed() {
        // A bare call to a bound name with no LET binding
        // behind it is an operator parameter: still
        // refused, as before.
        #expect(!closed(call("op", ident("x")), bound: ["x", "op"]))
    }

    // MARK: LET value caching

    @Test func letValueReferencingSiblingMayCache() {
        // LET r == 1  RR == G(T \ {r}) IN RR: RR reads
        // its sibling r, whose value is fixed for the
        // scope, so RR's value is fixed too. Refusing to
        // cache it re-evaluated TC4's TCR at every read
        // of RR in the comprehension predicate, which
        // branched exponentially down the recursion.
        _ = TLALetBinding(
            name: "r", parameters: [],
            value: Expr(.literal(.int(1)), line: 1))
        let rr = TLALetBinding(
            name: "RR", parameters: [],
            value: call(
                "G",
                Expr(
                    .binary(.setMinus, ident("T"), ident("r")),
                    line: 1)))
        #expect(letValueCacheEligible(
            rr, body: ident("RR"),
            operators: OperatorTable([])))
    }

    @Test func letValueReferencingItselfMayNotCache() {
        // LET RR == RR + 1 IN RR: a self-reading binding
        // stays uncached, as before.
        let rr = TLALetBinding(
            name: "RR", parameters: [],
            value: Expr(
                .binary(.add, ident("RR"),
                        Expr(.literal(.int(1)), line: 1)),
                line: 1))
        #expect(!letValueCacheEligible(
            rr, body: ident("RR"),
            operators: OperatorTable([])))
    }

    // MARK: End-to-end shapes

    @Test func letOperatorReadingStateIsNotMemoisedStale() throws {
        // F(1) reads n through its LET operator; as n
        // changes the invariant must see the new value.
        let source = """
            ---- MODULE Stale ----
            EXTENDS Integers
            VARIABLE n
            F(x) == LET G(y) == y + n IN G(x)
            Init == n = 0
            Next == n' = IF n < 2 THEN n + 1 ELSE n
            Spec == Init /\\ [][Next]_n
            Inv == F(1) = 1 + n
            ====
            """
        let config = """
            SPECIFICATION Spec
            INVARIANT Inv
            """
        let result = try checkTLA(
            source: source, config: config,
            maxStates: 10_000, checkDeadlock: true)
        #expect(result == .noViolationExhausted(exploredStates: 3))
    }

    @Test func transitiveClosureSecondAssumeShapeChecks() throws {
        // The second ASSUME shape: TC1(R) read once per
        // (s, t) pair, TC4's recursive LET operator, over
        // all relations on 0..2.
        let source = """
            ---- MODULE TCSecond ----
            EXTENDS Integers, Sequences, FiniteSets
            Support(R) == {r[1] : r \\in R} \\cup {r[2] : r \\in R}
            TC1(R) ==
              LET BoundedSeq(S, n) == UNION {[1..i -> S] : i \\in 0..n}
                  S == Support(R)
              IN {<<s, t>> \\in S \\X S :
                    \\E p \\in BoundedSeq(S, Cardinality(S)+1) :
                        /\\ Len(p) > 1
                        /\\ p[1] = s
                        /\\ p[Len(p)] = t
                        /\\ \\A i \\in 1..(Len(p)-1) :
                             <<p[i], p[i+1]>> \\in R}
            R ** T == LET SR == Support(R)
                          ST == Support(T)
                      IN {<<r, t>> \\in SR \\X ST :
                            \\E s \\in SR \\cap ST :
                                (<<r, s>> \\in R) /\\ (<<s, t>> \\in T)}
            RECURSIVE TC3(_)
            TC3(R) == LET RR == R ** R
                      IN IF RR \\subseteq R THEN R ELSE TC3(R \\cup RR)
            TC4(R) ==
              LET S == Support(R)
                  RECURSIVE TCR(_)
                  TCR(T) == IF T = {}
                              THEN R
                              ELSE LET r == CHOOSE s \\in T : TRUE
                                       RR == TCR(T \\ {r})
                                   IN RR \\cup {<<s, t>> \\in S \\X S :
                                                  <<s, r>> \\in RR
                                                  /\\ <<r, t>> \\in RR}
              IN TCR(S)
            ASSUME \\A N \\in 0..2 :
                      \\A R \\in SUBSET ((1..N) \\X (1..N)) :
                          /\\ TC1(R) = TC3(R)
                          /\\ TC3(R) = TC4(R)
                          /\\ \\A s, t \\in Support(R) :
                               (<<s, t>> \\in TC1(R))
                                   <=> (<<s, t>> \\in TC4(R))
            ====
            """
        let result = try checkTLA(
            source: source, config: "", maxStates: 10_000)
        #expect(result == .noViolationExhausted(exploredStates: 0))
    }
}
