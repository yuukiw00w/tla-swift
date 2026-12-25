import Foundation
import Testing
@testable import TLASwift

/// Slice 121: remaining timeout performance. Profiling the
/// four remaining 60 s timeouts (MCCRDT, GameOfLife,
/// SlidingPuzzles, YoYoAllGraphs) showed substitution's
/// entry scan dominating YoYoAllGraphs and SlidingPuzzles:
/// every `substituting` call built the full
/// `Set<String>` of appearing names (SipHash per name,
/// a child array per node) plus a name set per assignment
/// value, even when no binder could capture anything.
/// These tests pin the substitution semantics the faster
/// scan must preserve.
struct Slice121Tests {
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

    @Test func irrelevantSubstitutionReturnsExpression() {
        let expression = Expr(
            .binary(.add, ident("x"), ident("y")), line: 1)
        let result = substituting(
            expression,
            assignments: [(name: "z", value: ident("w"))])
        #expect(result == expression)
    }

    @Test func relevantSubstitutionReplacesOnlyNamed() {
        let expression = Expr(
            .binary(.add, ident("x"), call("F", ident("x"))),
            line: 1)
        let result = substituting(
            expression,
            assignments: [(name: "x", value: ident("a"))])
        #expect(result == Expr(
            .binary(.add, ident("a"), call("F", ident("a"))),
            line: 1))
    }

    @Test func binderShadowingBlocksSubstitution() {
        // \A x \in S : x + y, substituting x := a and
        // y := b: the binder's x is not the substituted x.
        let body = Expr(
            .binary(.add, ident("x"), ident("y")), line: 1)
        let expression = Expr(
            .quantified(
                isUniversal: true,
                binders: [TLABinder(name: "x", domain: ident("S"))],
                body: body),
            line: 1)
        let result = substituting(
            expression,
            assignments: [
                (name: "x", value: ident("a")),
                (name: "y", value: ident("b")),
            ])
        guard case .quantified(_, let binders, let newBody)
            = result.kind else {
            Issue.record("expected quantified, got \(result)")
            return
        }
        #expect(binders.map(\.name) == ["x"])
        #expect(newBody == Expr(
            .binary(.add, ident("x"), ident("b")), line: 1))
    }

    @Test func captureAvoidanceRenamesBinder() {
        // \E block \in S : P(signedBlock), substituting
        // signedBlock := block: the binder must be renamed
        // so the inserted block is not captured.
        let expression = Expr(
            .quantified(
                isUniversal: false,
                binders: [TLABinder(
                    name: "block", domain: ident("S"))],
                body: call("P", ident("signedBlock"))),
            line: 1)
        let result = substituting(
            expression,
            assignments: [
                (name: "signedBlock", value: ident("block"))])
        guard case .quantified(_, let binders, let body)
            = result.kind else {
            Issue.record("expected quantified, got \(result)")
            return
        }
        #expect(binders.first?.name != "block")
        #expect(body == call("P", ident("block")))
    }

    @Test func renamingCallsPrefixesOnlyNamedCalls() {
        let expression = Expr(
            .binary(.add, call("F", ident("x")),
                    call("G", ident("x"))),
            line: 1)
        let result = renamingCalls(
            expression, names: ["F"], prefix: "M!")
        #expect(result == Expr(
            .binary(.add, call("M!F", ident("x")),
                    call("G", ident("x"))),
            line: 1))
    }

    @Test func namesAppearingCoversBindersAndExceptKeys() {
        // LET f(p) == p IN [r EXCEPT ![k] = f(v)]
        let except = Expr(
            .except(
                base: ident("r"),
                updates: [TLAExceptUpdate(
                    path: [.key(ident("k"))],
                    value: call("f", ident("v")))]),
            line: 1)
        let expression = Expr(
            .letIn(
                bindings: [TLALetBinding(
                    name: "f", parameters: ["p"],
                    value: ident("p"))],
                body: except),
            line: 1)
        #expect(namesAppearing(in: expression)
            == ["f", "p", "r", "k", "v"])
        #expect(expressionMentionsAny(
            of: ["k"], in: expression))
        #expect(!expressionMentionsAny(
            of: ["absent"], in: expression))
    }

    @Test func childVisitorMatchesExpressionChildren() {
        let shapes: [Expr] = [
            Expr(.binary(.add, ident("a"), ident("b")),
                 line: 1),
            Expr(
                .quantified(
                    isUniversal: true,
                    binders: [TLABinder(
                        name: "x", domain: ident("S"))],
                    body: ident("x")),
                line: 1),
            Expr(
                .except(
                    base: ident("r"),
                    updates: [TLAExceptUpdate(
                        path: [.key(ident("k"))],
                        value: ident("v"))]),
                line: 1),
            Expr(
                .letIn(
                    bindings: [TLALetBinding(
                        name: "f", parameters: ["p"],
                        value: ident("p"))],
                    body: call("f", ident("a"))),
                line: 1),
            Expr(
                .fairness(
                    isStrong: false,
                    subscript: ident("vars"),
                    action: call("Next", ident("x"))),
                line: 1),
            ident("leaf"),
        ]
        for shape in shapes {
            var visited: [Expr] = []
            forEachExpressionChild(of: shape) { child in
                visited.append(child)
                return true
            }
            #expect(visited == expressionChildren(of: shape))
        }
    }
}
