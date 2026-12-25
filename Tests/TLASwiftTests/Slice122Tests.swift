import Foundation
import Testing
@testable import TLASwift

/// Slice 122: remaining timeout performance. After slice
/// 121 the YoYoAllGraphs profile still showed
/// `substituting` at 34% inclusive with retain/release
/// dominating: every relevant substitution rebuilt the
/// whole tree, including subtrees that mention none of
/// the substituted or renamed names. Expressions now
/// carry a name bloom summary so substitution can return
/// such subtrees untouched. These tests pin the
/// substitution semantics the pruning must preserve:
/// every place a name can be read (identifier, operator
/// call, member-access base), capture avoidance, and
/// shadowing under each binder shape.
struct Slice122Tests {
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

    private func binary(_ left: Expr, _ right: Expr) -> Expr {
        Expr(.binary(.add, left, right), line: 1)
    }

    @Test func substitutionReachesOnlyRelevantBranch() {
        // A deep irrelevant branch beside a relevant leaf:
        // pruning must not skip the leaf, and the result
        // must equal the fully rebuilt tree.
        let irrelevant = binary(
            call("G", ident("a")), binary(ident("b"), ident("c")))
        let expression = binary(irrelevant, ident("x"))
        let result = substituting(
            expression,
            assignments: [(name: "x", value: ident("z"))])
        #expect(result == binary(irrelevant, ident("z")))
    }

    @Test func memberAccessBaseSubstitutes() {
        // `local.ready` where local is substituted: the
        // only occurrence of the name is the member-access
        // base, so the summary must mention it.
        let expression = Expr(
            .memberAccess(typeName: "local", caseName: "ready"),
            line: 1)
        let result = substituting(
            expression,
            assignments: [(name: "local", value: ident("record"))])
        #expect(result == Expr(
            .member(base: ident("record"), name: "ready"), line: 1))
    }

    @Test func operatorCallSubstitutesByName() {
        // The only occurrence is the call's own name
        // (INSTANCE operator substitution).
        let expression = binary(call("Constraint", ident("s")), ident("t"))
        let result = substituting(
            expression,
            assignments: [(
                name: "Constraint", value: ident("MyConstraint"))])
        #expect(result == binary(
            call("MyConstraint", ident("s")), ident("t")))
    }

    @Test func shadowedOnlyOccurrenceUnchanged() {
        // \A x \in S : x + y substituting x := a: x occurs
        // only shadowed, so the tree is unchanged.
        let expression = Expr(
            .quantified(
                isUniversal: true,
                binders: [TLABinder(name: "x", domain: ident("S"))],
                body: binary(ident("x"), ident("y"))),
            line: 1)
        let result = substituting(
            expression,
            assignments: [(name: "x", value: ident("a"))])
        #expect(result == expression)
    }

    @Test func captureAvoidanceStillRenamesUnderPruning() {
        // The capture-avoidance rename must still fire
        // when the relevant occurrence sits under a binder
        // beside an irrelevant branch.
        let quantified = Expr(
            .quantified(
                isUniversal: false,
                binders: [TLABinder(
                    name: "block", domain: ident("S"))],
                body: call("P", ident("signedBlock"))),
            line: 1)
        let expression = binary(ident("other"), quantified)
        let result = substituting(
            expression,
            assignments: [
                (name: "signedBlock", value: ident("block"))])
        guard case .binary(_, _, let right) = result.kind,
              case .quantified(_, let binders, let body)
                = right.kind else {
            Issue.record("expected quantified, got \(result)")
            return
        }
        #expect(binders.first?.name != "block")
        #expect(body == call("P", ident("block")))
    }

    @Test func renamingReachesDeepBranch() {
        let expression = binary(
            ident("a"), binary(ident("b"), call("F", ident("x"))))
        let result = renamingCalls(
            expression, names: ["F"], prefix: "M!")
        #expect(result == binary(
            ident("a"), binary(ident("b"), call("M!F", ident("x")))))
    }

    @Test func substitutionUnderEachBinderShape() {
        // LET, LAMBDA, CHOOSE, set builder, and function
        // constructor bodies all substitute free names and
        // respect their own shadowing.
        let letIn = Expr(
            .letIn(
                bindings: [TLALetBinding(
                    name: "y", parameters: [],
                    value: ident("x"))],
                body: binary(ident("y"), ident("x"))),
            line: 1)
        let lambda = Expr(
            .lambda(
                parameters: ["y"],
                body: binary(ident("y"), ident("x"))),
            line: 1)
        let choose = Expr(
            .choose(
                binder: TLABinder(name: "y", domain: ident("S")),
                body: binary(ident("y"), ident("x"))),
            line: 1)
        let builder = Expr(
            .setBuilder(
                element: ident("x"),
                binders: [TLABinder(name: "y", domain: ident("S"))],
                predicate: binary(ident("y"), ident("x"))),
            line: 1)
        let constructor = Expr(
            .functionConstructor(
                binders: [TLABinder(name: "y", domain: ident("S"))],
                body: binary(ident("y"), ident("x"))),
            line: 1)
        for expression in [letIn, lambda, choose, builder, constructor] {
            let result = substituting(
                expression,
                assignments: [(name: "x", value: ident("z"))])
            #expect(
                !namesAppearing(in: result).contains("x"),
                "x survived substitution in \(expression.kind)")
            #expect(namesAppearing(in: result).contains("z"))
        }
    }

    @Test func nameSummaryMentionsReadNames() {
        // The summary is a superset of the names read as
        // identifiers, calls, and member-access bases:
        // pruning on it can only skip subtrees that read
        // none of the candidate names.
        let expression = binary(
            call("F", ident("x")),
            Expr(
                .memberAccess(typeName: "local", caseName: "ready"),
                line: 1))
        for name in ["F", "x", "local"] {
            #expect(
                expression.nameBloom
                    & Expr.nameBloomBit(for: name) != 0,
                "summary misses \(name)")
        }
    }
}
