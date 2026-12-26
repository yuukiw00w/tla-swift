import Foundation
import Testing
@testable import TLASwift

/// Slice 129: remaining timeout performance. Profiling
/// the four remaining 60 s Examples timeouts showed
/// retain/release throughout, with `substituting` and
/// the child walks copying every `Expr` they visit.
/// These tests pin the semantics the borrowing walks
/// preserve, including source columns through a rebuild
/// that changes nothing below it.
struct Slice129Tests {
    @Test func rebuildingPreservesColumns() {
        // A rebuild whose transform changes nothing keeps
        // every node's line and column: diagnostics point
        // into the rebuilt tree, so a dropped column
        // misplaces the caret.
        let inner = Expr(.identifier("x"), line: 3, column: 7)
        let expr = Expr(
            .binary(.add, inner,
                    Expr(.literal(.int(1)), line: 3, column: 11)),
            line: 3, column: 5)
        let rebuilt = rebuildingExpression(expr) { $0 }
        #expect(rebuilt == expr)
        #expect(rebuilt.column == 5)
        guard case .binary(_, let left, _) = rebuilt.kind
        else {
            Issue.record("expected a binary expression")
            return
        }
        #expect(left.column == 7)
    }

    @Test func rebuildingStillTransforms() {
        let expr = Expr(
            .binary(
                .add, Expr(.identifier("x"), line: 1, column: 3),
                Expr(.identifier("y"), line: 1, column: 7)),
            line: 1, column: 1)
        let rebuilt = rebuildingExpression(expr) { child in
            if case .identifier("x") = child.kind {
                return Expr(
                    .literal(.int(2)),
                    line: child.line, column: child.column)
            }
            return child
        }
        guard case .binary(_, let left, let right) = rebuilt.kind
        else {
            Issue.record("expected a binary expression")
            return
        }
        #expect(left.kind == .literal(.int(2)))
        #expect(left.column == 3)
        #expect(right.kind == .identifier("y"))
        #expect(right.column == 7)
    }

    @Test func substitutionRespectsShadowingAndColumns() {
        // Substituting x under a binder that binds x
        // leaves the body occurrence alone, while the
        // binder domain (read outside the binder) is
        // substituted; columns survive.
        let binder = TLABinder(
            name: "x",
            domain: Expr(.identifier("x"), line: 2, column: 12))
        let body = Expr(
            .binary(
                .add, Expr(.identifier("x"), line: 2, column: 20),
                Expr(.identifier("y"), line: 2, column: 24)),
            line: 2, column: 18)
        let expr = Expr(
            .quantified(isUniversal: true, binders: [binder],
                        body: body),
            line: 2, column: 3)
        let result = substituting(
            expr,
            assignments: [
                (name: "x",
                 value: Expr(.literal(.int(1)), line: 0)),
                (name: "y",
                 value: Expr(.literal(.int(2)), line: 0)),
            ])
        guard case .quantified(_, let binders, let newBody)
            = result.kind
        else {
            Issue.record("expected a quantified expression")
            return
        }
        #expect(binders[0].domain.kind == .literal(.int(1)))
        guard case .binary(_, let left, let right) = newBody.kind
        else {
            Issue.record("expected a binary body")
            return
        }
        #expect(left.kind == .identifier("x"))
        #expect(left.column == 20)
        #expect(right.kind == .literal(.int(2)))
        #expect(result.column == 3)
    }

    @Test func childWalkVisitsEveryChildInOrder() {
        let expr = Expr(
            .conditional(
                condition: Expr(.identifier("c"), line: 1),
                then: Expr(.identifier("a"), line: 1),
                else: Expr(.identifier("b"), line: 1)),
            line: 1)
        var seen: [String] = []
        let completed = forEachExpressionChild(of: expr) { child in
            if case .identifier(let name) = child.kind {
                seen.append(name)
            }
            return true
        }
        #expect(completed)
        #expect(seen == ["c", "a", "b"])
        // Early stop still stops.
        var stopped: [String] = []
        let finished = forEachExpressionChild(of: expr) { child in
            if case .identifier(let name) = child.kind {
                stopped.append(name)
            }
            return false
        }
        #expect(!finished)
        #expect(stopped == ["c"])
    }

    @Test func nameScansSeeBindersAndFreeNames() {
        // `LET down == {msg \in mailbox : msg > 0} IN down`:
        // appearing names include the bound msg, free
        // names do not.
        let setBuilder = Expr(
            .setBuilder(
                element: Expr(.identifier("msg"), line: 1),
                binders: [TLABinder(
                    name: "msg",
                    domain: Expr(.identifier("mailbox"), line: 1))],
                predicate: Expr(
                    .binary(
                        .greater,
                        Expr(.identifier("msg"), line: 1),
                        Expr(.literal(.int(0)), line: 1)),
                    line: 1)),
            line: 1)
        let expr = Expr(
            .letIn(
                bindings: [TLALetBinding(
                    name: "down", parameters: [],
                    value: setBuilder)],
                body: Expr(.identifier("down"), line: 1)),
            line: 1)
        #expect(namesAppearing(in: expr)
            == ["down", "msg", "mailbox"])
        #expect(freeNamesAppearing(in: expr) == ["mailbox"])
        #expect(expressionMentionsAny(
            of: ["msg"], in: expr))
        #expect(!expressionMentionsAny(
            of: ["absent"], in: expr))
    }

    @Test func alphaRenamingAvoidsCapture() {
        // Renaming binders that would capture `y` keeps
        // the body's free `y` free and renames the bound
        // occurrences with the binder.
        let expr = Expr(
            .quantified(
                isUniversal: false,
                binders: [TLABinder(
                    name: "y",
                    domain: Expr(.identifier("s"), line: 1))],
                body: Expr(
                    .binary(
                        .equal,
                        Expr(.identifier("y"), line: 1),
                        Expr(.identifier("z"), line: 1)),
                    line: 1)),
            line: 1)
        var counter = 0
        let renamed = alphaRenamingBinders(
            expr, avoiding: ["y"]
        ) { binder in
            counter += 1
            return "\(binder)__fresh\(counter)"
        }
        guard case .quantified(_, let binders, let body)
            = renamed.kind
        else {
            Issue.record("expected a quantified expression")
            return
        }
        #expect(binders[0].name == "y__fresh1")
        guard case .binary(_, let left, let right) = body.kind
        else {
            Issue.record("expected a binary body")
            return
        }
        #expect(left.kind == .identifier("y__fresh1"))
        #expect(right.kind == .identifier("z"))
    }

    @Test func letBindingSubstitutionResolvesChains() {
        // A chain resolves within the pass cap; a
        // binding read only under its own shadowing
        // binder is left alone and terminates.
        let body = Expr(.identifier("a"), line: 1)
        let bindings = [
            TLALetBinding(
                name: "a", parameters: [],
                value: Expr(.identifier("b"), line: 1)),
            TLALetBinding(
                name: "b", parameters: [],
                value: Expr(.literal(.int(3)), line: 1)),
        ]
        #expect(substitutingLetBindings(body, bindings: bindings)
            .kind == .literal(.int(3)))
        let shadowed = Expr(
            .quantified(
                isUniversal: true,
                binders: [TLABinder(
                    name: "a",
                    domain: Expr(.identifier("s"), line: 1))],
                body: Expr(.identifier("a"), line: 1)),
            line: 1)
        #expect(substitutingLetBindings(
            shadowed, bindings: bindings) == shadowed)
    }
}
