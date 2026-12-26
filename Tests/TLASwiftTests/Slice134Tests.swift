import Foundation
import Testing
@testable import TLASwift

/// Slice 134: remaining timeout performance. The
/// YoYoAllGraphs and MCCRDT profiles are dominated by
/// retain/release: copying an `Expr` copied its whole
/// kind payload (the indirect box, strings, and child
/// arrays), and rebuild walks reconstructed every node
/// on a spine even when no child changed. `Expr` now
/// holds its payload in one immutable box, so a copy
/// is one retain, identity decides equality for the
/// unchanged tree a walk returns, and the generic
/// rebuild keeps the original node when every child
/// comes back identical. These tests pin the semantics
/// that must not move: structural equality and hashing
/// (including line/column), substitution results, and
/// rebuild results when a child does change.
struct Slice134Tests {
    private func ident(_ name: String, line: Int = 1) -> Expr {
        Expr(.identifier(name), line: line)
    }

    private func binary(_ left: Expr, _ right: Expr) -> Expr {
        Expr(.binary(.add, left, right), line: 1)
    }

    @Test func equalTreesStayEqualAndHashEqual() {
        let first = binary(ident("x"), ident("y"))
        let second = binary(ident("x"), ident("y"))
        #expect(first == second)
        #expect(first.hashValue == second.hashValue)
        #expect(Set([first, second]).count == 1)
        // A copy is the same tree, not merely an equal one.
        let copied = first
        #expect(copied.isIdentical(to: first))
        #expect(!second.isIdentical(to: first))
    }

    @Test func lineAndColumnStayPartOfEquality() {
        #expect(ident("x", line: 1) != ident("x", line: 2))
        #expect(
            Expr(.identifier("x"), line: 1, column: 3)
                != Expr(.identifier("x"), line: 1, column: 4))
        #expect(binary(ident("x"), ident("y"))
            != binary(ident("x"), ident("z")))
    }

    @Test func identityRebuildKeepsTheOriginalNode() {
        // A transform that changes nothing returns the
        // very node it was given, at every level: the
        // rebuild walks (target rewriting, alpha
        // renaming, lowering) prune by summary and hand
        // back unchanged subtrees, and rebuilding their
        // parents anyway was pure allocation.
        let expression = Expr(
            .conditional(
                condition: ident("ready"),
                then: binary(ident("x"), ident("y")),
                else: Expr(
                    .functionCall(
                        name: "fee",
                        arguments: [CallArgument(
                            label: nil, value: ident("x"))]),
                    line: 1)),
            line: 1)
        let rebuilt = rebuildingExpression(expression) { $0 }
        #expect(rebuilt.isIdentical(to: expression))
        #expect(rebuilt == expression)
    }

    @Test func changedChildStillRebuilds() {
        let expression = binary(ident("x"), ident("y"))
        let rebuilt = rebuildingExpression(expression) { child in
            child == ident("y") ? ident("z") : child
        }
        #expect(!rebuilt.isIdentical(to: expression))
        #expect(rebuilt == binary(ident("x"), ident("z")))
        // The untouched side keeps its node.
        guard case .binary(_, let left, _) = rebuilt.kind,
              case .binary(_, let originalLeft, _) = expression.kind
        else {
            Issue.record("expected binary expressions")
            return
        }
        #expect(left.isIdentical(to: originalLeft))
    }

    @Test func substitutionResultsAreUnchanged() {
        let expression = binary(ident("x"), ident("y"))
        let substituted = substituting(
            expression,
            assignments: [(name: "x", value: ident("a"))])
        #expect(substituted == binary(ident("a"), ident("y")))
        // No candidate appears: the original tree itself.
        let untouched = substituting(
            expression,
            assignments: [(name: "w", value: ident("a"))])
        #expect(untouched.isIdentical(to: expression))
    }

    @Test func sharedSubtreeStaysSharedThroughCopy() {
        // Successor generation copies expressions into
        // assignments, tuples, and arrays per state; the
        // copies must not deep-copy the tree.
        let shared = binary(ident("x"), ident("y"))
        let holder = [shared, shared]
        #expect(holder[0].isIdentical(to: holder[1]))
        let call = Expr(
            .functionCall(
                name: "fee",
                arguments: [CallArgument(label: nil, value: shared)]),
            line: 1)
        guard case .functionCall(_, let arguments) = call.kind
        else {
            Issue.record("expected a function call")
            return
        }
        #expect(arguments[0].value.isIdentical(to: shared))
    }

    @Test func descriptionStillDistinguishesTrees() {
        // The prover keys fresh abstract variables by
        // the interpolated kind, embedding child
        // descriptions: distinct conditionals must not
        // collapse to one key (the boxed payload's
        // synthesized description did exactly that).
        let first = Expr(
            .conditional(
                condition: Expr(
                    .binary(
                        .equal, ident("b"),
                        Expr(.literal(.int(0)), line: 1)),
                    line: 1),
                then: Expr(.literal(.int(1)), line: 1),
                else: Expr(.literal(.int(0)), line: 1)),
            line: 1)
        let second = Expr(
            .conditional(
                condition: Expr(
                    .binary(
                        .equal, ident("a"),
                        Expr(.literal(.int(0)), line: 1)),
                    line: 1),
                then: Expr(.literal(.int(1)), line: 1),
                else: Expr(.literal(.int(0)), line: 1)),
            line: 1)
        #expect(first.description != second.description)
        #expect(
            "\(first.kind)" != "\(second.kind)")
        #expect(
            binary(ident("x"), ident("y")).description
                == binary(ident("x"), ident("y")).description)
    }
}
