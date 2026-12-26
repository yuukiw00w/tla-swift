import Foundation
import Testing
@testable import TLASwift

/// Slice 130: remaining timeout performance. Profiling
/// YoYoAllGraphs and MCCRDT (gprofng, bounded runs)
/// showed retain/release throughout, `substituting`
/// about 22% inclusive (its entry scan walking the
/// whole tree even after every candidate was found,
/// because binder presence was still undecided), and
/// `mentionsWalk` about 13% inclusive building and
/// unioning a fresh `Set<String>` at every node and
/// copying the bound set at every binder. These tests
/// pin the semantics the faster walks preserve.
struct Slice130Tests {
    @Test func substitutionWithoutBindersReplacesEveryCandidate() {
        // Every candidate appears early in a binder-free
        // tree; the scan may stop there, and both
        // replacements still happen.
        let expr = Expr(
            .binary(
                .and,
                Expr(
                    .binary(
                        .equal, Expr(.identifier("x"), line: 1),
                        Expr(.identifier("y"), line: 1)),
                    line: 1),
                Expr(
                    .binary(
                        .equal, Expr(.identifier("z"), line: 1),
                        Expr(.literal(.int(3)), line: 1)),
                    line: 1)),
            line: 1)
        let result = substituting(expr, assignments: [
            (name: "x", value: Expr(.literal(.int(1)), line: 1)),
            (name: "y", value: Expr(.literal(.int(2)), line: 1)),
        ])
        let expected = Expr(
            .binary(
                .and,
                Expr(
                    .binary(
                        .equal, Expr(.literal(.int(1)), line: 1),
                        Expr(.literal(.int(2)), line: 1)),
                    line: 1),
                Expr(
                    .binary(
                        .equal, Expr(.identifier("z"), line: 1),
                        Expr(.literal(.int(3)), line: 1)),
                    line: 1)),
            line: 1)
        #expect(result == expected)
    }

    @Test func substitutionIrrelevantNamesReturnTreeUnchanged() {
        // No candidate or renaming name is read, binder
        // or not: the tree comes back as written.
        let body = Expr(
            .quantified(
                isUniversal: true,
                binders: [TLABinder(
                    name: "q",
                    domain: Expr(
                        .binary(
                            .range, Expr(.literal(.int(1)), line: 1),
                            Expr(.literal(.int(3)), line: 1)),
                        line: 1))],
                body: Expr(
                    .binary(
                        .greater, Expr(.identifier("q"), line: 1),
                        Expr(.literal(.int(0)), line: 1)),
                    line: 1)),
            line: 1)
        let result = substituting(
            body,
            assignments: [
                (name: "absent",
                 value: Expr(.literal(.int(1)), line: 1))
            ],
            renaming: (names: ["alsoAbsent"], prefix: "M!"))
        #expect(result == body)
    }

    @Test func substitutionStillAvoidsCapture() {
        // The value mentions the binder name: the binder
        // is alpha-renamed so the inserted read stays
        // free, exactly as before the scan change.
        let body = Expr(
            .quantified(
                isUniversal: false,
                binders: [TLABinder(
                    name: "block",
                    domain: Expr(.identifier("received"), line: 1))],
                body: Expr(
                    .binary(
                        .equal, Expr(.identifier("signed"), line: 1),
                        Expr(.identifier("block"), line: 1)),
                    line: 1)),
            line: 1)
        let result = substituting(body, assignments: [
            (name: "signed",
             value: Expr(.identifier("block"), line: 1))
        ])
        // The existential's block read (the inserted
        // value) and the bound block read must differ.
        guard case .quantified(_, let binders, let inner)
            = result.kind,
              case .binary(_, let left, let right) = inner.kind,
              case .identifier(let inserted) = left.kind,
              case .identifier(let boundRead) = right.kind
        else {
            Issue.record("expected a quantified equality")
            return
        }
        #expect(inserted == "block")
        #expect(boundRead == binders[0].name)
        #expect(boundRead != "block")
    }

    @Test func binderShadowingVariableIsNotATargetMention() throws {
        // A quantifier binder reusing the variable's name
        // shadows it: the mentions walk must not treat
        // the bound read as a mention of x', and the
        // bound set must be restored for the conjunct
        // after the quantifier, where x' is a target.
        let source = """
            ---- MODULE ShadowMention ----
            VARIABLE x
            Init == x = 0
            Next == (\\E x \\in 1..2 : x > 0) /\\ x' = 1
            Spec == Init /\\ [][Next]_x
            Inv == x <= 1
            ====
            """
        let result = try checkTLA(
            source: source,
            config: """
                SPECIFICATION Spec
                INVARIANT Inv
                CHECK_DEADLOCK FALSE
                """)
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func letBindingShadowingVariableIsNotATargetMention() throws {
        // Same shadowing through a LET binding, with the
        // target read after it in the same action.
        let source = """
            ---- MODULE LetShadowMention ----
            VARIABLE x
            Init == x = 0
            Next == (LET x == 5 IN x > 0) /\\ x' = 1
            Spec == Init /\\ [][Next]_x
            Inv == x <= 1
            ====
            """
        let result = try checkTLA(
            source: source,
            config: """
                SPECIFICATION Spec
                INVARIANT Inv
                CHECK_DEADLOCK FALSE
                """)
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func environmentReadsMostRecentBinding() {
        // Overwriting replaces in place; removing
        // unbinds; a later rebind is read back.
        var environment = Environment()
        let id = NameInterner.id(for: "slice130value")
        environment.set(.int(1), forID: id)
        environment.set(.int(2), forID: id)
        #expect(environment.value(forID: id) == .int(2))
        environment.set(nil, forID: id)
        #expect(environment.value(forID: id) == nil)
        environment.set(.string("back"), forID: id)
        #expect(environment.value(forID: id) == .string("back"))
    }
}
