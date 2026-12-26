import Foundation
import Testing
@testable import TLASwift

/// Slice 133: remaining timeout performance. The
/// YoYoAllGraphs profile still showed substitution and
/// the predicate solver's target-mention walk comparing
/// and hashing name strings at every node, even though
/// identifier/call expressions and binders already carry
/// interned ids. Those walks now compare ids. These
/// tests pin the semantics the id form must preserve:
/// which occurrence shapes substitute, duplicate
/// assignment order, shadowing under each binder shape,
/// capture avoidance, and definition mentions through
/// the solver (a definition reading a primed variable,
/// an unread parameter, a binder shadowing a variable).
struct Slice133Tests {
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

    @Test func freeNameIDsMatchFreeNames() {
        // The id form of the free-name scan reads the
        // same scope: binder, LET, lambda, and `$0`
        // names are bound inside, domains are read
        // outside, and a member-access base counts.
        let expression = Expr(
            .letIn(
                bindings: [TLALetBinding(
                    name: "local",
                    parameters: ["p"],
                    value: binary(ident("p"), ident("outer")))],
                body: Expr(
                    .quantified(
                        isUniversal: true,
                        binders: [TLABinder(
                            name: "msg", domain: ident("mailbox"))],
                        body: binary(
                            call("local", ident("msg")),
                            Expr(
                                .memberAccess(
                                    typeName: "record",
                                    caseName: "ready"),
                                line: 1))),
                    line: 1)),
            line: 1)
        #expect(
            freeNameIDsAppearing(in: expression)
                == Set(freeNamesAppearing(in: expression).map {
                    NameInterner.id(for: $0)
                }))
        #expect(
            freeNameIDsAppearing(in: expression)
                == Set(["outer", "mailbox", "record"].map {
                    NameInterner.id(for: $0)
                }))
    }

    @Test func duplicateAssignmentsKeepTheirOrder() {
        // Identifier and call substitution take the first
        // assignment for a name; the member-access base
        // takes the last. The id form must not reorder.
        let assignments: [(name: String, value: Expr)] = [
            (name: "x", value: ident("first")),
            (name: "x", value: ident("second")),
        ]
        #expect(
            substituting(ident("x"), assignments: assignments)
                == ident("first"))
        #expect(
            substituting(
                call("x", ident("a")), assignments: assignments)
                == call("first", ident("a")))
        let member = Expr(
            .memberAccess(typeName: "x", caseName: "ready"),
            line: 1)
        #expect(
            substituting(member, assignments: assignments)
                == Expr(
                    .member(base: ident("second"), name: "ready"),
                    line: 1))
    }

    @Test func renamingReachesCallsOnly() {
        // Renaming prefixes operator calls in the name
        // set; identifiers and other calls stay, and a
        // binder with the renamed name does not rename
        // the call under it... calls are not shadowed by
        // binders in this walk, so the inner call renames
        // exactly as the string form did.
        let expression = binary(
            call("Inner", ident("Inner")),
            call("Outer", ident("x")))
        let result = renamingCalls(
            expression, names: ["Inner"], prefix: "M!")
        #expect(
            result == binary(
                call("M!Inner", ident("Inner")),
                call("Outer", ident("x"))))
    }

    @Test func shadowingUnderEachBinderShape() {
        // Tuple binder, LET name and parameter, lambda
        // parameter, CHOOSE binder, and `$0`: occurrences
        // under each stay, free occurrences substitute.
        let tupleBinder = TLABinder(
            name: "<<x, y>>", domain: ident("S"),
            tupleNames: ["x", "y"])
        let shapes: [Expr] = [
            Expr(
                .quantified(
                    isUniversal: false, binders: [tupleBinder],
                    body: binary(ident("x"), ident("y"))),
                line: 1),
            Expr(
                .letIn(
                    bindings: [TLALetBinding(
                        name: "x", parameters: ["y"],
                        value: binary(ident("x"), ident("y")))],
                    body: binary(ident("x"), ident("y"))),
                line: 1),
            Expr(
                .lambda(
                    parameters: ["x"],
                    body: binary(ident("x"), ident("y"))),
                line: 1),
            Expr(
                .choose(
                    binder: TLABinder(
                        name: "x", domain: ident("S")),
                    body: binary(ident("x"), ident("y"))),
                line: 1),
            Expr(
                .allSatisfy(
                    base: ident("xs"),
                    predicate: binary(ident("$0"), ident("x"))),
                line: 1),
        ]
        for shape in shapes {
            let result = substituting(
                shape,
                assignments: [
                    (name: "x", value: ident("a")),
                    (name: "y", value: ident("b")),
                    (name: "$0", value: ident("c")),
                ])
            // Only the free `y` of the lambda/choose
            // shapes and the free `x` of allSatisfy move;
            // every shape keeps its bound occurrences.
            #expect(result != shape || shape == shapes[0]
                || shape == shapes[1])
            #expect(
                !freeNamesAppearing(in: result)
                    .contains("a") || shape == shapes[4])
        }
        // Exact forms for the two shapes with a free read.
        #expect(
            substituting(
                shapes[2],
                assignments: [(name: "y", value: ident("b"))])
                == Expr(
                    .lambda(
                        parameters: ["x"],
                        body: binary(ident("x"), ident("b"))),
                    line: 1))
        #expect(
            substituting(
                shapes[4],
                assignments: [
                    (name: "x", value: ident("a")),
                    (name: "$0", value: ident("c")),
                ])
                == Expr(
                    .allSatisfy(
                        base: ident("xs"),
                        predicate: binary(ident("$0"), ident("a"))),
                    line: 1))
    }

    @Test func captureAvoidanceByID() {
        // Substituting x := msg under a `msg` binder
        // renames the binder; the inserted msg stays the
        // outer one.
        let expression = Expr(
            .quantified(
                isUniversal: true,
                binders: [TLABinder(
                    name: "msg", domain: ident("S"))],
                body: binary(ident("msg"), ident("x"))),
            line: 1)
        let result = substituting(
            expression,
            assignments: [(name: "x", value: ident("msg"))])
        #expect(result != expression)
        #expect(
            freeNamesAppearing(in: result) == ["S", "msg"])
    }

    @Test func definitionMentionsThroughSolver() throws {
        // A definition reading a primed variable through
        // a parameter the body reads, and one whose
        // parameter is unread: the solver's mention walk
        // must still find the target (and only it), so
        // ENABLED and the relational Next solve.
        let result = try checkTLA(source: """
            ---- MODULE Mentions ----
            EXTENDS Naturals
            VARIABLES x, y
            Init == x = 0 /\\ y = 0
            Bump(v) == x' = v
            Ignore(v) == y' = 1
            Next == \\E n \\in 1..2 :
                /\\ Bump(n)
                /\\ Ignore(x)
                /\\ ENABLED Bump(n)
            Spec == Init /\\ [][Next]_<<x, y>>
            Inv == x <= 2 /\\ y <= 1
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 3),
            "gave \(result)")
    }

    @Test func binderShadowingDefinitionInMentions() throws {
        // A binder named like a definition inside the
        // action: reads under it are the binder's, so
        // the mention walk must not expand the
        // definition there, while the call outside the
        // binder still assigns the target.
        let result = try checkTLA(source: """
            ---- MODULE Shadow ----
            EXTENDS Naturals
            VARIABLE x
            Init == x = 0
            Helper(n) == x' = n
            Step == Helper(1)
                /\\ (\\E Helper \\in {1} : Helper = 1)
            Next == Step
            Spec == Init /\\ [][Next]_x
            Inv == x <= 1
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 2),
            "gave \(result)")
    }
}
