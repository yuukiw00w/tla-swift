import Testing
@testable import TLASwift

/// Fortieth slice: sequence-operation performance on the bounded
/// queue benchmark. The profile (gprofng, release) showed the
/// queue's time in retain/release traffic around evaluation,
/// the builtin dispatch (`String.split` on the operator name and
/// an arguments array map per `Len`/`Head`/`Tail`/`Append`
/// call), `Seq(S)` membership re-deciding each element against
/// the range expression, and `checkComparable` being paid per
/// model-value candidate in set membership. The optimisations
/// are dispatch and allocation cuts only; these tests pin the
/// semantics they must not move: sequence builtin results and
/// failure shapes, `Seq(S)` membership (including the empty
/// sequence not evaluating the range), model-value comparison
/// failures, and workers=1/2 agreement on a queue model.
struct Slice40Tests {
    private func expectHolds(
        _ test: String, extends: String = "Naturals, Sequences, TLC",
        config: String = ""
    ) throws {
        let result = try checkTLA(
            source: """
                ---- MODULE QueueCase ----
                EXTENDS \(extends)
                \(test)
                VARIABLE conformance_state
                Init == conformance_state = TRUE
                Next == UNCHANGED conformance_state
                Inv == conformance_state /\\ Test
                ====
                """,
            config: config + "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        )
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "\(test) gave \(result)")
    }

    private func expectCrashes(
        _ test: String, extends: String = "Naturals, Sequences, TLC",
        config: String = ""
    ) throws {
        let result = try checkTLA(
            source: """
                ---- MODULE QueueCase ----
                EXTENDS \(extends)
                \(test)
                VARIABLE conformance_state
                Init == conformance_state = TRUE
                Next == UNCHANGED conformance_state
                Inv == conformance_state /\\ Test
                ====
                """,
            config: config + "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        )
        #expect(result.isCrash, "\(test) gave \(result)")
    }

    // MARK: Sequence builtins

    @Test func sequenceBuiltinResults() throws {
        try expectHolds(
            "Test == Len(<<1, 2, 3>>) = 3 /\\ Head(<<1, 2>>) = 1 "
                + "/\\ Tail(<<1, 2, 3>>) = <<2, 3>> "
                + "/\\ Append(<<1>>, 2) = <<1, 2>> "
                + "/\\ Len(<<>>) = 0 /\\ Append(<<>>, 1) = <<1>>")
        // A function on 1..n is a sequence too.
        try expectHolds(
            "Test == Len([i \\in 1..2 |-> i]) = 2 "
                + "/\\ Head([i \\in 1..2 |-> i + 10]) = 11 "
                + "/\\ Tail([i \\in 1..2 |-> i]) = <<2>> "
                + "/\\ Append([i \\in 1..1 |-> i], 9) = <<1, 9>>")
        // Strings keep their Len/Tail reading; Head has none.
        try expectHolds(
            "Test == Len(\"abc\") = 3 /\\ Tail(\"abc\") = \"bc\"")
    }

    @Test func sequenceBuiltinFailures() throws {
        try expectCrashes("Test == Head(<<>>) = 1")
        try expectCrashes("Test == Tail(<<>>) = <<>>")
        try expectCrashes("Test == Len(1) = 1")
        try expectCrashes("Test == Append(1, 2) = <<1, 2>>")
        try expectCrashes("Test == Head(\"abc\") = \"a\"")
    }

    // MARK: Seq(S) membership

    @Test func seqMembership() throws {
        try expectHolds(
            "Test == <<1, 2>> \\in Seq({1, 2, 3}) "
                + "/\\ <<>> \\in Seq({1}) "
                + "/\\ ~(<<1, 4>> \\in Seq({1, 2, 3}))")
        // The empty sequence is a member without evaluating the
        // range: a failing range expression is never reached.
        try expectHolds("Test == <<>> \\in Seq({1 \\div 0})")
        try expectCrashes("Test == \"abc\" \\in Seq({\"a\"})")
        try expectCrashes("Test == 1 \\in Seq({1})")
    }

    // MARK: Model-value membership comparison

    @Test func modelValueMembership() throws {
        // Untyped model values compare unequal to everything
        // else; membership is decided, not a failure.
        try expectHolds(
            "CONSTANT a, b\n"
                + "Test == a \\in {a, b} /\\ ~(a \\in {1, 2}) "
                + "/\\ ~(1 \\in {a, b})",
            config: "CONSTANTS a = a\nCONSTANTS b = b\n")
    }

    @Test func typedModelValueComparisonStillFails() throws {
        // Typed model values of different types do not compare:
        // the membership search reaching one is a failure, even
        // though untyped model values search cleanly.
        try expectCrashes(
            "CONSTANT T_a, U_b\nTest == T_a \\in {U_b}",
            config: "CONSTANTS T_a = T_a\nCONSTANTS U_b = U_b\n")
    }

    // MARK: Workers agree on a queue

    @Test func queueWorkersAgree() throws {
        let source = """
            enum Item { case a, b, c }
            var queue: [Item] = []
            var received: [Item] = []
            func produce(item: Item) {
                guard queue.count < 3 && queue.count + received.count < 4
                else { return }
                queue.append(item)
            }
            func consume() {
                guard let head = queue.first else { return }
                received.append(head)
                queue.removeFirst()
            }
            func bounded() -> Bool {
                queue.count <= 3 && received.count <= 4
            }
            """
        var oneWorker = CheckOptions()
        oneWorker.workers = 1
        var twoWorkers = CheckOptions()
        twoWorkers.workers = 2
        let serial = try check(
            source: source, moduleName: "Queue",
            maxStates: 100_000, options: oneWorker)
        let parallel = try check(
            source: source, moduleName: "Queue",
            maxStates: 100_000, options: twoWorkers)
        #expect(serial == parallel)
        guard case .noViolationExhausted = serial else {
            Issue.record("expected exhausted, got \(serial)")
            return
        }
    }
}
