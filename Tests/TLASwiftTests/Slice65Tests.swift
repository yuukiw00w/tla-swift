import Foundation
import Testing
@testable import TLASwift

// Sixty-fifth slice: arbitrary expressions as BY facts.
// `PROOF BY expr, ...` (the TLAPM form) proves each
// expression fact from the context -- ASSUME items,
// discharged steps, and earlier BY facts in the same list --
// before it may be used as an assumption for the goal. A
// fact that is refuted or undecided keeps the whole
// obligation unproven with the fact named in the reason;
// it is never assumed. Bare names keep their old meaning
// (discharged step, earlier proved theorem, definition, or
// backend), so a definition used as a fact is written
// parenthesised: `BY (Inv)`.

private func unprovenReasons(
    _ result: TheoremProofResult
) -> [String] {
    result.obligations.compactMap {
        if case .unproven(let reason) = $0.status {
            return reason
        }
        return nil
    }
}

private let fairJob = """
    ---- MODULE FairJobByFact ----
    EXTENDS Integers
    VARIABLE state
    Init == state = "running"
    Finish == state = "running" /\\ state' = "done"
    Next == Finish
    Spec == Init /\\ [][Next]_state
    FairSpec == Spec /\\ WF_state(Finish)
    """

@Test func expressionFactIsProvedThenUsedByModusPonens() throws {
    // The goal alone is a bare eventually under an ASSUME;
    // the BY expression fact is the temporal theorem,
    // proved by the temporal obligations (fairness checked
    // against its own antecedent), and modus ponens with
    // the assumed FairSpec closes the goal.
    let source = fairJob + """
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF BY (FairSpec => <>(state = "done"))
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 1)
    #expect(results.first?.isProved == true)

    // Without the BY fact the same goal stays unproven:
    // the fact is load-bearing, not decoration.
    let bare = fairJob + """
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF OBVIOUS
        ====
        """
    let bareResults = try proveTheoremsTLA(source: bare)
    #expect(bareResults.first?.isProved == false)
}

@Test func falseExpressionFactIsNeverAssumed() throws {
    // BY FALSE must not prove anything: the fact is
    // refuted, so the obligation is unproven naming it.
    let source = """
        ---- MODULE ByFalse ----
        EXTENDS Integers
        THEOREM TRUE
        PROOF BY FALSE
        THEOREM ASSUME NEW CONSTANT n PROVE n >= 0
        PROOF BY n >= 1
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results.allSatisfy { !$0.isProved })
    let reasons = results.flatMap(unprovenReasons)
    #expect(reasons.contains { $0.contains("BY FALSE") })
    #expect(reasons.contains { $0.contains("BY n >= 1") })
}

@Test func undecidedExpressionFactStaysUnproven() throws {
    // A fact outside the fragment (unknown operator) is
    // not discharged, so it cannot be assumed even when
    // the goal is the fact itself -- no circularity.
    let source = """
        ---- MODULE ByUnknown ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n PROVE Foo(n) >= 0
        PROOF BY Foo(n) >= 0
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(unprovenReasons(result).contains {
        $0.contains("BY Foo(n) >= 0")
    })
}

@Test func expressionFactsChainInOrder() throws {
    // Each fact may use the facts before it in the list.
    let source = """
        ---- MODULE ByChain ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n, n >= 0
                PROVE n + 2 >= 2
        PROOF BY n + 1 >= 1, n + 2 >= 2
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.first?.isProved == true)
}

@Test func expressionFactWithCommasAndDef() throws {
    // Commas inside the expression (a two-argument
    // operator application) do not split the fact list,
    // and a DEF section may follow expression facts.
    let source = """
        ---- MODULE ByCommas ----
        EXTENDS Integers
        Plus(a, b) == a + b
        THEOREM ASSUME NEW CONSTANT n, n >= 0
                PROVE Plus(n, 1) >= 1
        PROOF BY Plus(n, 1) >= 1 DEF Plus
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.first?.isProved == true)
}

@Test func parenthesisedDefinitionIsAFactBareNameIsNot() throws {
    // `BY (Inv)` asserts Inv as an expression fact, proved
    // from the context; bare `BY Inv` keeps the old
    // definition-name meaning and asserts nothing, so the
    // stronger goal stays unproved.
    let source = """
        ---- MODULE ByParen ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        Inv == x >= 0
        THEOREM ASSUME x >= 0 PROVE Inv
        PROOF BY (Inv)
        THEOREM ASSUME x >= 0 PROVE x >= 1
        PROOF BY Inv
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results[0].isProved)
    #expect(!results[1].isProved)
}

@Test func stepReferenceAndExpressionFactMix() throws {
    // A QED BY list may mix step references and expression
    // facts; the expression fact is proved from the
    // discharged steps in context.
    let source = """
        ---- MODULE ByMixed ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        Inv == x >= 0
        THEOREM Spec => []Inv
        PROOF
        <1>1. Init => Inv
          PROOF BY DEF Init, Inv
        <1> QED
          PROOF BY <1>1, (Inv /\\ [Next]_x => Inv')
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.first?.isProved == true)
}

@Test func weakAntecedentIsNotClosedByStepFacts() throws {
    // Soundness: initial and preservation facts close
    // `Spec => []Inv`, not `Init => []Inv` -- without
    // [][Next] in the antecedent there is no induction,
    // however the facts are supplied.
    let source = """
        ---- MODULE ByWeak ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        Inv == x >= 0
        THEOREM Init => []Inv
        PROOF BY (Init => Inv), (Inv /\\ [Next]_x => Inv')
        THEOREM Init => []Inv
        PROOF
        <1>1. Init => Inv
          PROOF BY DEF Init, Inv
        <1>2. Inv /\\ [Next]_x => Inv'
          PROOF BY DEF Next, Inv
        <1> QED
          PROOF BY <1>1, <1>2
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results.allSatisfy { !$0.isProved })
}

@Test func otherBackendNamesStayUnproven() throws {
    let source = """
        ---- MODULE ByBackend ----
        EXTENDS Integers
        THEOREM TRUE
        PROOF BY Zenon
        THEOREM TRUE
        PROOF BY Isa("blast")
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results.allSatisfy { !$0.isProved })
    let reasons = results.flatMap(unprovenReasons)
    #expect(reasons.contains { $0.contains("Zenon") })
    #expect(reasons.contains { $0.contains("Isa") })
}

@Test func eventuallyAndTupleFactsParseAsExpressions() throws {
    // `<>P` is an eventually expression, not a step
    // reference; without a spec antecedent it is not
    // discharged. A tuple equality is an expression fact
    // with commas inside the tuple.
    let source = """
        ---- MODULE ByShapes ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        THEOREM TRUE
        PROOF BY <>(x = 3)
        THEOREM ASSUME NEW CONSTANT n, n >= 0
                PROVE n >= 0
        PROOF BY <<n, 1>> = <<n, 1>>
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(!results[0].isProved)
    #expect(unprovenReasons(results[0]).contains {
        $0.contains("<> (x = 3)") || $0.contains("<>(x = 3)")
    })
    #expect(results[1].isProved)
}

@Test func smtFactAfterExpressionFactStillRequestsBackend() throws {
    // A SMTT fact anywhere in the list requests the
    // backend for the expression facts too: the nonlinear
    // fact before it is discharged by the (fake) solver,
    // then assumed for the linear goal.
    let directory = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-smt-by-fact-\(UUID().uuidString)")
    try FileManager.default.createDirectory(
        at: directory, withIntermediateDirectories: true)
    let script = directory.appendingPathComponent("fake.sh")
    try "#!/bin/sh\ncat > /dev/null\necho unsat\n".write(
        to: script, atomically: true, encoding: .utf8)
    try FileManager.default.setAttributes(
        [.posixPermissions: 0o755], ofItemAtPath: script.path)
    let source = """
        ---- MODULE BySMT ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n, NEW CONSTANT m
                PROVE n * n + m * m + 1 >= 2 * n * m + 1
        PROOF BY n * n + m * m >= 2 * n * m, SMTT
        ====
        """
    let results = try proveTheoremsTLA(
        source: source,
        smt: SMTBackendOptions(executablePath: script.path))
    #expect(results.first?.isProved == true)
}

@Test func proveByFactExampleIsProved() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("prove-by-fact.tla")
    let source = try String(contentsOf: examples, encoding: .utf8)
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results.allSatisfy { $0.isProved })
}
