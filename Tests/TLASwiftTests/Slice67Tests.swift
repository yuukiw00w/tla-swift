import Foundation
import Testing
@testable import TLASwift

// Sixty-seventh slice: ASSUME/PROVE in nested position.
// SANY does not treat ASSUME/PROVE as a general
// expression -- a definition body `A == ASSUME TRUE
// PROVE TRUE` is a parse error, and that stays one.
// The nested positions SANY does allow are an assumption
// item inside another ASSUME list (labelled or not) and
// a SUFFICES step; this prover also accepts it as a
// BY/USE/HIDE expression fact, under the same
// discharge-before-assume contract as other expression
// facts. A nested ASSUME/PROVE is the implication (and,
// for `NEW CONSTANT n \in S`, the universal
// quantification) it states: its assumptions enter only
// that subproof's context and never leak out.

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

private let counter = """
    ---- MODULE NestedAssumeCounter ----
    EXTENDS Integers
    VARIABLE x
    Init == x = 0
    Next == x' = x + 1
    Spec == Init /\\ [][Next]_x
    Inv == x >= 0

    """

@Test func nestedAssumeProveAsAssumptionItem() throws {
    // The corpus shape: an ASSUME/PROVE nested as an
    // assumption. The nested implication plus its
    // antecedent, also assumed, closes the goal by
    // modus ponens; without the antecedent it does not.
    let source = counter + """
        THEOREM ASSUME ASSUME TRUE PROVE FALSE PROVE FALSE
        PROOF OBVIOUS
        THEOREM ASSUME ASSUME x >= 1 PROVE x >= 2, x >= 1
          PROVE x >= 2
        PROOF OBVIOUS
        THEOREM ASSUME ASSUME x >= 1 PROVE x >= 2
          PROVE x >= 2
        PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results[0].isProved)
    #expect(results[1].isProved)
    #expect(!results[2].isProved)
}

@Test func labelledNestedAssumeProveAssumption() throws {
    let source = counter + """
        THEOREM ASSUME
            step :: ASSUME x >= 1 PROVE x >= 2,
            x >= 1
          PROVE x >= 2
        PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 1)
    #expect(results[0].isProved)
}

@Test func nestedNewConstantDoesNotLeak() throws {
    // `NEW CONSTANT n` inside a nested ASSUME/PROVE is
    // bound there: the outer goal mentioning `n` reads
    // the outer (here, theorem-introduced) `n`, and the
    // nested assumption alone does not prove `n >= 0`
    // for it.
    let source = counter + """
        THEOREM ASSUME
            NEW CONSTANT n,
            ASSUME NEW CONSTANT n \\in Nat PROVE n >= 0
          PROVE n >= 0
        PROOF OBVIOUS
        THEOREM ASSUME
            ASSUME NEW CONSTANT n \\in Nat PROVE n + 1 >= 1
          PROVE TRUE
        PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(!results[0].isProved)
    #expect(results[1].isProved)
}

@Test func sufficesAssumeProve() throws {
    // The canonical shape: SUFFICES ASSUME Init,
    // [][Next]_x PROVE []Inv, discharged by unfolding
    // Spec; the remaining steps prove []Inv under the
    // assumed Init and Next, which do not leak into a
    // following theorem.
    let source = counter + """
        THEOREM Spec => []Inv
        PROOF
        <1> SUFFICES ASSUME Init, [][Next]_x PROVE []Inv
          PROOF OBVIOUS
        <1>1. Init => Inv
          PROOF OBVIOUS
        <1>2. ASSUME Inv, [Next]_x PROVE Inv'
          PROOF OBVIOUS
        <1> QED
          PROOF BY <1>1, <1>2
        THEOREM []Inv
        PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results[0].isProved)
    #expect(!results[1].isProved)
}

@Test func sufficesAssumeProveMustImplyGoal() throws {
    // SUFFICES ASSUME x >= 1 PROVE x >= 2 does not
    // suffice for x >= 2 outright: the implication
    // obligation ((x >= 1 => x >= 2) => x >= 2) is not
    // discharged, so the theorem stays unproven even
    // though the remaining steps prove the PROVE part
    // under the assumption.
    let source = counter + """
        THEOREM x >= 2
        PROOF
        <1> SUFFICES ASSUME x >= 1 PROVE x >= 2
          PROOF OBVIOUS
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME x >= 1 PROVE x + 1 >= 2
        PROOF
        <1> SUFFICES ASSUME x >= 1 PROVE x + 1 >= 2
          PROOF OBVIOUS
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(!results[0].isProved)
    #expect(results[1].isProved)
}

@Test func sufficesNewConstant() throws {
    let source = counter + """
        THEOREM ASSUME NEW CONSTANT n, n >= 0 PROVE n + 1 >= 1
        PROOF
        <1> SUFFICES ASSUME NEW CONSTANT m, m >= 0
              PROVE m + 1 >= 1
          PROOF OBVIOUS
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 1)
    #expect(results[0].isProved)
}

@Test func byNestedAssumeProveFact() throws {
    // A BY expression fact may itself be an
    // ASSUME/PROVE: it is discharged from the context
    // before it may be assumed, so a false nested fact
    // proves nothing and is named in the reason.
    let source = counter + """
        THEOREM ASSUME x >= 1 PROVE x + 1 >= 2
        PROOF BY ASSUME x >= 1 PROVE x + 1 >= 2
        THEOREM ASSUME x >= 1 PROVE x + 1 >= 2
        PROOF BY ASSUME x >= 1 PROVE x >= 5
        THEOREM ASSUME x >= 1 PROVE x + 1 >= 2
        PROOF BY ASSUME NEW CONSTANT n \\in Nat
                   PROVE n + 1 >= 1
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results[0].isProved)
    #expect(!results[1].isProved)
    #expect(unprovenReasons(results[1]).contains {
        $0.contains("ASSUME x >= 1 PROVE x >= 5")
    })
    #expect(results[2].isProved)
}

@Test func useNestedAssumeProveFact() throws {
    let source = counter + """
        THEOREM ASSUME x >= 1 PROVE x + 1 >= 2
        PROOF
        <1> USE ASSUME x >= 1 PROVE x + 1 >= 2
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 1)
    #expect(results[0].isProved)
}

@Test func universalGoalIntroducesBinder() throws {
    // The quantified form a nested NEW desugars to is
    // discharged by introducing the binder: a fresh
    // name with its domain membership, scoped to the
    // obligation. A binder shadowing a model variable
    // is not introduced (the context's facts about the
    // variable must not leak into the universal), so
    // that goal stays unproven rather than proved
    // from a contradictory context.
    let source = counter + """
        THEOREM \\A n \\in Nat : n + 1 >= 1
        PROOF OBVIOUS
        THEOREM ASSUME x = 0 - 5 PROVE \\A x \\in Nat : x = 0 - 5
        PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results[0].isProved)
    #expect(!results[1].isProved)
}

@Test func assumeProveIsNotAGeneralExpression() throws {
    // SANY fidelity: a definition body is an expression
    // position, and ASSUME/PROVE is not an expression.
    let source = counter + """
        Preserves == ASSUME Inv, [Next]_x PROVE Inv'
        ====
        """
    #expect(throws: TLAError.self) {
        _ = try proveTheoremsTLA(source: source)
    }
}

@Test func nestedNewVariableIsRejected() throws {
    // Only NEW CONSTANT (or bare NEW) desugars to a
    // quantification in nested position; a new variable
    // has no such reading here and is a parse error
    // naming the limitation, never silently assumed.
    let source = counter + """
        THEOREM ASSUME ASSUME NEW VARIABLE y PROVE y >= 0
          PROVE TRUE
        PROOF OBVIOUS
        ====
        """
    #expect(throws: TLAError.self) {
        _ = try proveTheoremsTLA(source: source)
    }
}

@Test func kindWithoutNewInAssumeList() throws {
    // `CONSTANT x \in S` without NEW introduces the
    // same name, as in SANY's corpus.
    let source = counter + """
        THEOREM ASSUME CONSTANT n \\in Nat PROVE n + 1 >= 1
        PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 1)
    #expect(results[0].isProved)
}

@Test func specShapedAntecedentMustBeTheModelSpec() throws {
    // Found while writing the SUFFICES tests: induction
    // and the temporal rules prove over the model's
    // Init/Next, so a spec-shaped antecedent with a
    // different initial predicate or a different boxed
    // action is a different (here, false) theorem and
    // must stay unproven, not proved by induction over
    // the wrong states. A stronger initial predicate
    // that still contains the model's Init conjuncts
    // keeps proving.
    let source = counter + """
        THEOREM (x = 0 - 5 /\\ [][Next]_x) => []Inv
        PROOF OBVIOUS
        THEOREM (x = 0 /\\ x >= 0 /\\ [][Next]_x) => []Inv
        PROOF OBVIOUS
        THEOREM Inv /\\ [x' = 0 - 5]_x => Inv'
        PROOF OBVIOUS
        THEOREM Inv /\\ [Next]_x => Inv'
        PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 4)
    #expect(!results[0].isProved)
    #expect(results[1].isProved)
    #expect(!results[2].isProved)
    #expect(results[3].isProved)
}

@Test func proveNestedAssumeExampleIsProved() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("prove-nested-assume.tla")
    let source = try String(contentsOf: examples, encoding: .utf8)
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 4)
    #expect(results.allSatisfy { $0.isProved })
}
