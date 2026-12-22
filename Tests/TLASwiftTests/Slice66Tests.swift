import Foundation
import Testing
@testable import TLASwift

// Sixty-sixth slice: USE/HIDE proof steps. A USE step
// adds facts and definitions to the context for the rest
// of the proof sequence; a HIDE step removes them, which
// only narrows the search -- a narrowed obligation that
// is not discharged is unproven, never refuted, and an
// explicit BY citation still brings a hidden fact or
// definition back for that leaf. An expression fact in
// USE is discharged from the context before it may be
// assumed, exactly as a BY expression fact is; a named
// fact must already be proved. Definitions start usable
// (this prover unfolds operators by default, unlike
// TLAPM), so USE DEF is what undoes a HIDE DEF.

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
    ---- MODULE FairJobUseHide ----
    EXTENDS Integers
    VARIABLE state
    Init == state = "running"
    Finish == state = "running" /\\ state' = "done"
    Next == Finish
    Spec == Init /\\ [][Next]_state
    FairSpec == Spec /\\ WF_state(Finish)
    LEMMA Finishes == FairSpec => <>(state = "done")
    PROOF OBVIOUS

    """

@Test func useTheoremFactForSubsequentSteps() throws {
    // The lemma is not in context until USE brings it in;
    // then modus ponens with the assumed FairSpec closes
    // the QED goal. Without USE the same goal is
    // unproven (the sixty-fifth slice's shape).
    let source = fairJob + """
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF
        <1> USE Finishes
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results[0].isProved)
    #expect(results[1].isProved)
    #expect(!results[2].isProved)
}

@Test func useHideStepFormsParse() throws {
    // Named, anonymous-dot, and wildcard USE/HIDE steps
    // are all the same step form.
    let source = fairJob + """
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF
        <1>1. USE Finishes
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF
        <1>. USE Finishes
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF
        <*> USE Finishes
        <*> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 4)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func useExpressionFactMustBeProvedFirst() throws {
    // USE FALSE assumes nothing: the fact is refuted, so
    // the USE obligation is unproven naming it, and the
    // theorem with it. Chained expression facts that do
    // discharge are added in order.
    let source = """
        ---- MODULE UseExpr ----
        EXTENDS Integers
        THEOREM TRUE
        PROOF
        <1> USE FALSE
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT n, n >= 0
                PROVE n + 2 >= 2
        PROOF
        <1> USE n + 1 >= 1, n + 2 >= 2
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT n, n >= 0
                PROVE n >= 1
        PROOF
        <1> USE n >= 1
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(!results[0].isProved)
    #expect(unprovenReasons(results[0]).contains {
        $0.contains("USE FALSE")
    })
    #expect(results[1].isProved)
    #expect(!results[2].isProved)
    #expect(unprovenReasons(results[2]).contains {
        $0.contains("USE n >= 1")
    })
}

@Test func hideStepFactNarrowsAndUseOrByRestores() throws {
    // A discharged step fact is in context for QED until
    // HIDE removes it; USE brings it back, and an
    // explicit BY citation brings it back for that leaf
    // alone.
    let source = fairJob + """
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF
        <1>1. FairSpec => <>(state = "done")
          PROOF OBVIOUS
        <1> HIDE <1>1
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF
        <1>1. FairSpec => <>(state = "done")
          PROOF OBVIOUS
        <1> HIDE <1>1
        <1> USE <1>1
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF
        <1>1. FairSpec => <>(state = "done")
          PROOF OBVIOUS
        <1> HIDE <1>1
        <1> QED
          PROOF BY <1>1
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 4)
    #expect(!results[1].isProved)
    #expect(!results[1].isRefuted)
    #expect(results[2].isProved)
    #expect(results[3].isProved)
}

@Test func hideDefinitionNarrowsAndUseDefRestores() throws {
    // HIDE DEF folds the definition: the goal is then an
    // opaque proposition the assumption does not close,
    // reported unproven (not refuted) naming the hidden
    // definition. USE DEF and BY DEF each unfold it
    // again, and an exact fact match still closes a
    // hidden-definition goal.
    let source = """
        ---- MODULE HideDef ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        Inv == x >= 0
        NonNeg(a) == a >= 0
        THEOREM ASSUME x >= 0 PROVE Inv
        PROOF
        <1> HIDE DEF Inv
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME x >= 0 PROVE Inv
        PROOF
        <1> HIDE DEF Inv
        <1> USE DEF Inv
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME x >= 0 PROVE Inv
        PROOF
        <1> HIDE DEF Inv
        <1> QED
          PROOF BY DEF Inv
        THEOREM ASSUME Inv PROVE Inv
        PROOF
        <1> HIDE DEF Inv
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME x >= 0 PROVE NonNeg(x)
        PROOF
        <1> HIDE DEF NonNeg
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME x >= 0 PROVE NonNeg(x)
        PROOF
        <1> HIDE DEF NonNeg
        <1> USE DEF NonNeg
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 6)
    #expect(!results[0].isProved)
    #expect(!results[0].isRefuted)
    #expect(unprovenReasons(results[0]).contains {
        $0.contains("Inv") && $0.contains("hidden")
    })
    #expect(results[1].isProved)
    #expect(results[2].isProved)
    #expect(results[3].isProved)
    #expect(!results[4].isProved)
    #expect(!results[4].isRefuted)
    #expect(results[5].isProved)
}

@Test func hideLocalDefineNarrows() throws {
    // A local DEFINE is a definition like any other:
    // hidden, it does not unfold into the step goal.
    let source = """
        ---- MODULE HideLocal ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        THEOREM ASSUME x >= 0 PROVE x >= 0
        PROOF
        <1>1. DEFINE P == x >= 0
        <1>2. P
          PROOF OBVIOUS
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME x >= 0 PROVE x >= 0
        PROOF
        <1>1. DEFINE P == x >= 0
        <1> HIDE DEF P
        <1>2. P
          PROOF OBVIOUS
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results[0].isProved)
    #expect(!results[1].isProved)
    #expect(!results[1].isRefuted)
}

@Test func hideAssumptionNarrowsToUnprovenNotRefuted() throws {
    // Hiding the assumption the goal rests on makes the
    // narrowed obligation unprovable; it does not refute
    // the theorem.
    let source = """
        ---- MODULE HideAssume ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n, n >= 0 PROVE n >= 0
        PROOF
        <1> HIDE n >= 0
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(!result.isRefuted)
    #expect(unprovenReasons(result).contains {
        $0.contains("hidden")
    })
}

@Test func unknownUseHideItemsStayUnproven() throws {
    // Unknown facts, definitions, and steps, an
    // undischarged step, a backend name, and a HIDE of a
    // fact that is not in context are each unproven
    // obligations naming the item, never silent no-ops.
    let source = fairJob + """
        THEOREM TRUE
        PROOF
        <1> USE Nope
        <1> QED
          PROOF OBVIOUS
        THEOREM TRUE
        PROOF
        <1> HIDE Nope
        <1> QED
          PROOF OBVIOUS
        THEOREM TRUE
        PROOF
        <1> USE DEF Nope
        <1> QED
          PROOF OBVIOUS
        THEOREM TRUE
        PROOF
        <1> HIDE DEF Nope
        <1> QED
          PROOF OBVIOUS
        THEOREM TRUE
        PROOF
        <1> USE <1>9
        <1> QED
          PROOF OBVIOUS
        THEOREM TRUE
        PROOF
        <1> HIDE <1>9
        <1> QED
          PROOF OBVIOUS
        THEOREM TRUE
        PROOF
        <1> USE Zenon
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT n PROVE TRUE
        PROOF
        <1> HIDE n >= 0
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 9)
    #expect(results[0].isProved)
    for result in results.dropFirst() {
        #expect(!result.isProved)
    }
    let reasons = results.dropFirst().flatMap(unprovenReasons)
    #expect(reasons.contains { $0.contains("USE Nope") })
    #expect(reasons.contains { $0.contains("HIDE Nope") })
    #expect(reasons.contains { $0.contains("USE DEF Nope") })
    #expect(reasons.contains { $0.contains("HIDE DEF Nope") })
    #expect(reasons.contains { $0.contains("USE <1>9") })
    #expect(reasons.contains { $0.contains("HIDE <1>9") })
    #expect(reasons.contains { $0.contains("Zenon") })
    #expect(reasons.contains { $0.contains("HIDE n >= 0") })
}

@Test func useUndischargedStepStaysUnproven() throws {
    let source = """
        ---- MODULE UseUndischarged ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n PROVE TRUE
        PROOF
        <1>1. n >= 0
          PROOF OBVIOUS
        <1> USE <1>1
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(unprovenReasons(result).contains {
        $0.contains("USE <1>1")
    })
}

@Test func useHideScopeIsTheProofSequence() throws {
    // An outer USE is visible inside a step's nested
    // proof; a HIDE or USE inside that nested proof does
    // not leak back to the outer sequence.
    let source = fairJob + """
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF
        <1> USE Finishes
        <1>1. TRUE
          PROOF
          <2> HIDE Finishes
          <2> QED
            PROOF OBVIOUS
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF
        <1>1. TRUE
          PROOF
          <2> USE Finishes
          <2> QED
            PROOF OBVIOUS
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results[1].isProved)
    #expect(!results[2].isProved)
}

@Test func useDefInSameStepUnfoldsForItsFacts() throws {
    // The DEF part of a USE step takes effect before its
    // expression facts are discharged, so the fact can be
    // proved by unfolding the definition it names.
    let source = """
        ---- MODULE UseDefFact ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        Inv == x >= 0
        THEOREM ASSUME x >= 0 PROVE Inv
        PROOF
        <1> HIDE DEF Inv
        <1> USE (Inv) DEF Inv
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.first?.isProved == true)
}

@Test func useHideStepsTakeNoProof() throws {
    let source = fairJob + """
        THEOREM ASSUME FairSpec PROVE <>(state = "done")
        PROOF
        <1>1. USE Finishes
          PROOF OBVIOUS
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(!results[1].isProved)
    #expect(unprovenReasons(results[1]).contains {
        $0.contains("USE") && $0.contains("no proof")
    })
}

@Test func assumeProveFactsKeepTheirAssumptions() throws {
    // A proved ASSUME/PROVE lemma or step establishes the
    // implication, not the bare goal: citing it where
    // the assumption does not hold proves nothing, and
    // citing it where it does hold closes by modus
    // ponens. (Before this slice the bare goal was
    // stored, which proved the first theorem below.)
    let source = """
        ---- MODULE AssumeProveFact ----
        EXTENDS Integers
        LEMMA PlusOne == ASSUME NEW CONSTANT n, n >= 0
                         PROVE n + 1 >= 1
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT n PROVE n + 1 >= 1
        PROOF BY PlusOne
        THEOREM ASSUME NEW CONSTANT n, n >= 0
                PROVE n + 1 >= 1
        PROOF
        <1> USE PlusOne
        <1> QED
          PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT n PROVE n + 1 >= 1
        PROOF
        <1>1. ASSUME n >= 0 PROVE n + 1 >= 1
          PROOF OBVIOUS
        <1> QED
          PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 4)
    #expect(results[0].isProved)
    #expect(!results[1].isProved)
    #expect(results[2].isProved)
    #expect(!results[3].isProved)
}

@Test func proveUseHideExampleIsProved() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("prove-use-hide.tla")
    let source = try String(contentsOf: examples, encoding: .utf8)
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 5)
    #expect(results.allSatisfy { $0.isProved })
}
