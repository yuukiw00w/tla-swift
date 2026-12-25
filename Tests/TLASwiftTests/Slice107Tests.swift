import Foundation
import Testing
@testable import TLASwift

// Slice 107: TLAPM residuals. `BY ONLY` and `USE ONLY`
// actually restrict the context to the cited facts and
// definitions (the ONLY flag was parsed and ignored, and
// definitions were usable by default even where the
// script asked for ONLY). A bare `BY PTL` closing a
// liveness goal from discharged leads-to steps in
// context is discharged by the built-in temporal rules;
// the other unavailable backends (Zenon/Isabelle/LS4)
// stay unproven with the built-in attempt's reason
// appended, never proved by substitution.

private func reasons(
    _ result: TheoremProofResult
) -> [String] {
    result.obligations.compactMap {
        if case .unproven(let reason) = $0.status {
            return reason
        }
        return nil
    }
}

@Test func byOnlyRestrictsContextFacts() throws {
    // The cited fact x >= 0 is discharged from the
    // context (x >= 5), but the goal may use only the
    // cited fact, which does not imply x >= 3. Without
    // ONLY the same citation proves, because the
    // context fact stays available.
    let source = """
        ---- MODULE ByOnlyFacts ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x
        THEOREM ASSUME x >= 5 PROVE x >= 3
        PROOF BY ONLY x >= 0
        THEOREM ASSUME x >= 5 PROVE x >= 3
        PROOF BY x >= 0
        THEOREM ASSUME x >= 5 PROVE x >= 3
        PROOF BY ONLY x >= 5
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(!results[0].isProved, "gave \\(results[0])")
    #expect(reasons(results[0]).contains {
        $0.contains("BY ONLY")
    }, "gave \\(reasons(results[0]))")
    #expect(results[1].isProved, "gave \\(results[1])")
    #expect(results[2].isProved, "gave \\(results[2])")
}

@Test func byOnlyFoldsUncitedDefinitions() throws {
    // Under BY ONLY a definition unfolds only when cited
    // in the DEF list (or by name); otherwise it stays
    // folded, as in TLAPM, even though definitions start
    // usable in an ordinary BY.
    let source = """
        ---- MODULE ByOnlyDefs ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x
        Inv == x >= 0
        THEOREM ASSUME x >= 5 PROVE Inv
        PROOF BY ONLY x >= 5
        THEOREM ASSUME x >= 5 PROVE Inv
        PROOF BY ONLY x >= 5 DEF Inv
        THEOREM ASSUME x >= 5 PROVE Inv
        PROOF BY x >= 5
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(!results[0].isProved, "gave \\(results[0])")
    #expect(reasons(results[0]).contains {
        $0.contains("Inv")
    }, "gave \\(reasons(results[0]))")
    #expect(results[1].isProved, "gave \\(results[1])")
    #expect(results[2].isProved, "gave \\(results[2])")
}

@Test func byOnlyStepCitation() throws {
    // A QED citing only the weaker step cannot borrow
    // the stronger step from the context.
    let source = """
        ---- MODULE ByOnlySteps ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x
        THEOREM ASSUME x >= 5 PROVE x >= 3
        PROOF
          <1>1. x >= 5
            PROOF OBVIOUS
          <1>2. x >= 0
            PROOF BY <1>1
          <1> QED
            PROOF BY ONLY <1>2
        THEOREM ASSUME x >= 5 PROVE x >= 3
        PROOF
          <1>1. x >= 5
            PROOF OBVIOUS
          <1> QED
            PROOF BY ONLY <1>1
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(!results[0].isProved, "gave \\(results[0])")
    #expect(results[1].isProved, "gave \\(results[1])")
}

@Test func useOnlyResetsContext() throws {
    // USE ONLY replaces the context with the cited facts
    // and definitions for the rest of the sequence: the
    // assumed x >= 5 is gone, so x >= 3 no longer
    // follows from the cited x >= 0 alone. Citing the
    // assumption itself keeps it.
    let source = """
        ---- MODULE UseOnly ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x
        THEOREM ASSUME x >= 5 PROVE x >= 3
        PROOF
          <1> USE ONLY x >= 0
          <1> QED
            PROOF OBVIOUS
        THEOREM ASSUME x >= 5 PROVE x >= 3
        PROOF
          <1> USE ONLY x >= 5
          <1> QED
            PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(!results[0].isProved, "gave \\(results[0])")
    #expect(results[1].isProved, "gave \\(results[1])")
}

@Test func byPtlClosesFromContextSteps() throws {
    // A liveness script staging through intermediate
    // leads-to steps and closing with a bare BY PTL:
    // the discharged legs in context close the goal by
    // transitivity under the built-in temporal rules.
    // Without the legs, BY PTL alone stays unproven and
    // says why.
    let source = """
        ---- MODULE PtlScript ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Inc == x < 2 /\\ x' = x + 1
        Next == Inc \\/ (x = 2 /\\ x' = x)
        vars == <<x>>
        Spec == Init /\\ [][Next]_vars /\\ WF_vars(Inc)
        THEOREM Spec => <>(x = 2)
        PROOF
          <1>1. Spec => (x = 0) ~> (x = 1)
            PROOF OBVIOUS
          <1>2. Spec => (x = 1) ~> (x = 2)
            PROOF OBVIOUS
          <1> QED
            PROOF BY PTL
        THEOREM Spec => <>(x = 2)
        PROOF BY PTL
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results[0].isProved, "gave \\(results[0])")
    // The second theorem may also prove by the temporal
    // engine directly; if it does not, the reason must
    // name PTL rather than silently substituting.
    if !results[1].isProved {
        #expect(reasons(results[1]).contains {
            $0.contains("PTL")
        }, "gave \\(reasons(results[1]))")
    }
}

@Test func unavailableBackendReasonNamesBuiltInAttempt(
) throws {
    // BY Zenon beside a cited fact that does not close
    // the goal: unproven, naming the unavailable
    // backend and the built-in attempt's own reason.
    let source = """
        ---- MODULE BackendReason ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x
        THEOREM ASSUME x >= 2 PROVE x * x * x >= 8
        PROOF BY Zenon, x >= 2
        THEOREM ASSUME x >= 2 PROVE x * x * x >= 8
        PROOF BY Isa("blast"), x >= 2
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results.allSatisfy { !$0.isProved })
    #expect(reasons(results[0]).contains {
        $0.contains("Zenon") && $0.contains("built-in")
    }, "gave \\(reasons(results[0]))")
    #expect(reasons(results[1]).contains {
        $0.contains("Isa") && $0.contains("built-in")
    }, "gave \\(reasons(results[1]))")
}

@Test func byOnlyQedWithDefList() throws {
    // The TLAPM-shaped QED: only the two discharged
    // steps and the cited definitions close
    // Spec => []Inv. Dropping Init/Next from the DEF
    // list leaves the antecedent folded, so the same
    // script stays unproven naming ONLY.
    let head = """
        ---- MODULE ByOnlyQed ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        Inv == x >= 0
        THEOREM Spec => []Inv
        PROOF
          <1>1. Init => Inv
            BY DEF Init, Inv
          <1>2. Inv /\\ Next => Inv'
            BY DEF Next, Inv
        """
    let cited = try proveTheoremsTLA(source: head + """
          <1> QED BY ONLY <1>1, <1>2 DEF Spec, Inv, Init, Next
        ====
        """)
    #expect(cited.allSatisfy { $0.isProved },
            "gave \\(cited)")
    let folded = try proveTheoremsTLA(source: head + """
          <1> QED BY ONLY <1>1, <1>2 DEF Spec, Inv
        ====
        """)
    #expect(!folded[0].isProved, "gave \\(folded)")
    #expect(reasons(folded[0]).contains {
        $0.contains("ONLY")
    }, "gave \\(reasons(folded[0]))")
}
