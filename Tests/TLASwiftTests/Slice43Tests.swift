import Foundation
import Testing
@testable import TLASwift

// Forty-third slice: THEOREM/PROOF proof syntax. The parser
// accepts theorems (THEOREM/LEMMA/PROPOSITION/COROLLARY) with
// structured proofs, and `proveTheoremsTLA` decomposes each
// proof into obligations discharged by the existing prover
// (induction for `Spec => []Inv`, linear implication for state
// predicates). OMITTED is reported unproven, never proved.

private let counterProof = """
    ---- MODULE CounterProof ----
    EXTENDS Integers
    VARIABLE x
    Init == x = 0
    Next == x' = x + 1
    Spec == Init /\\ [][Next]_x
    Inv == x >= 0
    THEOREM InvariantHolds == Spec => []Inv
    PROOF
    <1>1. Init => Inv
      PROOF BY DEF Init, Inv
    <1>2. Inv /\\ [Next]_x => Inv'
      PROOF BY DEF Next, Inv
    <1> QED
      PROOF BY <1>1, <1>2
    ====
    """

@Test func structuredInvariantProofIsDischarged() throws {
    let results = try proveTheoremsTLA(source: counterProof)
    #expect(results.count == 1)
    let result = try #require(results.first)
    #expect(result.name == "InvariantHolds")
    #expect(result.isProved)
    #expect(result.obligations.count == 3)
    #expect(result.obligations.allSatisfy { $0.status == .proved })
}

@Test func theoremWithoutProofIsAttemptedByInduction() throws {
    let source = """
        ---- MODULE CounterBare ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        Inv == x >= 0
        THEOREM Spec => []Inv
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 1)
    #expect(results.first?.isProved == true)
}

@Test func obviousAndAssumeProveArithmetic() throws {
    let source = """
        ---- MODULE Arithmetic ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n, n >= 0
                PROVE n + 1 >= 1
        PROOF OBVIOUS
        LEMMA Small == 2 + 3 = 5
        PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func omittedStepStaysUnproven() throws {
    let source = """
        ---- MODULE Omitted ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        Inv == x >= 0
        THEOREM Spec => []Inv
        PROOF
        <1>1. Init => Inv
          PROOF OMITTED
        <1>2. Inv /\\ [Next]_x => Inv'
          PROOF BY DEF Next, Inv
        <1> QED
          PROOF BY <1>1, <1>2
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    let result = try #require(results.first)
    #expect(!result.isProved)
    let unproven = result.obligations.filter {
        if case .unproven = $0.status { return true }
        return false
    }
    #expect(unproven.count == 2)
    #expect(unproven.contains {
        if case .unproven(let reason) = $0.status {
            return reason.contains("OMITTED")
        }
        return false
    })
}

@Test func livenessTheoremIsAnUnprovenObligation() throws {
    let source = """
        ---- MODULE Liveness ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        THEOREM Spec => <>(x = 3)
        PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(result.obligations.count == 1)
    if case .unproven(let reason) = result.obligations[0].status {
        #expect(reason.contains("temporal"))
    } else {
        Issue.record("expected unproven, got \(result.obligations)")
    }
}

@Test func falseInvariantTheoremIsRefuted() throws {
    let source = """
        ---- MODULE FalseInv ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        Inv == x <= 3
        THEOREM Spec => []Inv
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(result.obligations.contains {
        if case .refuted = $0.status { return true }
        return false
    })
}

@Test func nestedStepsAndSuffices() throws {
    let source = """
        ---- MODULE Nested ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 2
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        Inv == x >= 2
        THEOREM Spec => []Inv
        PROOF
        <1>1. SUFFICES (Init => Inv) /\\ (Inv /\\ [Next]_x => Inv')
          PROOF OBVIOUS
        <1>2. Init => Inv
          PROOF
          <2>1. x = 2 => x >= 2
            PROOF OBVIOUS
          <2> QED
            PROOF BY <2>1 DEF Init, Inv
        <1>3. Inv /\\ [Next]_x => Inv'
          PROOF BY DEF Next, Inv
        <1> QED
          PROOF BY <1>1, <1>2, <1>3
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    let result = try #require(results.first)
    #expect(result.isProved)
}

@Test func checkerIgnoresTheorems() throws {
    // TLC ignores THEOREM/PROOF when checking; the checker path
    // must accept the module and check the spec as before.
    let result = try checkTLA(
        source: counterProof, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
    guard case .noViolationWithinBound = result else {
        Issue.record("expected no violation, got \(result)")
        return
    }
}

@Test func proofSyntaxErrorsAreParseErrors() {
    let missingPeriod = """
        ---- MODULE Bad ----
        EXTENDS Integers
        VARIABLE x
        THEOREM x >= 0
        PROOF
        <1>1 x >= 0
        <1> QED
        ====
        """
    #expect(throws: TLAError.self) {
        try proveTheoremsTLA(source: missingPeriod)
    }
    let duplicateLabel = """
        ---- MODULE Bad ----
        EXTENDS Integers
        VARIABLE x
        THEOREM x >= 0
        PROOF
        <1>1. x >= 0
          PROOF OBVIOUS
        <1>1. x >= 0
          PROOF OBVIOUS
        <1> QED
        ====
        """
    #expect(throws: TLAError.self) {
        try proveTheoremsTLA(source: duplicateLabel)
    }
    let emptyBy = """
        ---- MODULE Bad ----
        EXTENDS Integers
        THEOREM TRUE
        PROOF BY
        ====
        """
    #expect(throws: TLAError.self) {
        try proveTheoremsTLA(source: emptyBy)
    }
    let strayProof = """
        ---- MODULE Bad ----
        EXTENDS Integers
        PROOF OBVIOUS
        ====
        """
    #expect(throws: TLAError.self) {
        try proveTheoremsTLA(source: strayProof)
    }
}

@Test func proveTheoremExampleIsProved() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("prove-theorem.tla")
    let source = try String(contentsOf: examples, encoding: .utf8)
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 1)
    #expect(results.first?.isProved == true)
}
