import Foundation
import Testing
@testable import TLASwift

// Forty-ninth slice: intermediate predicates and variants
// for THEOREM temporal obligations. The WF1/variant chain
// behind `Spec => P ~> Q` searched only its automatic
// candidates: `tla prove --via/--variant` stopped at the
// .cfg PROPERTY path and never reached a theorem, and a
// proof could not name its staging predicate or ranking
// where it stands. Now a `\* @via EXPR` / `\* @variant
// EXPR` annotation in the comment block above a THEOREM
// (or above one proof step) supplies them for that
// obligation, the `variant:`/`via:` arguments of
// `proveTheoremsTLA` (and so the CLI flags) apply to every
// theorem and override annotations, and a structured
// proof may stage through intermediate leads-to steps
// closed by QED transitivity. An annotation may name a
// module operator or a local DEFINE. A wrong intermediate
// or variant proves nothing, and a malformed annotation
// is an unproven obligation with the reason, never a
// silent drop.

private let drainTheorem = """
    ---- MODULE DrainTheorem ----
    EXTENDS Integers
    VARIABLES a, b
    vars == <<a, b>>
    Init == a = 3 /\\ b = 0
    Tick == a + b > 0
            /\\ a' = a - (IF b = 0 THEN 1 ELSE 0)
            /\\ b' = b + (IF b = 0 THEN 2 ELSE -1)
    Next == Tick
    Spec == Init /\\ [][Next]_vars /\\ WF_vars(Tick)
    Inv == a >= 0 /\\ b >= 0
    THEOREM Drained == Spec => <>(a = 0 /\\ b = 0)
    ====
    """

private let drainConfig = """
    SPECIFICATION Spec
    INVARIANT Inv
    """

private let bankTheorem = """
    ---- MODULE BankTheorem ----
    EXTENDS Integers
    VARIABLE balances
    vars == <<balances>>
    Init == balances = [alice |-> 2, bob |-> 1]
    Settle == IF balances.alice > 0
              THEN balances' =
                [balances EXCEPT !.alice = @ - 1, !.bob = @ + 1]
              ELSE balances.bob > 0
                   /\\ balances' =
                     [balances EXCEPT !.bob = @ - 1]
    Next == Settle
    Spec == Init /\\ [][Next]_vars /\\ WF_vars(Settle)
    Inv == balances.alice >= 0 /\\ balances.bob >= 0
    AliceBalance == balances.alice
    BobBalance == balances.bob
    THEOREM Drained ==
      Spec => <>(balances.alice = 0 /\\ balances.bob = 0)
    ====
    """

private let bankConfig = """
    SPECIFICATION Spec
    INVARIANT Inv
    """

@Test func theoremWithoutVariantStaysUnproven() throws {
    // No single variable ranks the drain: a stalls while b
    // drains, b rises on refill, and a + b rises too. The
    // theorem engine has no exhaustion fallback, so the
    // obligation stays unproven without a supplied ranking.
    let results = try proveTheoremsTLA(
        source: drainTheorem, config: drainConfig)
    #expect(results.count == 1)
    #expect(results.first?.isProved == false)
}

@Test func theoremVariantAnnotationProves() throws {
    let source = drainTheorem.replacingOccurrences(
        of: "THEOREM Drained",
        with: "\\* @variant 3 * a + b\nTHEOREM Drained")
    let results = try proveTheoremsTLA(
        source: source, config: drainConfig)
    #expect(results.count == 1)
    #expect(
        results.first?.isProved == true,
        "\(String(describing: results.first?.obligations))")
}

@Test func theoremVariantAnnotationMayNameAnOperator() throws {
    let source = drainTheorem.replacingOccurrences(
        of: "THEOREM Drained",
        with: "Rank == 3 * a + b\n\\* @variant Rank\nTHEOREM Drained")
    let results = try proveTheoremsTLA(
        source: source, config: drainConfig)
    #expect(results.first?.isProved == true)
}

@Test func apiVariantAppliesToTheorem() throws {
    let results = try proveTheoremsTLA(
        source: drainTheorem, config: drainConfig,
        variant: "3 * a + b")
    #expect(results.first?.isProved == true)
}

@Test func theoremAPIVariantRejectsNonIntegerAndUnknownNames() throws {
    #expect(throws: TLAError.self) {
        try proveTheoremsTLA(
            source: drainTheorem, config: drainConfig,
            variant: "a = 0")
    }
    #expect(throws: TLAError.self) {
        try proveTheoremsTLA(
            source: drainTheorem, config: drainConfig,
            variant: "missing + 1")
    }
}

@Test func theoremWithoutViaStaysUnproven() throws {
    // The staging predicate (Alice empty) is over a record
    // field; the automatic candidates cannot spell it.
    let results = try proveTheoremsTLA(
        source: bankTheorem, config: bankConfig)
    #expect(results.count == 1)
    #expect(results.first?.isProved == false)
}

@Test func theoremViaAnnotationProves() throws {
    let source = bankTheorem.replacingOccurrences(
        of: "THEOREM Drained",
        with: "\\* @via balances.alice = 0\nTHEOREM Drained")
    let results = try proveTheoremsTLA(
        source: source, config: bankConfig)
    #expect(results.count == 1)
    #expect(
        results.first?.isProved == true,
        "\(String(describing: results.first?.obligations))")
}

@Test func apiViaAppliesToTheorem() throws {
    let results = try proveTheoremsTLA(
        source: bankTheorem, config: bankConfig,
        via: ["balances.alice = 0"])
    #expect(results.first?.isProved == true)
}

@Test func wrongTheoremViaDoesNotProve() throws {
    // Bob empty first is not a staging predicate: settling
    // refills Bob while Alice still holds funds.
    let source = bankTheorem.replacingOccurrences(
        of: "THEOREM Drained",
        with: "\\* @via balances.bob = 0\nTHEOREM Drained")
    let results = try proveTheoremsTLA(
        source: source, config: bankConfig)
    #expect(results.first?.isProved == false)
}

@Test func apiViaOverridesTheoremAnnotation() throws {
    // The annotation names the wrong staging predicate;
    // the API argument overrides it, as --via overrides
    // @via tags on the source path.
    let source = bankTheorem.replacingOccurrences(
        of: "THEOREM Drained",
        with: "\\* @via balances.bob = 0\nTHEOREM Drained")
    let results = try proveTheoremsTLA(
        source: source, config: bankConfig,
        via: ["balances.alice = 0"])
    #expect(results.first?.isProved == true)
}

@Test func structuredStepsStageThroughIntermediate() throws {
    // The intermediate as proof steps: each leg is its own
    // temporal obligation, and QED closes the theorem by
    // leads-to transitivity over the discharged steps.
    let source = bankTheorem.replacingOccurrences(
        of: """
            THEOREM Drained ==
              Spec => <>(balances.alice = 0 /\\ balances.bob = 0)
            """,
        with: """
            THEOREM Drained ==
              Spec => (Inv ~> (balances.alice = 0 /\\ balances.bob = 0))
            PROOF
            <1>1. Spec => (Inv ~> balances.alice = 0)
            <1>2. Spec => (balances.alice = 0
                            ~> (balances.alice = 0 /\\ balances.bob = 0))
            <1> QED
              PROOF BY <1>1, <1>2
            """)
    let results = try proveTheoremsTLA(
        source: source, config: bankConfig)
    #expect(results.count == 1)
    #expect(
        results.first?.isProved == true,
        "\(String(describing: results.first?.obligations))")
}

@Test func stepAnnotationMayNameALocalDefine() throws {
    // A DEFINE inside the proof names the staging
    // predicate; the annotation above the step that needs
    // it refers to the define, and BY DEF validates the
    // same name.
    let source = bankTheorem.replacingOccurrences(
        of: """
            THEOREM Drained ==
              Spec => <>(balances.alice = 0 /\\ balances.bob = 0)
            """,
        with: """
            THEOREM Drained ==
              Spec => <>(balances.alice = 0 /\\ balances.bob = 0)
            PROOF
            <1>1. DEFINE Stage == balances.alice = 0
            \\* @via Stage
            <1>2. Spec => <>(balances.alice = 0 /\\ balances.bob = 0)
              PROOF BY DEF Stage
            <1> QED
              PROOF BY <1>2
            """)
    let results = try proveTheoremsTLA(
        source: source, config: bankConfig)
    #expect(results.count == 1)
    #expect(
        results.first?.isProved == true,
        "\(String(describing: results.first?.obligations))")
}

@Test func malformedTheoremAnnotationIsUnprovenWithReason() throws {
    let unknown = drainTheorem.replacingOccurrences(
        of: "THEOREM Drained",
        with: "\\* @variant missing + 1\nTHEOREM Drained")
    let unknownResults = try proveTheoremsTLA(
        source: unknown, config: drainConfig)
    #expect(unknownResults.first?.isProved == false)
    let unknownReason = unknownResults.first?.obligations
        .compactMap { obligation -> String? in
            if case .unproven(let reason) = obligation.status {
                return reason
            }
            return nil
        }.joined(separator: " ") ?? ""
    #expect(unknownReason.contains("@variant"))

    let nonBoolean = bankTheorem.replacingOccurrences(
        of: "THEOREM Drained",
        with: "\\* @via balances.alice\nTHEOREM Drained")
    let nonBooleanResults = try proveTheoremsTLA(
        source: nonBoolean, config: bankConfig)
    #expect(nonBooleanResults.first?.isProved == false)
    let viaReason = nonBooleanResults.first?.obligations
        .compactMap { obligation -> String? in
            if case .unproven(let reason) = obligation.status {
                return reason
            }
            return nil
        }.joined(separator: " ") ?? ""
    #expect(viaReason.contains("@via"))
}

@Test func theoremTemporalExamplesProve() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
    for name in ["prove-theorem-variant", "prove-theorem-via"] {
        let source = try String(
            contentsOf: examples
                .appendingPathComponent("\(name).tla"),
            encoding: .utf8)
        let config = try String(
            contentsOf: examples
                .appendingPathComponent("\(name).cfg"),
            encoding: .utf8)
        let results = try proveTheoremsTLA(
            source: source, config: config)
        #expect(results.count == 1)
        for result in results {
            #expect(
                result.isProved,
                "\(name) \(result.name): \(result.obligations)")
        }
    }
}
