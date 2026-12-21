import Foundation
import Testing
@testable import TLASwift

/// Slice 38: the liveness differential models in Conformance/liveness/
/// (plus the temporal Examples) were checked against the real TLC on
/// the generated TLA+ — 46/46 verdict categories agree in default and
/// deadlock modes (Conformance/verify_liveness_with_tlc.py). These
/// tests pin our side of that comparison so the models cannot drift
/// from the recorded TLC verdicts.
private func modelSource(_ relativePath: String) throws -> String {
    let root = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
    return try String(
        contentsOf: root.appendingPathComponent(relativePath),
        encoding: .utf8
    )
}

private enum Verdict: Equatable {
    case ok, invariant, temporal, deadlock, other
}

private func verdict(of result: CheckResult) -> Verdict {
    switch result {
    case .noViolationExhausted: return .ok
    case .violated: return .invariant
    case .temporalViolated: return .temporal
    case .deadlocked: return .deadlock
    default: return .other
    }
}

/// (model, default verdict, deadlock-mode verdict) as agreed with TLC.
private let livenessVerdicts: [(String, Verdict, Verdict)] = [
    ("Conformance/liveness/always-eventually-unfair.swift", .temporal, .temporal),
    ("Conformance/liveness/always-eventually-wf.swift", .ok, .ok),
    ("Conformance/liveness/arg-fairness-amount.swift", .ok, .deadlock),
    ("Conformance/liveness/arg-fairness-both.swift", .ok, .ok),
    ("Conformance/liveness/eventually-always-flap.swift", .temporal, .temporal),
    ("Conformance/liveness/eventually-always-settle.swift", .ok, .deadlock),
    ("Conformance/liveness/eventually-unfair.swift", .temporal, .deadlock),
    ("Conformance/liveness/eventually-wf-vacuous.swift", .temporal, .temporal),
    ("Conformance/liveness/eventually-wf.swift", .ok, .deadlock),
    ("Conformance/liveness/invariant-and-temporal.swift", .invariant, .invariant),
    ("Conformance/liveness/leads-to-fair.swift", .ok, .deadlock),
    ("Conformance/liveness/leads-to-revoked.swift", .temporal, .deadlock),
    ("Conformance/liveness/leads-to-unfair.swift", .temporal, .deadlock),
    ("Conformance/liveness/leads-to-vacuous.swift", .ok, .ok),
    ("Conformance/liveness/sf-needed.swift", .ok, .ok),
    ("Conformance/liveness/terminal-stutter.swift", .ok, .deadlock),
    ("Conformance/liveness/two-phase-liveness.swift", .ok, .deadlock),
    ("Conformance/liveness/wf-not-enough.swift", .temporal, .temporal),
    ("Examples/job.swift", .temporal, .deadlock),
    ("Examples/job-fair.swift", .ok, .deadlock),
    ("Examples/flap.swift", .temporal, .temporal),
    ("Examples/flap-strong-fair.swift", .ok, .ok),
    ("Examples/signal.swift", .temporal, .temporal),
]

@Test func livenessModelsMatchRecordedTLCVerdicts() throws {
    for (path, expectedDefault, expectedDeadlock) in livenessVerdicts {
        let source = try modelSource(path)
        let name = "Liveness"
        let plain = try check(source: source, moduleName: name, maxStates: 1000)
        #expect(verdict(of: plain) == expectedDefault, "\(path) default")
        let deadlock = try check(
            source: source, moduleName: name, maxStates: 1000,
            checkDeadlock: true
        )
        #expect(verdict(of: deadlock) == expectedDeadlock, "\(path) deadlock")
    }
}

@Test func eventuallyAlwaysPredicateIsNotAnInvariant() throws {
    // Regression for the cfg-derivation defect the differential run
    // found: <>[]P's predicate P was classified as an invariant, so
    // TLC reported an invariant violation where the temporal
    // property holds. Our checker side: P false initially, true
    // forever after the fair settle, must exhaust cleanly.
    let source = try modelSource(
        "Conformance/liveness/eventually-always-settle.swift")
    let tla = try compile(source: source, moduleName: "Settle")
    #expect(tla.contains("staysSettledProperty == <>[]staysSettled"))
    let result = try check(source: source, moduleName: "Settle", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 2))
}
