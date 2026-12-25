import Foundation
import Testing
@testable import TLASwift

// Slice 124: LS4 / PTL are external proof backends, under
// the same soundness contract as Isabelle/Zenon. In TLAPM
// both names request the LS4 propositional-temporal-logic
// decision procedure. The temporal obligation (context
// facts, cited facts, goal) is translated to LS4's TRP
// clause form -- the negated obligation in separated
// normal form over atoms for the state predicates -- and
// handed to the external process in a file; only its
// UNSAT response proves, while SAT (a model of the
// negated obligation), absence, timeout, and an
// untranslatable goal stay unproven with the reason
// named. A bare `BY LS4` asks that backend alone; beside
// cited facts, and for `BY PTL`, the built-in prover
// remains the fallback. No backend is bundled:
// $TLA_LS4 or PATH discovery, or the explicit options,
// locate one.

private func fakeLS4(body: String) throws -> String {
    let directory = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-ls4-tests-\(UUID().uuidString)")
    try FileManager.default.createDirectory(
        at: directory, withIntermediateDirectories: true)
    let script = directory.appendingPathComponent("ls4")
    try ("#!/bin/sh\n" + body + "\n")
        .write(to: script, atomically: true, encoding: .utf8)
    try FileManager.default.setAttributes(
        [.posixPermissions: 0o755], ofItemAtPath: script.path)
    return script.path
}

private func ls4Reasons(
    _ result: TheoremProofResult
) -> [String] {
    result.obligations.compactMap {
        if case .unproven(let reason) = $0.status {
            return reason
        }
        return nil
    }
}

private let fairnessByLS4 = """
    ---- MODULE FairnessLS4 ----
    EXTENDS Integers
    VARIABLE x
    Init == x = 0
    Next == x' = x + 1
    vars == <<x>>
    Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
    THEOREM ASSUME []ENABLED <<Next>>_vars
            PROVE Spec => []<><<Next>>_vars
    PROOF BY LS4 DEF Spec
    ====
    """

private func inductionQED(_ backend: String) -> String {
    """
    ---- MODULE Induction\(backend) ----
    EXTENDS Integers
    VARIABLE x
    Init == x = 0
    Next == x' = x + 1
    vars == <<x>>
    Spec == Init /\\ [][Next]_vars
    Inv == x \\in Nat
    THEOREM Spec => []Inv
    PROOF
      <1>1. Init => Inv
        PROOF BY DEF Init, Inv
      <1>2. Inv /\\ [Next]_vars => Inv'
        PROOF BY DEF Inv, Next, vars
      <1>. QED
        PROOF BY <1>1, <1>2, \(backend) DEF Spec
    ====
    """
}

@Test func ls4UnsatDischargesBareObligation() throws {
    let capture = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-ls4-capture-\(UUID().uuidString).trp").path
    let ls4 = try fakeLS4(
        body: "cat \"$1\" > '\(capture)'\n"
            + "echo 'UNSAT: repetition detected!'")
    let results = try proveTheoremsTLA(
        source: fairnessByLS4,
        ls4: LS4BackendOptions(executablePath: ls4))
    #expect(results.first?.isProved == true,
            "gave \(String(describing: results.first))")
    let problem = try String(
        contentsOfFile: capture, encoding: .utf8)
    // LS4's TRP clause form: a conjunction of initial,
    // universal, step, and eventuality clauses, closed
    // by a dot.
    #expect(problem.hasPrefix("and(["))
    #expect(problem.contains("always(or(["))
    #expect(problem.contains("sometime("))
    #expect(problem.contains("next("))
    #expect(problem.hasSuffix("]).\n"))
}

@Test func ptlBesideStepsAttemptsLS4() throws {
    let capture = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-ptl-capture-\(UUID().uuidString).trp").path
    let ls4 = try fakeLS4(
        body: "cat \"$1\" > '\(capture)'\n"
            + "echo 'UNSAT: repetition detected!'")
    let results = try proveTheoremsTLA(
        source: inductionQED("PTL"),
        ls4: LS4BackendOptions(executablePath: ls4))
    #expect(results.first?.isProved == true,
            "gave \(String(describing: results.first))")
    let problem = try String(
        contentsOfFile: capture, encoding: .utf8)
    #expect(problem.hasPrefix("and(["))
    // The negated []Inv contributes an eventuality
    // clause; the cited steps are always-lifted.
    #expect(problem.contains("sometime(not("))
}

@Test func ls4SatStaysUnprovenWithReason() throws {
    let ls4 = try fakeLS4(
        body: "echo 'SAT: model found'")
    let results = try proveTheoremsTLA(
        source: fairnessByLS4,
        ls4: LS4BackendOptions(executablePath: ls4))
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(ls4Reasons(result).contains {
        $0.contains("LS4") && $0.contains("satisfiable")
    }, "gave \(ls4Reasons(result))")
}

@Test func bareLS4MissingStaysUnproven() throws {
    // A bare BY LS4 asks that backend alone: even a goal
    // the built-in prover discharges by induction stays
    // unproven when no ls4 executable is found, naming
    // the absence rather than substituting silently.
    let source = """
        ---- MODULE BareLS4Missing ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        vars == <<x>>
        Spec == Init /\\ [][Next]_vars
        Inv == x \\in Nat
        THEOREM Spec => []Inv
        PROOF BY LS4 DEF Spec, Inv
        ====
        """
    let results = try proveTheoremsTLA(
        source: source,
        ls4: LS4BackendOptions(
            executablePath: "/nonexistent/ls4"))
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(ls4Reasons(result).contains {
        $0.contains("LS4") && $0.contains("not found")
    }, "gave \(ls4Reasons(result))")
}

@Test func ls4TimeoutStaysUnproven() throws {
    let ls4 = try fakeLS4(
        body: "sleep 5\necho 'UNSAT: repetition detected!'")
    let results = try proveTheoremsTLA(
        source: fairnessByLS4,
        ls4: LS4BackendOptions(
            executablePath: ls4, timeoutSeconds: 0.2))
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(ls4Reasons(result).contains {
        $0.contains("LS4") && $0.contains("timed out")
    }, "gave \(ls4Reasons(result))")
}

@Test func ls4BesideFactsStillFallsBackToBuiltIn() throws {
    // Beside cited facts the built-in prover still
    // attempts the obligation when LS4 cannot discharge
    // it (the slice-107 contract), and here it closes
    // the induction QED from the cited steps.
    let results = try proveTheoremsTLA(
        source: inductionQED("LS4"),
        ls4: LS4BackendOptions(
            executablePath: "/nonexistent/ls4"))
    #expect(results.first?.isProved == true,
            "gave \(String(describing: results.first))")
}

@Test func ls4DiscoveryPrefersEnvironmentOverride() {
    let ls4 = LS4BackendOptions.discoverExecutable(
        environment: [
            "TLA_LS4": "/opt/provers/ls4",
            "PATH": "/usr/bin",
        ],
        isExecutable: { $0 == "/opt/provers/ls4" })
    #expect(ls4 == "/opt/provers/ls4")
    let onPath = LS4BackendOptions.discoverExecutable(
        environment: ["PATH": "/opt/bin:/usr/bin"],
        isExecutable: { $0 == "/opt/bin/ls4" })
    #expect(onPath == "/opt/bin/ls4")
    let none = LS4BackendOptions.discoverExecutable(
        environment: ["PATH": "/usr/bin"],
        isExecutable: { _ in false })
    #expect(none == nil)
}

private var realLS4Available: Bool {
    LS4BackendOptions.discoverExecutable() != nil
}

@Test(.enabled(if: realLS4Available))
func realLS4ProvesInductionAndFairness() throws {
    let induction = try proveTheoremsTLA(
        source: inductionQED("LS4"),
        ls4: LS4BackendOptions())
    #expect(induction.first?.isProved == true,
            "gave \(String(describing: induction.first))")
    let fairness = try proveTheoremsTLA(
        source: fairnessByLS4, ls4: LS4BackendOptions())
    #expect(fairness.first?.isProved == true,
            "gave \(String(describing: fairness.first))")
}

@Test(.enabled(if: realLS4Available))
func realLS4DoesNotAlwaysLiftAssumptions() throws {
    // A state assumption holds at the first state only:
    // ASSUME x = 1 does not prove []x = 1, and the real
    // LS4 finds the negated obligation satisfiable. The
    // same holds for a step proved under that assumption
    // and cited beside PTL.
    let source = """
        ---- MODULE AssumptionNotAlways ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        THEOREM ASSUME x = 1 PROVE [](x = 1)
        PROOF BY LS4
        THEOREM ASSUME x = 1 PROVE [](x = 1)
        PROOF
          <1>1. x = 1
            PROOF OBVIOUS
          <1>. QED
            PROOF BY <1>1, LS4
        ====
        """
    let results = try proveTheoremsTLA(
        source: source, ls4: LS4BackendOptions())
    #expect(results.count == 2)
    #expect(results.allSatisfy { !$0.isProved },
            "gave \(results)")
}
