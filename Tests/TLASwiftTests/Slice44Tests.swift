import Foundation
import Testing
@testable import TLASwift

// Forty-fourth slice: SMT backend. Proof obligations the
// linear fragment cannot decide (nonlinear arithmetic,
// quantification over infinite domains) are translated to
// SMT-LIB and handed to an external solver (z3 or any
// SMT-LIB solver) when one is configured (`smt:` option,
// `tla prove --smt`, or a `BY SMTT(...)` step, which
// discovers a solver from $TLA_SMT_SOLVER or PATH).
// Soundness contract: `unsat` is a proof, `sat` is only a
// refutation after the model verifies by exact evaluation,
// and `unknown` / timeout / a missing solver / an
// untranslatable obligation stays unproven with a reason.

/// Writes a fake SMT solver script that records its stdin
/// (when `capturePath` is given) and prints `output`.
private func fakeSolver(
    output: String, capturePath: String? = nil
) throws -> String {
    let directory = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-smt-tests-\(UUID().uuidString)")
    try FileManager.default.createDirectory(
        at: directory, withIntermediateDirectories: true)
    let script = directory.appendingPathComponent("fake-solver.sh")
    var body = "#!/bin/sh\n"
    if let capturePath {
        body += "cat > '\(capturePath)'\n"
    } else {
        body += "cat > /dev/null\n"
    }
    body += "cat <<'EOF'\n\(output)\nEOF\n"
    try body.write(to: script, atomically: true, encoding: .utf8)
    try FileManager.default.setAttributes(
        [.posixPermissions: 0o755], ofItemAtPath: script.path)
    return script.path
}

private let nonlinearTheorem = """
    ---- MODULE Nonlinear ----
    EXTENDS Integers
    THEOREM ASSUME NEW CONSTANT n, NEW CONSTANT m
            PROVE n * n + m * m >= 2 * n * m
    PROOF BY SMTT
    ====
    """

@Test func smtUnsatDischargesNonlinearObligation() throws {
    let solver = try fakeSolver(output: "unsat")
    let results = try proveTheoremsTLA(
        source: nonlinearTheorem,
        smt: SMTBackendOptions(executablePath: solver))
    #expect(results.count == 1)
    #expect(results.first?.isProved == true)
}

@Test func smtUnknownStaysUnproven() throws {
    let solver = try fakeSolver(output: "unknown")
    let results = try proveTheoremsTLA(
        source: nonlinearTheorem,
        smt: SMTBackendOptions(executablePath: solver))
    let result = try #require(results.first)
    #expect(!result.isProved)
    let reasons = result.obligations.compactMap {
        if case .unproven(let reason) = $0.status {
            return reason
        }
        return nil
    }
    #expect(reasons.contains { $0.contains("unknown") })
}

@Test func smtSatModelIsVerifiedExactlyBeforeRefuting() throws {
    // n * n >= n + 1 fails at n = 0: a sat model naming
    // n = 0 refutes after exact verification, while a
    // bogus model (n = 5 satisfies the goal) must not.
    let source = """
        ---- MODULE FalseNonlinear ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n
                PROVE n * n >= n + 1
        PROOF BY SMTT
        ====
        """
    let good = try fakeSolver(
        output: "sat\n((n 0))")
    let refuted = try proveTheoremsTLA(
        source: source,
        smt: SMTBackendOptions(executablePath: good))
    #expect(refuted.first?.isRefuted == true)

    // A bogus model for a quantified obligation the linear
    // fragment cannot decide on its own (the goal is true,
    // so no exact counterexample exists): the model names
    // no verifiable counterexample state, so the obligation
    // stays unproven, never refuted. (The false form
    // `i * i >= i + 1` is now refuted exactly by the
    // linear fragment after binder introduction, slice
    // 67, without consulting the solver.)
    let quantifiedSource = """
        ---- MODULE FalseQuantified ----
        EXTENDS Integers
        THEOREM \\A i \\in Int : i * i * i >= i
        PROOF BY SMTT
        ====
        """
    let bogus = try fakeSolver(
        output: "sat\n((n 5))")
    let unproven = try proveTheoremsTLA(
        source: quantifiedSource,
        smt: SMTBackendOptions(executablePath: bogus))
    #expect(unproven.first?.isRefuted == false)
    #expect(unproven.first?.isProved == false)
}

@Test func smtMissingSolverStaysUnprovenWithReason() throws {
    let results = try proveTheoremsTLA(
        source: nonlinearTheorem,
        smt: SMTBackendOptions(
            executablePath: "/nonexistent/z3"))
    let result = try #require(results.first)
    #expect(!result.isProved)
    let reasons = result.obligations.compactMap {
        if case .unproven(let reason) = $0.status {
            return reason
        }
        return nil
    }
    #expect(reasons.contains { $0.contains("SMT") })
}

@Test func smtScriptContainsQuantifiersAndNonlinearTerms() throws {
    let capture = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-smt-capture-\(UUID().uuidString).smt2").path
    let solver = try fakeSolver(
        output: "unsat", capturePath: capture)
    // The quantifier rides in an assumption: a quantified
    // goal is discharged by introducing its binder first
    // (slice 67), so its SMT script no longer carries
    // the forall.
    let source = """
        ---- MODULE Quantified ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n,
                       \\A i \\in Int : i * i >= 0
                PROVE n * n * n >= n
        PROOF BY SMTT
        ====
        """
    let results = try proveTheoremsTLA(
        source: source,
        smt: SMTBackendOptions(executablePath: solver))
    #expect(results.first?.isProved == true)
    let script = try String(
        contentsOfFile: capture, encoding: .utf8)
    #expect(script.contains("forall"))
    #expect(script.contains("(* i i)"))
    #expect(script.contains("(check-sat)"))
}

@Test func smtDiscoveryPrefersEnvironmentOverride() {
    let found = SMTBackendOptions.discoverExecutable(
        environment: [
            "TLA_SMT_SOLVER": "/opt/solvers/z3",
            "PATH": "/usr/bin",
        ],
        isExecutable: { $0 == "/opt/solvers/z3" })
    #expect(found == "/opt/solvers/z3")
    let fromPath = SMTBackendOptions.discoverExecutable(
        environment: ["PATH": "/opt/bin:/usr/bin"],
        isExecutable: { $0 == "/opt/bin/z3" })
    #expect(fromPath == "/opt/bin/z3")
    let none = SMTBackendOptions.discoverExecutable(
        environment: ["PATH": "/usr/bin"],
        isExecutable: { _ in false })
    #expect(none == nil)
}

// The nonlinear step the linear fragment cannot decide:
// y >= x * x is preserved by x += 1, y += 2 * x + 1 only
// through the nonlinear hypothesis.
private let nonlinearStep = """
    var x = 0
    var y = 0

    func step() {
        y += 2 * x + 1
        x += 1
    }

    func aboveSquare() -> Bool { y >= x * x }
    """

@Test func nonlinearStepIsUndecidedWithoutSMT() throws {
    let result = try prove(
        source: nonlinearStep, moduleName: "NonlinearStep")
    #expect(!result.isProved)
}

private var realSolverAvailable: Bool {
    SMTBackendOptions.discoverExecutable() != nil
}

@Test(.enabled(if: realSolverAvailable))
func realSolverProvesNonlinearStep() throws {
    let result = try prove(
        source: nonlinearStep, moduleName: "NonlinearStep",
        smt: SMTBackendOptions())
    #expect(result.isProved)
}

@Test(.enabled(if: realSolverAvailable))
func realSolverProvesQuantifiedAndRefutesFalse() throws {
    let quantified = """
        ---- MODULE QuantifiedReal ----
        EXTENDS Integers
        THEOREM \\A i \\in Int : i * i * i >= i
        PROOF BY SMTT
        THEOREM ASSUME NEW CONSTANT n, NEW CONSTANT m
                PROVE n * n + m * m >= 2 * n * m
        PROOF BY SMTT
        ====
        """
    let results = try proveTheoremsTLA(
        source: quantified, smt: SMTBackendOptions())
    #expect(results.count == 2)
    #expect(results.allSatisfy { $0.isProved })

    let falseSource = """
        ---- MODULE FalseReal ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n
                PROVE n * n >= n + 1
        PROOF BY SMTT
        ====
        """
    let refuted = try proveTheoremsTLA(
        source: falseSource, smt: SMTBackendOptions())
    #expect(refuted.first?.isRefuted == true)
}

@Test func smtTimeoutStaysUnproven() throws {
    let directory = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-smt-tests-\(UUID().uuidString)")
    try FileManager.default.createDirectory(
        at: directory, withIntermediateDirectories: true)
    let script = directory.appendingPathComponent("slow.sh")
    try "#!/bin/sh\ncat > /dev/null\nsleep 5\necho unsat\n"
        .write(to: script, atomically: true, encoding: .utf8)
    try FileManager.default.setAttributes(
        [.posixPermissions: 0o755], ofItemAtPath: script.path)
    let results = try proveTheoremsTLA(
        source: nonlinearTheorem,
        smt: SMTBackendOptions(
            executablePath: script.path, timeoutSeconds: 0.2))
    let result = try #require(results.first)
    #expect(!result.isProved)
    let reasons = result.obligations.compactMap {
        if case .unproven(let reason) = $0.status {
            return reason
        }
        return nil
    }
    #expect(reasons.contains { $0.contains("timed out") })
}

@Test(.enabled(if: realSolverAvailable))
func realSolverRefutesRelationalStep() throws {
    // y >= x * x is not preserved by x' = x + 1,
    // y' = y + 2 * x (the +1 is missing): the SMT model
    // (x = 0, y = 0, x' = 1, y' = 0, primed names quoted
    // in SMT-LIB) refutes after exact verification.
    let source = """
        ---- MODULE RelationalSquare ----
        EXTENDS Integers
        VARIABLES x, y
        Init == x = 0 /\\ y = 0
        Next == x' = x + 1 /\\ y' = y + 2 * x
        Inv == y >= x * x
        ====
        """
    let result = try proveTLA(
        source: source, config: "INVARIANT Inv\n",
        smt: SMTBackendOptions())
    guard case .refuted(let counterexample) = result else {
        Issue.record("expected a refutation, got \(result)")
        return
    }
    #expect(counterexample.invariant == "Inv")
}
