import Foundation
import Testing
@testable import TLASwift

// Forty-fifth slice: robust solver-script launching.
// On macOS the fake-solver tests failed while the same
// scripts passed on Linux: launching a shebang script in
// a temporary directory directly through
// `Process.executableURL` depends on the test runner's
// environment (execute permission, PATH for the commands
// the script calls). The backend therefore launches
// shell scripts through their shell interpreter with an
// explicit PATH; real solver binaries (z3/cvc5) launch
// exactly as before.

private let nonlinearTheorem = """
    ---- MODULE Nonlinear ----
    EXTENDS Integers
    THEOREM ASSUME NEW CONSTANT n, NEW CONSTANT m
            PROVE n * n + m * m >= 2 * n * m
    PROOF BY SMTT
    ====
    """

/// Writes a solver script with the given name, body, and
/// permissions, returning its path.
private func solverScript(
    name: String, body: String, permissions: Int
) throws -> String {
    let directory = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-smt-tests-\(UUID().uuidString)")
    try FileManager.default.createDirectory(
        at: directory, withIntermediateDirectories: true)
    let script = directory.appendingPathComponent(name)
    try body.write(to: script, atomically: true, encoding: .utf8)
    try FileManager.default.setAttributes(
        [.posixPermissions: permissions],
        ofItemAtPath: script.path)
    return script.path
}

@Test func smtScriptWithoutExecutePermissionStillRuns() throws {
    // A readable shell script runs through its interpreter
    // even without the execute bit, so the result does not
    // depend on permission bits surviving the trip through
    // a temporary directory.
    let solver = try solverScript(
        name: "fake-solver.sh",
        body: "#!/bin/sh\ncat > /dev/null\necho unsat\n",
        permissions: 0o644)
    let results = try proveTheoremsTLA(
        source: nonlinearTheorem,
        smt: SMTBackendOptions(executablePath: solver))
    #expect(results.first?.isProved == true)
}

@Test func smtShellScriptWithoutShebangStillRuns() throws {
    let solver = try solverScript(
        name: "fake-solver.sh",
        body: "cat > /dev/null\necho unsat\n",
        permissions: 0o644)
    let results = try proveTheoremsTLA(
        source: nonlinearTheorem,
        smt: SMTBackendOptions(executablePath: solver))
    #expect(results.first?.isProved == true)
}

@Test func solverLaunchPlanRoutesScriptsThroughShell() throws {
    let script = try solverScript(
        name: "fake-solver.sh",
        body: "#!/bin/sh\necho unsat\n",
        permissions: 0o644)
    let plan = try #require(solverLaunchPlan(
        executable: script, arguments: [],
        environment: ["PATH": ""]))
    #expect(plan.executable == "/bin/sh")
    #expect(plan.arguments == [script])
    // The standard directories are guaranteed even when
    // the hosting process has no PATH at all.
    let path = try #require(plan.environment?["PATH"])
    #expect(path.split(separator: ":").contains("/usr/bin"))
    #expect(path.split(separator: ":").contains("/bin"))
}

@Test func solverLaunchPlanLeavesBinariesDirect() throws {
    // A real solver binary launches directly with the
    // inherited environment, unchanged.
    let plan = try #require(solverLaunchPlan(
        executable: "/bin/cat", arguments: ["-in"],
        environment: ["PATH": ""]))
    #expect(plan.executable == "/bin/cat")
    #expect(plan.arguments == ["-in"])
    #expect(plan.environment == nil)
    // A missing solver still cannot launch.
    #expect(solverLaunchPlan(
        executable: "/nonexistent/z3", arguments: []) == nil)
}

@Test func solverLaunchPlanHonorsNonShellShebang() throws {
    // A Python wrapper script is not rerouted through a
    // shell; it launches directly so its shebang is
    // honored.
    let script = try solverScript(
        name: "wrapper",
        body: "#!/usr/bin/env python3\nprint('unsat')\n",
        permissions: 0o755)
    let plan = try #require(solverLaunchPlan(
        executable: script, arguments: [],
        environment: ["PATH": ""]))
    #expect(plan.executable == script)
    #expect(plan.environment == nil)
}

@Test func smtWrapperScriptReceivesSolverArguments() throws {
    // A wrapper script named z3 still receives z3's
    // stdin arguments when launched through the shell.
    let solver = try solverScript(
        name: "z3",
        body: "#!/bin/sh\ncat > /dev/null\n"
            + "if [ \"$1\" = \"-in\" ] && [ \"$2\" = \"-smt2\" ]; "
            + "then echo unsat; else echo unknown; fi\n",
        permissions: 0o755)
    let results = try proveTheoremsTLA(
        source: nonlinearTheorem,
        smt: SMTBackendOptions(executablePath: solver))
    #expect(results.first?.isProved == true)
}
