import Foundation
import Testing
@testable import TLASwift

// Eighty-ninth slice: solver subprocess I/O robustness.
//
// On macOS the full parallel suite failed three times in
// the fake-solver tests (slices 44/45/65): the tests ran
// into the 10-second solver timeout starting ~93-107 s
// in, and the test runner then died with signal 13
// (SIGPIPE), leaving tests unfinished. The same tests
// alone passed in 0.34 s. The stdin write rode
// `DispatchQueue.global()`, whose worker pool the
// parallel suite saturates with blocked threads, so the
// write could starve until the timeout terminated the
// solver -- and then write into the closed pipe,
// raising SIGPIPE in the host process. Reproduced on
// the VM before the fix: a solver exiting without
// reading a script larger than the pipe buffer killed
// the test runner with signal 13.
//
// The solver I/O now runs on dedicated threads (like the
// stdout reader already did), writes with POSIX `write`
// in a poll loop bounded by the timeout, and blocks
// SIGPIPE in the writer thread so a solver that exits
// without reading its stdin yields EPIPE, never a signal
// in the host. The soundness contract is unchanged:
// unsat proves, sat refutes only after exact
// verification, unknown/timeout stays unproven. These
// tests drive `runSolver` directly (the unit at fault,
// as slice 45 drove `solverLaunchPlan`); the public
// proving path over it is covered by slices 44/45/65.

/// Writes a fake solver script with the given shell body.
private func slice89Solver(body: String) throws -> String {
    let directory = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-smt-tests-\(UUID().uuidString)")
    try FileManager.default.createDirectory(
        at: directory, withIntermediateDirectories: true)
    let script = directory.appendingPathComponent("fake.sh")
    try ("#!/bin/sh\n" + body)
        .write(to: script, atomically: true, encoding: .utf8)
    try FileManager.default.setAttributes(
        [.posixPermissions: 0o755], ofItemAtPath: script.path)
    return script.path
}

/// A script far larger than a pipe buffer, so the stdin
/// writer blocks until the solver reads -- or exits
/// without reading.
private let wideScript = String(
    repeating: "(assert true)\n", count: 20000)

@Test func solverExitingWithoutReadingStdinDoesNotKillHost()
    throws
{
    // The solver answers without reading stdin at all.
    // The writer is still blocked when it exits; the
    // write must fail with EPIPE inside the backend, not
    // raise SIGPIPE in this process.
    let solver = try slice89Solver(body: "echo unsat\n")
    let run = runSolver(
        executable: solver, script: wideScript,
        timeoutSeconds: 10)
    guard case .output(let output) = run else {
        Issue.record("expected solver output, got \(run)")
        return
    }
    #expect(output.contains("unsat"))
}

@Test func solverClosingStdinEarlyStillTimesOutUnproven()
    throws
{
    // The solver closes stdin and then hangs: the writer
    // gets EPIPE, the timeout still fires, and the run
    // reports the timeout (the obligation stays
    // unproven, per the soundness contract).
    let solver = try slice89Solver(
        body: "exec < /dev/null\nsleep 5\necho unsat\n")
    let run = runSolver(
        executable: solver, script: wideScript,
        timeoutSeconds: 0.5)
    guard case .failed(let reason) = run else {
        Issue.record("expected a timeout failure, got \(run)")
        return
    }
    #expect(reason.contains("timed out"))
}

@Test func concurrentSolverRunsAllDeliverStdin() throws {
    // Many solver runs at once, as in the parallel suite:
    // every stdin write must be delivered promptly, not
    // starve behind a saturated dispatch pool until the
    // solver timeout.
    let solver = try slice89Solver(
        body: "cat > /dev/null\necho unsat\n")
    let iterations = 24
    final class Counter: @unchecked Sendable {
        var answered = 0
        let lock = NSLock()
    }
    let counter = Counter()
    DispatchQueue.concurrentPerform(iterations: iterations) {
        _ in
        let run = runSolver(
            executable: solver,
            script: "(check-sat)\n(get-model)\n",
            timeoutSeconds: 10)
        if case .output(let output) = run,
           output.contains("unsat") {
            counter.lock.lock()
            counter.answered += 1
            counter.lock.unlock()
        }
    }
    #expect(counter.answered == iterations)
}
