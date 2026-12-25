import Foundation
import Testing
@testable import TLASwift

// Slice 125: real modern Isabelle verification. The
// generated theory was checked against Isabelle2026
// (the official Linux bundle, kept outside the repo):
// a plain obligation and a quantified one build, but
// an obligation whose goal follows from its cited
// facts did not, because the generated lemma stated
// the facts as unnamed `assumes` and then ran the
// tactic on the goal alone -- Isar tactics do not use
// unnamed assumptions unless they are supplied with
// `using assms`. The generated proof now supplies
// them whenever the obligation carries assumptions,
// so the facts the translation worked to include are
// actually available to the tactic.

private func fakeIsabelleCapturingTheory(
    into capture: String
) throws -> String {
    let directory = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-isabelle-tests-\(UUID().uuidString)")
    try FileManager.default.createDirectory(
        at: directory, withIntermediateDirectories: true)
    let script = directory.appendingPathComponent("isabelle")
    let body = """
        prev=""
        for arg in "$@"; do
          if [ "$prev" = "-d" ]; then
            cat "$arg"/*.thy > '\(capture)'
          fi
          prev="$arg"
        done
        """
    try ("#!/bin/sh\n" + body + "\n")
        .write(to: script, atomically: true, encoding: .utf8)
    try FileManager.default.setAttributes(
        [.posixPermissions: 0o755], ofItemAtPath: script.path)
    return script.path
}

private func capturedTheory(
    source: String
) throws -> String {
    let capture = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-isabelle-theory-\(UUID().uuidString).thy").path
    let isabelle = try fakeIsabelleCapturingTheory(into: capture)
    let results = try proveTheoremsTLA(
        source: source,
        isabelle: IsabelleBackendOptions(
            executablePath: isabelle))
    #expect(results.first?.isProved == true)
    return try String(contentsOfFile: capture, encoding: .utf8)
}

@Test func isabelleTheorySuppliesAssumptionsToTactic() throws {
    // The goal is exactly the cited fact: with real
    // Isabelle2026 this only builds when the generated
    // proof supplies the assumptions to the tactic.
    let theory = try capturedTheory(source: """
        ---- MODULE IsabelleAssumptions ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n, n \\in 1..3
                PROVE n >= 1 /\\ n <= 3
        PROOF BY Isabelle
        ====
        """)
    #expect(theory.contains("assumes"))
    #expect(theory.contains("using assms by auto"),
        "theory was:\n\(theory)")
}

@Test func isabelleTheoryWithoutAssumptionsOmitsUsing() throws {
    let theory = try capturedTheory(source: """
        ---- MODULE IsabelleNoAssumptions ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n PROVE n + 0 = n
        PROOF BY Isa("nlinarith")
        ====
        """)
    #expect(!theory.contains("assumes"))
    #expect(theory.contains("by nlinarith"),
        "theory was:\n\(theory)")
    #expect(!theory.contains("using assms"))
}

private var realIsabelleAvailable125: Bool {
    IsabelleBackendOptions.discoverExecutable() != nil
}

@Test(.enabled(if: realIsabelleAvailable125))
func realIsabelleUsesCitedFacts() throws {
    // Verified against Isabelle2026 on the VM: before
    // the `using assms` fix this stayed unproven with
    // "Failed to finish proof", because `by auto` never
    // saw the range assumption.
    let source = """
        ---- MODULE RealIsabelleFacts ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n, n \\in 1..3
                PROVE n >= 1 /\\ n <= 3
        PROOF BY Isabelle
        ====
        """
    let results = try proveTheoremsTLA(
        source: source,
        isabelle: IsabelleBackendOptions(timeoutSeconds: 300))
    #expect(results.first?.isProved == true)
}

@Test(.enabled(if: realIsabelleAvailable125))
func realIsabelleProvesQuantifiedObligation() throws {
    let source = """
        ---- MODULE RealIsabelleQuantified ----
        EXTENDS Integers
        THEOREM \\A n \\in Int: n + 0 = n
        PROOF BY Isabelle
        ====
        """
    let results = try proveTheoremsTLA(
        source: source,
        isabelle: IsabelleBackendOptions(timeoutSeconds: 300))
    #expect(results.first?.isProved == true)
}

#if os(Linux)
import Glibc

@Test func backendChildDoesNotInheritBlockedSignalMask() throws {
    // The Swift Testing runner blocks most signals, and
    // a child inheriting that mask never receives the
    // signals Isabelle's build process waits on: real
    // Isabelle2026 hung until the backend timeout when
    // spawned from the test runner, while the same
    // obligation proved in ~20 s from the CLI. The
    // external-process runner must spawn its child with
    // a cleared signal mask.
    var blocked = sigset_t()
    sigemptyset(&blocked)
    sigaddset(&blocked, SIGUSR1)
    var previous = sigset_t()
    pthread_sigmask(SIG_BLOCK, &blocked, &previous)
    defer { pthread_sigmask(SIG_SETMASK, &previous, nil) }

    let capture = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-isabelle-sigblk-\(UUID().uuidString).txt").path
    let directory = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-isabelle-tests-\(UUID().uuidString)")
    try FileManager.default.createDirectory(
        at: directory, withIntermediateDirectories: true)
    let script = directory.appendingPathComponent("isabelle")
    try ("#!/bin/bash\ngrep SigBlk /proc/self/status > '"
        + capture + "'\n")
        .write(to: script, atomically: true, encoding: .utf8)
    try FileManager.default.setAttributes(
        [.posixPermissions: 0o755], ofItemAtPath: script.path)

    let source = """
        ---- MODULE IsabelleSignalMask ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n PROVE n + 0 = n
        PROOF BY Isabelle
        ====
        """
    let results = try proveTheoremsTLA(
        source: source,
        isabelle: IsabelleBackendOptions(
            executablePath: script.path))
    #expect(results.first?.isProved == true)
    let sigblk = try String(
        contentsOfFile: capture, encoding: .utf8)
    // SIGUSR1 is signal 10 on Linux x86_64: bit 9.
    let maskText = sigblk
        .split(whereSeparator: { $0 == " " || $0 == "\t" })
        .last.map(String.init) ?? ""
    let mask = UInt64(
        maskText.trimmingCharacters(in: .whitespacesAndNewlines),
        radix: 16) ?? .max
    #expect(mask & (1 << 9) == 0,
        "child inherited blocked SIGUSR1: \(sigblk)")
}
#endif
