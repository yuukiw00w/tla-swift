import Foundation
import Testing
@testable import TLASwift

// Slice 119: Isabelle and Zenon are external proof
// backends, under the same soundness contract as the SMT
// backend. The obligation (cited/context facts plus the
// goal) is translated to an Isabelle/HOL theory or a
// Zenon TPTP problem and handed to the external process;
// only its success response proves, while failure,
// absence, timeout, and an untranslatable goal stay
// unproven with the reason named. No backend is bundled:
// $TLA_ISABELLE / $TLA_ZENON or PATH discovery, or the
// explicit options, locate one.

private func fakeBackend(
    name: String,
    body: String
) throws -> String {
    let directory = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-backend-tests-\(UUID().uuidString)")
    try FileManager.default.createDirectory(
        at: directory, withIntermediateDirectories: true)
    let script = directory.appendingPathComponent(name)
    try ("#!/bin/sh\n" + body + "\n")
        .write(to: script, atomically: true, encoding: .utf8)
    try FileManager.default.setAttributes(
        [.posixPermissions: 0o755], ofItemAtPath: script.path)
    return script.path
}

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

private let nonlinearByZenon = """
    ---- MODULE NonlinearZenon ----
    EXTENDS Integers
    THEOREM ASSUME NEW CONSTANT n, NEW CONSTANT m
            PROVE n * n + m * m >= 2 * n * m
    PROOF BY Zenon
    ====
    """

private let nonlinearByIsabelle = """
    ---- MODULE NonlinearIsabelle ----
    EXTENDS Integers
    THEOREM ASSUME NEW CONSTANT n, NEW CONSTANT m
            PROVE n * n + m * m >= 2 * n * m
    PROOF BY Isabelle
    ====
    """

@Test func zenonProofFoundDischargesObligation() throws {
    let capture = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-zenon-capture-\(UUID().uuidString).p").path
    let zenon = try fakeBackend(
        name: "zenon",
        body: "cat > '\(capture)'\n"
            + "echo '*** PROOF-FOUND ***'")
    let results = try proveTheoremsTLA(
        source: nonlinearByZenon,
        zenon: ZenonBackendOptions(executablePath: zenon))
    #expect(results.first?.isProved == true)
    let problem = try String(
        contentsOfFile: capture, encoding: .utf8)
    #expect(problem.contains("fof(obligation, conjecture"))
    #expect(problem.contains("mul("))
}

@Test func zenonNoProofStaysUnprovenWithReason() throws {
    let zenon = try fakeBackend(
        name: "zenon",
        body: "cat > /dev/null\n"
            + "echo '*** NO-PROOF-FOUND ***'\nexit 1")
    let results = try proveTheoremsTLA(
        source: nonlinearByZenon,
        zenon: ZenonBackendOptions(executablePath: zenon))
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(unprovenReasons(result).contains {
        $0.contains("Zenon") && $0.contains("no proof")
    }, "gave \(unprovenReasons(result))")
}

@Test func isabelleSuccessDischargesObligation() throws {
    let capture = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-isabelle-capture-\(UUID().uuidString).txt").path
    // The fake records its arguments and the theory in
    // the session directory named by -d, then exits 0:
    // Isabelle's success response for a session that
    // builds.
    let isabelle = try fakeBackend(
        name: "isabelle",
        body: """
            printf '%s\\n' "$@" > '\(capture)'
            prev=""
            for arg in "$@"; do
              if [ "$prev" = "-d" ]; then
                cat "$arg"/*.thy >> '\(capture)'
              fi
              prev="$arg"
            done
            """)
    let source = nonlinearByIsabelle.replacingOccurrences(
        of: "BY Isabelle", with: "BY Isa(\"blast\")")
    let results = try proveTheoremsTLA(
        source: source,
        isabelle: IsabelleBackendOptions(
            executablePath: isabelle))
    #expect(results.first?.isProved == true)
    let invocation = try String(
        contentsOfFile: capture, encoding: .utf8)
    #expect(invocation.contains("build"))
    #expect(invocation.contains("theory TLAObligation"))
    #expect(invocation.contains("imports Main"))
    #expect(invocation.contains("by blast"))
}

@Test func isabelleFailureStaysUnprovenWithReason() throws {
    let isabelle = try fakeBackend(
        name: "isabelle",
        body: "echo '*** Failed to apply initial proof method' >&2\n"
            + "exit 1")
    let results = try proveTheoremsTLA(
        source: nonlinearByIsabelle,
        isabelle: IsabelleBackendOptions(
            executablePath: isabelle))
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(unprovenReasons(result).contains {
        $0.contains("Isabelle")
    }, "gave \(unprovenReasons(result))")
}

@Test func missingBackendsStayUnprovenWithReason() throws {
    let zenonResults = try proveTheoremsTLA(
        source: nonlinearByZenon,
        zenon: ZenonBackendOptions(
            executablePath: "/nonexistent/zenon"))
    let zenonResult = try #require(zenonResults.first)
    #expect(!zenonResult.isProved)
    #expect(unprovenReasons(zenonResult).contains {
        $0.contains("Zenon") && $0.contains("not found")
    }, "gave \(unprovenReasons(zenonResult))")

    let isabelleResults = try proveTheoremsTLA(
        source: nonlinearByIsabelle,
        isabelle: IsabelleBackendOptions(
            executablePath: "/nonexistent/isabelle"))
    let isabelleResult = try #require(isabelleResults.first)
    #expect(!isabelleResult.isProved)
    #expect(unprovenReasons(isabelleResult).contains {
        $0.contains("Isabelle") && $0.contains("not found")
    }, "gave \(unprovenReasons(isabelleResult))")
}

@Test func backendTimeoutStaysUnproven() throws {
    let zenon = try fakeBackend(
        name: "zenon",
        body: "cat > /dev/null\nsleep 5\n"
            + "echo '*** PROOF-FOUND ***'")
    let results = try proveTheoremsTLA(
        source: nonlinearByZenon,
        zenon: ZenonBackendOptions(
            executablePath: zenon, timeoutSeconds: 0.2))
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(unprovenReasons(result).contains {
        $0.contains("Zenon") && $0.contains("timed out")
    }, "gave \(unprovenReasons(result))")
}

@Test func untranslatableGoalNeverReachesBackend() throws {
    // A temporal goal is outside the translated fragment:
    // even a backend that would claim success is not
    // consulted, and the obligation stays unproven naming
    // the translation limit.
    let marker = FileManager.default.temporaryDirectory
        .appendingPathComponent(
            "tla-zenon-called-\(UUID().uuidString)").path
    let zenon = try fakeBackend(
        name: "zenon",
        body: "cat > /dev/null\ntouch '\(marker)'\n"
            + "echo '*** PROOF-FOUND ***'")
    let source = """
        ---- MODULE TemporalZenon ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x + 1
        Spec == Init /\\ [][Next]_x
        THEOREM Spec => <>(x = 3)
        PROOF BY Zenon
        ====
        """
    let results = try proveTheoremsTLA(
        source: source,
        zenon: ZenonBackendOptions(executablePath: zenon))
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(!FileManager.default.fileExists(atPath: marker))
    #expect(unprovenReasons(result).contains {
        $0.contains("Zenon") && $0.contains("translation")
    }, "gave \(unprovenReasons(result))")
}

@Test func backendDiscoveryPrefersEnvironmentOverride() {
    let zenon = ZenonBackendOptions.discoverExecutable(
        environment: [
            "TLA_ZENON": "/opt/provers/zenon",
            "PATH": "/usr/bin",
        ],
        isExecutable: { $0 == "/opt/provers/zenon" })
    #expect(zenon == "/opt/provers/zenon")
    let isabelle = IsabelleBackendOptions.discoverExecutable(
        environment: ["PATH": "/opt/bin:/usr/bin"],
        isExecutable: { $0 == "/opt/bin/isabelle" })
    #expect(isabelle == "/opt/bin/isabelle")
    let none = ZenonBackendOptions.discoverExecutable(
        environment: ["PATH": "/usr/bin"],
        isExecutable: { _ in false })
    #expect(none == nil)
}

@Test func backendBesideFactsStillFallsBackToBuiltIn() throws {
    // Beside cited facts the built-in prover still
    // attempts the obligation when the backend cannot
    // discharge it (the slice-107 contract), and the
    // reason names both.
    let source = """
        ---- MODULE BackendBesideFacts ----
        EXTENDS Integers
        VARIABLE x
        Init == x = 0
        Next == x' = x
        THEOREM ASSUME x >= 2 PROVE x * x * x >= 8
        PROOF BY Zenon, x >= 2
        ====
        """
    let results = try proveTheoremsTLA(
        source: source,
        zenon: ZenonBackendOptions(
            executablePath: "/nonexistent/zenon"))
    let result = try #require(results.first)
    #expect(!result.isProved)
    #expect(unprovenReasons(result).contains {
        $0.contains("Zenon") && $0.contains("built-in")
    }, "gave \(unprovenReasons(result))")
}

private var realZenonAvailable: Bool {
    ZenonBackendOptions.discoverExecutable() != nil
}

private var realIsabelleAvailable: Bool {
    IsabelleBackendOptions.discoverExecutable() != nil
}

@Test(.enabled(if: realZenonAvailable))
func realZenonProvesSimpleObligation() throws {
    let source = """
        ---- MODULE RealZenon ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n PROVE n + 0 = n
        PROOF BY Zenon
        ====
        """
    let results = try proveTheoremsTLA(
        source: source, zenon: ZenonBackendOptions())
    #expect(results.first?.isProved == true)
}

@Test(.enabled(if: realIsabelleAvailable))
func realIsabelleProvesSimpleObligation() throws {
    let source = """
        ---- MODULE RealIsabelle ----
        EXTENDS Integers
        THEOREM ASSUME NEW CONSTANT n PROVE n + 0 = n
        PROOF BY Isabelle
        ====
        """
    // A generous timeout: a real Isabelle session build
    // takes tens of seconds on its own and longer when
    // several run at once in a parallel test run.
    let results = try proveTheoremsTLA(
        source: source,
        isabelle: IsabelleBackendOptions(timeoutSeconds: 300))
    #expect(results.first?.isProved == true)
}
