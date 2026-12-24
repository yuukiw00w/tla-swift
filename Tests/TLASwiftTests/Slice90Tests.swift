import Foundation
import Testing
@testable import TLASwift

// Ninetieth slice: the live Wasm playground (step (3) of
// the slice-86 integration design). The checker now also
// ships as a Foundation-free `tla-wasm` executable that
// reads a Swift model on stdin and prints the generated
// TLA+ plus the check verdict, built for
// wasm32-unknown-wasip1 by website/build-playground-wasm.sh
// and run in the browser behind a Web Worker and a small
// JS/WASI shim (website/playground-worker.js,
// website/wasi-shim.js). The pre-generated playground.json
// stays as the no-JS/first-paint fallback.
//
// What these tests pin on the host: the check-result
// rendering the CLI and the Wasm executable share
// (`renderCheckResult`, extracted from Sources/tla/main.swift
// so the two cannot drift) reproduces every
// playground.json entry's check text and exit code from
// the library's own `check`, and the website assets the
// live path needs exist. The module itself is pinned
// against playground.json by
// website/check-playground-wasm.mjs, which runs the built
// .wasm under the same JS/WASI shim the browser uses
// (Node host); that harness runs in CI's wasm job and in
// the Pages workflow, not in `swift test`, because it
// needs the Wasm SDK and Node.

private var slice90PackageRoot: URL {
    URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
}

private struct Slice90PlaygroundEntry: Decodable {
    var file: String
    var module: String
    var source: String
    var check: String
    var exitCode: Int
    var exploredStates: Int
}

private struct Slice90PlaygroundData: Decodable {
    var examples: [Slice90PlaygroundEntry]
}

@Test func renderedCheckMatchesEveryPlaygroundEntry() throws {
    let data = try Data(
        contentsOf: slice90PackageRoot
            .appendingPathComponent("website/playground.json"))
    let playground = try JSONDecoder().decode(
        Slice90PlaygroundData.self, from: data)
    #expect(playground.examples.count == 8)
    for entry in playground.examples {
        let result = try check(
            source: entry.source, moduleName: entry.module)
        let rendered = renderCheckResult(result)
        #expect(
            rendered.text == entry.check,
            "\(entry.file): rendered text drifted")
        #expect(
            Int(rendered.exitCode) == entry.exitCode,
            "\(entry.file): rendered exit code drifted")
        #expect(result.exploredStates == entry.exploredStates)
    }
}

@Test func renderedCheckExitCodesFollowTheVerdict() throws {
    // Exhausted proof exits 0, violation and deadlock 1,
    // matching the CLI contract the Wasm executable shares.
    let holds = try check(
        source: """
            var count = 0
            func increment() { if count < 3 { count += 1 } }
            func bounded() -> Bool { count <= 3 }
            """,
        moduleName: "Holds")
    #expect(renderCheckResult(holds).exitCode == 0)
    #expect(
        renderCheckResult(holds).text
            == "Check: no violation; state space exhausted "
            + "(explored 4 states)")

    let deadlocked = try check(
        source: """
            var done = false
            func finish() { if !done { done = true } }
            func ok() -> Bool { true }
            """,
        moduleName: "Deadlocked",
        checkDeadlock: true)
    #expect(renderCheckResult(deadlocked).exitCode == 1)
    #expect(
        renderCheckResult(deadlocked).text.hasPrefix(
            "Check: deadlock reached"))
}

@Test func playgroundLiveAssetsExist() {
    // The live path's moving parts, all dependency-free:
    // the Wasm build script, the JS/WASI shim, the Web
    // Worker, and the Node verdict-pinning harness.
    for relative in [
        "website/build-playground-wasm.sh",
        "website/wasi-shim.js",
        "website/playground-worker.js",
        "website/check-playground-wasm.mjs",
        "Sources/tla-wasm/main.swift",
    ] {
        #expect(
            FileManager.default.fileExists(
                atPath: slice90PackageRoot
                    .appendingPathComponent(relative).path),
            "missing \(relative)")
    }
}
