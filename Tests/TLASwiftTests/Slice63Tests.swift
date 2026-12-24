import Foundation
import Testing
@testable import TLASwift

/// Slice 63: the website playground's examples, generated TLA+, and
/// check results are pre-generated into website/playground.json by
/// website/generate_playground.py. These tests pin that file against
/// the shipped Examples/ and the library's own compile/check, so the
/// page cannot show a result the current checker would not produce.
/// (Since slice 90 the page also runs the checker live as Wasm;
/// the pre-generated data stays as the fallback and this pin.)
private var packageRoot: URL {
    URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
}

private func read(_ relative: String) throws -> String {
    try String(
        contentsOf: packageRoot.appendingPathComponent(relative),
        encoding: .utf8
    )
}

private struct PlaygroundEntry: Decodable {
    var title: String
    var file: String
    var module: String
    var source: String
    var tla: String
    var check: String
    var exitCode: Int
    var exploredStates: Int
}

private struct PlaygroundData: Decodable {
    var examples: [PlaygroundEntry]
}

private func playgroundData() throws -> PlaygroundData {
    let data = try Data(
        contentsOf: packageRoot.appendingPathComponent("website/playground.json")
    )
    return try JSONDecoder().decode(PlaygroundData.self, from: data)
}

/// The CLI's check rendering, now the library's
/// `renderCheckResult` (shared with the Wasm playground
/// executable since slice 90), so the pre-generated text
/// is pinned to the library result.
private func checkText(_ result: CheckResult) -> String {
    renderCheckResult(result).text
}

@Test func playgroundDataMatchesExamplesAndLibrary() throws {
    let data = try playgroundData()
    #expect(data.examples.count >= 6)
    var sawViolation = false
    var sawExhausted = false
    var sawTemporal = false
    for entry in data.examples {
        #expect(entry.file.hasSuffix(".swift"), "\(entry.file) is not Swift")
        #expect(
            entry.source == (try read("Examples/\(entry.file)")),
            "\(entry.file): playground source drifted from Examples/"
        )
        #expect(
            entry.module == moduleName(fromFileName: entry.file),
            "\(entry.file): module name drifted"
        )
        #expect(
            entry.tla == (try compile(
                source: entry.source, moduleName: entry.module
            )),
            "\(entry.file): generated TLA+ drifted; rerun website/generate_playground.py"
        )
        let result = try check(
            source: entry.source, moduleName: entry.module
        )
        #expect(
            entry.check == checkText(result),
            "\(entry.file): check result drifted; rerun website/generate_playground.py"
        )
        #expect(entry.exploredStates == result.exploredStates)
        #expect(
            entry.exitCode == (result.isViolation || result.isCrash ? 1 : 0),
            "\(entry.file): exit code drifted"
        )
        sawViolation = sawViolation || result.isViolation
        if case .noViolationExhausted = result { sawExhausted = true }
        if case .temporalViolated = result { sawTemporal = true }
    }
    #expect(sawViolation, "playground shows no counterexample")
    #expect(sawExhausted, "playground shows no exhausted proof")
    #expect(sawTemporal, "playground shows no temporal violation")
}

@Test func playgroundPageIsWiredIntoTheSite() throws {
    let page = try read("website/content/playground.md")
    #expect(page.contains("{{playground}}"))
    let generator = try read("website/build_site.py")
    #expect(generator.contains("\"playground\""), "playground not in nav")
    #expect(generator.contains("playground.json"))
    #expect(
        FileManager.default.fileExists(
            atPath: packageRoot
                .appendingPathComponent("website/generate_playground.py").path
        ),
        "missing website/generate_playground.py"
    )
    let index = try read("website/content/index.md")
    #expect(index.contains("(playground.html)"), "index does not link playground")
    let ci = try read(".github/workflows/ci.yml")
    #expect(ci.contains("playground"), "CI site job does not check playground")
}
