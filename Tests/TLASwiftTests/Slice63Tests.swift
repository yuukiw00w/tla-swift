import Foundation
import Testing
@testable import TLASwift

/// Slice 63: the website playground is static (no Wasm build; see
/// website/README.md for why), so its examples, generated TLA+, and
/// check results are pre-generated into website/playground.json by
/// website/generate_playground.py. These tests pin that file against
/// the shipped Examples/ and the library's own compile/check, so the
/// page cannot show a result the current checker would not produce.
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

private func traceText(_ trace: [TraceStep]) -> String {
    trace.map { step in
        let state = step.state.isEmpty
            ? "(no state)"
            : step.state.map { "\($0.name) = \($0.value)" }
                .joined(separator: ", ")
        return "  \(step.action ?? "Init"): \(state)"
    }.joined(separator: "\n")
}

/// The CLI's check rendering (Sources/tla/main.swift), reproduced so
/// the pre-generated text is pinned to the library result.
private func checkText(_ result: CheckResult) -> String {
    switch result {
    case .violated(let violation):
        let kind = violation.isProperty ? "temporal property" : "invariant"
        return "Check: \(kind) \"\(violation.invariant)\" violated "
            + "(explored \(violation.exploredStates) states)\n"
            + "Counterexample trace:\n" + traceText(violation.trace)
    case .actionViolated(let violation):
        return "Check: action property \"\(violation.property)\" violated "
            + "(explored \(violation.exploredStates) states)\n"
            + "Counterexample trace:\n" + traceText(violation.trace)
    case .crashed(let crash):
        return "Check: model crashed: \(crash.message) "
            + "(explored \(crash.exploredStates) states)\n"
            + "Trace to the crash:\n" + traceText(crash.trace)
    case .temporalViolated(let violation):
        var text = "Check: temporal property \"\(violation.property)\" "
            + "violated (explored \(violation.exploredStates) states)\n"
            + "Counterexample trace:\n" + traceText(violation.trace)
        if let loop = violation.loopBackToState {
            text += "\n  Back to state \(loop): \(violation.loopAction ?? "")"
        }
        return text
    case .postconditionViolated(let violation):
        return "Check: postcondition \"\(violation.name)\" violated "
            + "(explored \(violation.exploredStates) states)"
    case .deadlocked(let deadlock):
        return "Check: deadlock reached "
            + "(explored \(deadlock.exploredStates) states)\n"
            + "Trace to the deadlock:\n" + traceText(deadlock.trace)
    case .temporalUndecidedWithinBound(let explored, let bound, let properties):
        return "Check: no violation within bound of \(bound) states "
            + "(explored \(explored) states; search was cut off, "
            + "this is not a proof; temporal properties undecided: "
            + "\(properties.joined(separator: ", ")))"
    case .noViolationWithinBound(let explored, let bound):
        return "Check: no violation within bound of \(bound) states "
            + "(explored \(explored) states; search was cut off, "
            + "this is not a proof)"
    case .noViolationExhausted(let explored):
        return "Check: no violation; state space exhausted "
            + "(explored \(explored) states)"
    }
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
