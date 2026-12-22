import Foundation
import Testing
@testable import TLASwift

/// Slice 64: the website bug showcase shows classic model-checking
/// bugs as broken/fixed example pairs. Like the playground
/// (Slice63Tests), the page is static: website/showcase.json is
/// captured from real `tla` runs by website/generate_showcase.py,
/// and these tests pin it against the shipped Examples/ and the
/// library's own check, so a shown counterexample trace is always
/// one the current checker produces, and every "fixed" twin really
/// exhausts its state space.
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

private struct ShowcaseEntry: Decodable {
    var file: String
    var module: String
    var source: String
    var check: String
    var exitCode: Int
    var exploredStates: Int
    var flags: [String]
}

private struct ShowcasePair: Decodable {
    var id: String
    var title: String
    var category: String
    var summary: String
    var fix: String
    var broken: ShowcaseEntry
    var fixed: ShowcaseEntry
}

private struct ShowcaseData: Decodable {
    var pairs: [ShowcasePair]
}

private func showcaseData() throws -> ShowcaseData {
    let data = try Data(
        contentsOf: packageRoot.appendingPathComponent("website/showcase.json")
    )
    return try JSONDecoder().decode(ShowcaseData.self, from: data)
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
/// the pre-generated text is pinned to the library result. Mirrors
/// the copy in Slice63Tests.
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

private func pin(_ entry: ShowcaseEntry) throws -> CheckResult {
    #expect(entry.file.hasSuffix(".swift"), "\(entry.file) is not Swift")
    #expect(
        entry.source == (try read("Examples/\(entry.file)")),
        "\(entry.file): showcase source drifted from Examples/"
    )
    #expect(
        entry.module == moduleName(fromFileName: entry.file),
        "\(entry.file): module name drifted"
    )
    #expect(
        entry.flags.allSatisfy { $0 == "-checkDeadlock" },
        "\(entry.file): unexpected flags \(entry.flags)"
    )
    let result = try check(
        source: entry.source, moduleName: entry.module,
        checkDeadlock: entry.flags.contains("-checkDeadlock")
    )
    #expect(
        entry.check == checkText(result),
        "\(entry.file): check result drifted; rerun website/generate_showcase.py"
    )
    #expect(entry.exploredStates == result.exploredStates)
    #expect(
        entry.exitCode == (result.isViolation || result.isCrash ? 1 : 0),
        "\(entry.file): exit code drifted"
    )
    return result
}

@Test func showcasePairsAreBrokenThenFixed() throws {
    let data = try showcaseData()
    #expect(data.pairs.count >= 5)
    #expect(Set(data.pairs.map(\.id)).count == data.pairs.count)
    let categories = data.pairs.map { $0.category.lowercased() }
    for wanted in ["deadlock", "starvation", "race"] {
        #expect(
            categories.contains { $0.contains(wanted) },
            "showcase has no \(wanted) pair"
        )
    }
    var sawDeadlock = false
    var sawTemporal = false
    for pair in data.pairs {
        #expect(!pair.summary.isEmpty && !pair.fix.isEmpty, "\(pair.id)")
        let broken = try pin(pair.broken)
        #expect(pair.broken.exitCode == 1, "\(pair.id): broken twin passes")
        #expect(
            broken.isViolation,
            "\(pair.id): broken twin is not a violation: \(broken)"
        )
        if case .deadlocked = broken { sawDeadlock = true }
        if case .temporalViolated = broken { sawTemporal = true }
        let fixed = try pin(pair.fixed)
        #expect(pair.fixed.exitCode == 0, "\(pair.id): fixed twin fails")
        guard case .noViolationExhausted = fixed else {
            Issue.record("\(pair.id): fixed twin does not exhaust: \(fixed)")
            continue
        }
    }
    #expect(sawDeadlock, "showcase shows no deadlock trace")
    #expect(sawTemporal, "showcase shows no temporal violation")
}

@Test func showcasePageIsWiredIntoTheSite() throws {
    let page = try read("website/content/showcase.md")
    #expect(page.contains("{{showcase}}"))
    let generator = try read("website/build_site.py")
    #expect(generator.contains("\"showcase\""), "showcase not in nav")
    #expect(generator.contains("showcase.json"))
    #expect(
        generator.contains("playground.html#example="),
        "showcase does not deep-link into the playground"
    )
    #expect(
        FileManager.default.fileExists(
            atPath: packageRoot
                .appendingPathComponent("website/generate_showcase.py").path
        ),
        "missing website/generate_showcase.py"
    )
    let index = try read("website/content/index.md")
    #expect(index.contains("(showcase.html)"), "index does not link showcase")
    let playground = try read("website/content/playground.md")
    #expect(
        playground.contains("(showcase.html)"),
        "playground does not link showcase"
    )
    let ci = try read(".github/workflows/ci.yml")
    #expect(ci.contains("showcase"), "CI site job does not check showcase")
    // At least some showcase twins are playground examples, so the
    // deep links the page renders have somewhere to land.
    let playgroundJSON = try read("website/playground.json")
    let data = try showcaseData()
    let linked = data.pairs.flatMap { [$0.broken.file, $0.fixed.file] }
        .filter { playgroundJSON.contains("\"file\": \"\($0)\"") }
    #expect(linked.count >= 4, "too few showcase twins in the playground")
}
