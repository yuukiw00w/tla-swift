import Foundation
import Testing
@testable import TLASwift

// Slice 109: config file discovery and watch mode.
// Discovery follows TLC / tla-ts: a .tla module reads
// the .cfg beside it (Counter.tla reads Counter.cfg),
// an explicit -config wins over the sibling, and a
// .cfg (or extensionless) input names its model. The
// CLI prints which config it read, and JSON output
// carries it as a `config` field. Watch mode polls the
// model, its config, and sibling modules, rerunning
// the command as a child process on change; the pure
// pieces (discovery, snapshots, child arguments) live
// in the library so they are pinned here.

private func jsonObject109(_ text: String) throws -> [String: Any] {
    let data = Data(text.utf8)
    let object = try JSONSerialization.jsonObject(with: data)
    return try #require(object as? [String: Any])
}

@Test func explicitConfigWinsOverSibling() {
    let discovery = discoverConfig(
        modelPath: "Models/Counter.tla",
        explicitPath: "Other.cfg",
        fileExists: { _ in true })
    #expect(discovery.path == "Other.cfg")
    #expect(discovery.source == .explicit)
}

@Test func siblingConfigIsDiscovered() {
    let discovery = discoverConfig(
        modelPath: "Models/Counter.tla",
        fileExists: { $0 == "Models/Counter.cfg" })
    #expect(discovery.path == "Models/Counter.cfg")
    #expect(discovery.source == .discovered)

    let none = discoverConfig(
        modelPath: "Models/Counter.tla",
        fileExists: { _ in false })
    #expect(none.path == nil)
    #expect(none.source == .none)
}

@Test func explicitConfigIsKeptEvenWhenMissing() {
    // A missing explicit config is a file error when
    // read, not a silent fall back to the sibling.
    let discovery = discoverConfig(
        modelPath: "Counter.tla",
        explicitPath: "Missing.cfg",
        fileExists: { $0 == "Counter.cfg" })
    #expect(discovery.path == "Missing.cfg")
    #expect(discovery.source == .explicit)
}

@Test func cfgInputNamesItsModel() {
    #expect(resolveModelPath(
        "Models/Counter.cfg",
        fileExists: { $0 == "Models/Counter.tla" })
        == "Models/Counter.tla")
    // No sibling module: unresolved, the CLI errors
    // naming the .cfg rather than guessing.
    #expect(resolveModelPath(
        "Models/Counter.cfg",
        fileExists: { _ in false }) == nil)
    // A .swift sibling is the model when no .tla exists.
    #expect(resolveModelPath(
        "Models/Counter.cfg",
        fileExists: { $0 == "Models/Counter.swift" })
        == "Models/Counter.swift")
    // .tla wins when both exist (the TLC convention).
    #expect(resolveModelPath(
        "Models/Counter.cfg",
        fileExists: { _ in true }) == "Models/Counter.tla")
}

@Test func extensionlessInputNamesItsModel() {
    #expect(resolveModelPath(
        "Models/Counter",
        fileExists: { $0 == "Models/Counter.tla" })
        == "Models/Counter.tla")
    #expect(resolveModelPath(
        "Models/Counter.swift",
        fileExists: { _ in false }) == "Models/Counter.swift")
    #expect(resolveModelPath(
        "Models/Counter.tla",
        fileExists: { _ in false }) == "Models/Counter.tla")
    #expect(resolveModelPath(
        "Models/Counter.txt",
        fileExists: { _ in true }) == nil)
}

@Test func checkJSONCarriesConfigDiscovery() throws {
    let rendered = renderCheckResultJSON(
        .noViolationExhausted(exploredStates: 4),
        config: ConfigDiscovery(
            path: "Counter.cfg", source: .discovered))
    let object = try jsonObject109(rendered.text)
    let config = try #require(object["config"] as? [String: Any])
    #expect(config["path"] as? String == "Counter.cfg")
    #expect(config["source"] as? String == "discovered")

    let noConfig = renderCheckResultJSON(
        .noViolationExhausted(exploredStates: 4),
        config: ConfigDiscovery(path: nil, source: .none))
    let noConfigObject = try jsonObject109(noConfig.text)
    #expect(noConfigObject["config"] is NSNull)

    // Without a discovery the field is absent, as before.
    let plain = renderCheckResultJSON(
        .noViolationExhausted(exploredStates: 4))
    let plainObject = try jsonObject109(plain.text)
    #expect(plainObject["config"] == nil)
}

@Test func lintAndProofJSONCarryConfigDiscovery() throws {
    let lint = renderLintDiagnosticsJSON(
        [], defaultFile: "Counter.tla",
        config: ConfigDiscovery(
            path: "Counter.cfg", source: .explicit))
    var object = try jsonObject109(lint.text)
    var config = try #require(object["config"] as? [String: Any])
    #expect(config["source"] as? String == "explicit")

    let theorems = renderTheoremProofsJSON(
        [], command: "tlapm",
        config: ConfigDiscovery(path: nil, source: .none))
    object = try jsonObject109(theorems.text)
    #expect(object["config"] is NSNull)
    config = [:]
    _ = config
}

@Test func watchSnapshotDetectsContentChanges() {
    var contents = ["A.tla": "one", "A.cfg": "cfg"]
    let before = watchSnapshot(paths: ["A.tla", "A.cfg"]) {
        contents[$0]
    }
    #expect(before.changedPaths(comparedTo: before).isEmpty)

    contents["A.tla"] = "two"
    let after = watchSnapshot(paths: ["A.tla", "A.cfg"]) {
        contents[$0]
    }
    #expect(after.changedPaths(comparedTo: before) == ["A.tla"])

    // A deleted file is a change; a recreated one too.
    contents["A.cfg"] = nil
    let deleted = watchSnapshot(paths: ["A.tla", "A.cfg"]) {
        contents[$0]
    }
    #expect(deleted.changedPaths(comparedTo: after) == ["A.cfg"])
    // A newly appearing sibling is a change.
    let appeared = watchSnapshot(
        paths: ["A.tla", "A.cfg", "B.tla"]) { contents[$0] }
    #expect(
        appeared.changedPaths(comparedTo: deleted) == ["B.tla"])
}

@Test func watchChildArgumentsStripWatchFlags() {
    #expect(watchChildArguments([
        "lint", "--watch", "Counter.tla",
    ]) == ["lint", "Counter.tla"])
    #expect(watchChildArguments([
        "--watch-interval", "2", "--json", "Counter.tla",
        "--watch",
    ]) == ["--json", "Counter.tla"])
    #expect(watchChildArguments([
        "--watch-interval=0.25", "Counter.cfg",
    ]) == ["Counter.cfg"])
    // A model file named like a flag value is kept:
    // only the watch flags themselves are stripped.
    #expect(watchChildArguments([
        "-config", "watch.cfg", "Counter.tla",
    ]) == ["-config", "watch.cfg", "Counter.tla"])
}
