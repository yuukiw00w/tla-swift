import Foundation
import Testing
@testable import TLASwift

// Eighty-eighth slice: drop the core's Foundation
// dependency so the Wasm module stops linking Foundation
// (and its ICU data segment, most of the module's size).
// The remaining uses were locks, path trimming, string
// trimming/replacing, environment and executable lookup,
// and file reads/writes in the JSON/Toolbox corners --
// replaced with stdlib/POSIX equivalents -- plus the two
// host-only facilities (worker threads, the SMT solver
// subprocess), whose Foundation import is now gated to
// non-WASI platforms. These tests pin the gate in the
// sources and the behavior of the replacements; the Wasm
// module size itself is measured by the build procedure
// recorded in website/README.md.

private var coreSources: URL {
    URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Sources/TLASwift")
}

@Suite struct Slice88Tests {
    @Test func coreImportsFoundationOnlyBehindTheWASIGate() throws {
        let files = try FileManager.default
            .contentsOfDirectory(atPath: coreSources.path)
            .filter { $0.hasSuffix(".swift") }
        #expect(!files.isEmpty)
        for file in files {
            let text = try String(
                contentsOf: coreSources.appendingPathComponent(file),
                encoding: .utf8)
            let lines = text.split(
                separator: "\n", omittingEmptySubsequences: false)
            for (index, line) in lines.enumerated()
            where line.trimmingCharacters(in: .whitespaces)
                == "import Foundation" {
                // The only sanctioned shape is the host-only
                // gate directly above the import.
                let gate = index > 0
                    ? lines[index - 1]
                        .trimmingCharacters(in: .whitespaces)
                    : ""
                #expect(
                    gate == "#if !os(WASI)"
                        || gate == "#if canImport(Darwin)",
                    "\(file):\(index + 1) imports Foundation without a non-WASI gate")
            }
        }
    }

    @Test func pathTrimmingMatchesTheNSStringSpellings() {
        #expect(lastPathComponent(of: "a/b/Module.tla") == "Module.tla")
        #expect(lastPathComponent(of: "Module.tla") == "Module.tla")
        #expect(lastPathComponent(of: "/usr/bin/z3") == "z3")
        #expect(lastPathComponent(of: "a/b/") == "b")
        #expect(lastPathComponent(of: "/") == "/")
        #expect(lastPathComponent(of: "") == "")
        #expect(
            deletingLastPathComponent(of: "a/b/trace.json") == "a/b")
        #expect(deletingLastPathComponent(of: "trace.json") == "")
        #expect(deletingLastPathComponent(of: "/trace.json") == "/")
        #expect(pathExtension(of: "solver.sh") == "sh")
        #expect(pathExtension(of: "a/b/solver.SH") == "SH")
        #expect(pathExtension(of: "solver") == "")
        #expect(pathExtension(of: ".sh") == "")
    }

    @Test func stringTrimmingAndReplacingMatchFoundation() {
        #expect(trimmingWhitespace("  a b \t") == "a b")
        #expect(trimmingWhitespace("a") == "a")
        #expect(trimmingWhitespace("   ") == "")
        #expect(
            replacingOccurrences(
                in: "a\\b\"c\\", of: "\\", with: "\\\\")
                == "a\\\\b\"c\\\\")
        #expect(
            replacingOccurrences(
                in: "no match", of: "x", with: "y") == "no match")
        #expect(
            replacingOccurrences(in: "aaa", of: "aa", with: "b")
                == "ba")
    }

    @Test func jsonFileRoundTripAndMissingFile() throws {
        let directory = FileManager.default.temporaryDirectory
            .appendingPathComponent(
                "tla88-\(ProcessInfo.processInfo.processIdentifier)")
        let path = directory
            .appendingPathComponent("nested/trace.json").path
        defer { try? FileManager.default.removeItem(at: directory) }
        // The parent directory does not exist yet: writing
        // creates it, as the Foundation version did.
        try writeJSONFile(path: path, text: "{\"a\":1}\n")
        #expect(fileExists(atPath: path))
        #expect(try readJSONFile(path: path) == "{\"a\":1}\n")
        #expect(!fileExists(atPath: path + ".missing"))
        #expect(throws: TLAError.self) {
            try readJSONFile(path: path + ".missing")
        }
    }

    @Test func solverDiscoveryReadsTheEnvironment() {
        // The defaults now read the process environment and
        // test executability without Foundation; an explicit
        // environment still wins, exactly as before.
        let discovered = SMTBackendOptions.discoverExecutable(
            environment: ["TLA_SMT_SOLVER": "/bin/sh"],
            isExecutable: { $0 == "/bin/sh" })
        #expect(discovered == "/bin/sh")
        let onPath = SMTBackendOptions.discoverExecutable(
            environment: ["PATH": "/nowhere:/opt/solvers"],
            isExecutable: { $0 == "/opt/solvers/z3" })
        #expect(onPath == "/opt/solvers/z3")
        #expect(isExecutableFile(atPath: "/bin/sh"))
        #expect(!isExecutableFile(atPath: "/bin/sh.missing"))
    }
}
