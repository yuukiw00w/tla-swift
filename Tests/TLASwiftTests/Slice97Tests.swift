import Foundation
import Testing
@testable import TLASwift

// Ninety-seventh slice: several Swift files as one model,
// `import` declarations, and access control / attributes.
// Files merge into one module the way swiftc merges them:
// types, helpers, and constants resolve across files in any
// order, a duplicate declaration names both files, and an
// error names the file and line it came from. An `import` of
// a known module (Foundation and friends) is accepted and
// ignored -- the model subset needs nothing from it -- and
// an unknown module is an error, never silently dropped,
// because names from it would otherwise fail later with a
// misleading unknown-name error. Access control and inert
// attributes (@available, @MainActor, @discardableResult)
// are accepted and ignored, as they do not change the
// model; attributes that would change meaning
// (@propertyWrapper, a macro attribute) are diagnosed.

private let typesSource = """
    import Foundation

    public enum Phase: CaseIterable {
        case idle
        case running
        case done
    }

    public let stepLimit = 3

    public func withinLimit(_ value: Int) -> Bool {
        value <= stepLimit
    }
    """

private let modelSource = """
    import Foundation

    @available(macOS 27, *)
    public private(set) var phase: Phase = .idle
    public var steps = 0

    @MainActor
    public func advance() {
        if phase == .idle {
            phase = .running
        } else if phase == .running, steps < stepLimit {
            steps += 1
            if steps == stepLimit {
                phase = .done
            }
        }
    }

    public func bounded() -> Bool {
        withinLimit(steps)
    }
    """

@Test func multiFileModelResolvesAcrossFilesInAnyOrder() throws {
    let forward = [
        SourceFile(name: "Model.swift", source: modelSource),
        SourceFile(name: "Types.swift", source: typesSource),
    ]
    let reversed = Array(forward.reversed())
    let tla = try compile(sources: forward, moduleName: "Model")
    // Declaration order follows file order, so the generated
    // module may differ in operator order; the verdict and
    // the state count may not.
    let result = try check(sources: forward, moduleName: "Model")
    let reversedResult = try check(
        sources: reversed, moduleName: "Model")
    #expect(result == .noViolationExhausted(exploredStates: 5))
    #expect(reversedResult == result)
    #expect(tla.contains("VARIABLES phase, steps"))
    // Neither file is a model alone.
    #expect(throws: TLAError.self) {
        try check(source: modelSource, moduleName: "Model")
    }
    // Lint and prove take the same file list.
    #expect(try lint(sources: forward, moduleName: "Model").isEmpty)
    guard case .proved = try prove(
        sources: forward, moduleName: "Model") else {
        Issue.record("multi-file prove did not prove bounded")
        return
    }
}

@Test func multiFileExampleOnDiskChecks() throws {
    let directory = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples/multi-file")
    let sources = try ["Model.swift", "Types.swift"].map { name in
        SourceFile(
            name: name,
            source: try String(
                contentsOf: directory.appendingPathComponent(name),
                encoding: .utf8))
    }
    let result = try check(sources: sources, moduleName: "Model")
    #expect(result == .noViolationExhausted(exploredStates: 5))
    #expect(try lint(sources: sources, moduleName: "Model").isEmpty)
}

@Test func duplicateDeclarationNamesBothFiles() {
    let sources = [
        SourceFile(name: "A.swift", source: "var count = 0\n"),
        SourceFile(name: "B.swift", source: "\n\nvar count = 1\n"),
    ]
    do {
        _ = try compile(sources: sources, moduleName: "M")
        Issue.record("duplicate declaration was accepted")
    } catch {
        #expect(error.description.contains("B.swift"))
        #expect(error.description.contains("A.swift"))
        #expect(error.description.contains("'count'"))
    }
}

@Test func errorInSecondFileNamesThatFileAndLine() {
    let sources = [
        SourceFile(name: "A.swift", source: "var count = 0\n"),
        SourceFile(
            name: "B.swift",
            source: "func inc() {\n    count = missing\n}\n"),
    ]
    do {
        _ = try compile(sources: sources, moduleName: "M")
        Issue.record("unknown name was accepted")
    } catch {
        // Ninety-eighth slice: the column is named too.
        #expect(error.description.hasPrefix(
            "B.swift: line 2, column 13:"))
    }
}

@Test func constantCycleAcrossFilesIsDiagnosed() {
    let sources = [
        SourceFile(name: "A.swift", source: "let a = b + 1\nvar count = a\n"),
        SourceFile(name: "B.swift", source: "let b = a + 1\n"),
    ]
    do {
        _ = try compile(sources: sources, moduleName: "M")
        Issue.record("constant cycle was accepted")
    } catch {
        #expect(error.description.contains("circular"))
        #expect(error.description.contains("a"))
        #expect(error.description.contains("b"))
    }
}

@Test func importsOfKnownModulesAreIgnored() throws {
    let source = """
        import Foundation
        import SwiftUI
        @_exported import Dispatch
        @preconcurrency import Observation
        import struct Foundation.Date

        var count = 0
        func inc() { count += 1 }
        func ok() -> Bool { count < 3 }
        """
    let result = try check(source: source, moduleName: "M")
    #expect(result.isViolation)
}

@Test func unknownImportIsDiagnosed() {
    let source = """
        import MyAppCore

        var count = 0
        func inc() { count += 1 }
        func ok() -> Bool { count < 3 }
        """
    do {
        _ = try compile(source: source, moduleName: "M")
        Issue.record("unknown import was accepted")
    } catch {
        #expect(error.description.contains("MyAppCore"))
        #expect(error.description.contains("pass"))
    }
}

@Test func accessControlAndInertAttributesAreAccepted() throws {
    let source = """
        @frozen
        public enum Mode: CaseIterable {
            case off
            @available(macOS 27, *)
            case on
        }

        struct Counter {
            public private(set) var count = 0
            internal var mode: Mode = .off

            @discardableResult
            @MainActor
            public mutating func inc() {
                count += 1
                mode = .on
            }

            fileprivate func ok() -> Bool { count < 3 }
        }
        """
    let result = try check(source: source, moduleName: "M")
    #expect(result.isViolation)
}

@Test func meaningChangingAttributesAreDiagnosed() {
    for source in [
        "@propertyWrapper\nstruct W { var wrappedValue = 0 }\n",
        "@State var count = 0\nfunc inc() { count += 1 }\n"
            + "func ok() -> Bool { count < 3 }\n",
        "lazy var count = 0\nfunc inc() { count += 1 }\n"
            + "func ok() -> Bool { count < 3 }\n",
    ] {
        #expect(throws: TLAError.self) {
            try compile(source: source, moduleName: "M")
        }
    }
}

@Test func emptySourceListIsAnError() {
    #expect(throws: TLAError.self) {
        try compile(sources: [], moduleName: "M")
    }
}
