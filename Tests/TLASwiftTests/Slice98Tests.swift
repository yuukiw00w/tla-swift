import Foundation
import Testing
@testable import TLASwift

// Ninety-eighth slice: diagnostic quality. An error carries
// a column where the frontend knows one (parse errors, an
// unknown name or function), `rendered(source:)` /
// `rendered(sources:)` print the offending line with a caret
// under the column, and an unknown name or function suggests
// the closest declared name. The plain `description` keeps
// its wording (plus the column and the suggestion), so
// existing message matching keeps working.

private func thrownError(
    _ body: () throws(TLAError) -> Void
) -> TLAError? {
    do {
        try body()
        return nil
    } catch {
        return error
    }
}

@Test func unknownNameSuggestsAndPoints() {
    let source = """
        var count = 0

        func small() -> Bool {
            cuont < 3
        }
        """
    let error = thrownError { () throws(TLAError) in
        _ = try compile(source: source, moduleName: "M")
    }
    guard let error else { Issue.record("expected an error"); return }
    #expect(error.description.contains("unknown name 'cuont'"))
    #expect(error.description.contains("did you mean 'count'?"))
    let rendered = error.rendered(source: source)
    #expect(rendered.contains("4:5:"))
    #expect(rendered.contains("    cuont < 3"))
    // The caret sits under the misspelled name.
    #expect(rendered.contains("\n    ^^^^^\n")
        || rendered.hasSuffix("\n    ^^^^^"))
}

@Test func unknownFunctionSuggestsHelper() {
    let source = """
        var count = 0

        func withinLimit(_ value: Int) -> Bool {
            value <= 3
        }

        func small() -> Bool {
            withinLimt(count)
        }
        """
    let error = thrownError { () throws(TLAError) in
        _ = try compile(source: source, moduleName: "M")
    }
    guard let error else { Issue.record("expected an error"); return }
    #expect(error.description.contains(
        "unknown function 'withinLimt'"))
    #expect(error.description.contains(
        "did you mean 'withinLimit'?"))
    #expect(error.rendered(source: source).contains("8:5:"))
}

@Test func parseErrorCarriesColumnAndSnippet() {
    let source = "var count = 0\nfunc increment( {\n}\n"
    let error = thrownError { () throws(TLAError) in
        _ = try compile(source: source, moduleName: "M")
    }
    guard let error else { Issue.record("expected an error"); return }
    let rendered = error.rendered(source: source)
    #expect(rendered.contains("2:"))
    #expect(rendered.contains("func increment( {"))
    #expect(rendered.contains("^"))
}

@Test func multiFileErrorRendersItsOwnFile() {
    let a = SourceFile(name: "A.swift", source: "var count = 0\n")
    let b = SourceFile(
        name: "B.swift",
        source: "func small() -> Bool {\n    cuont < 3\n}\n")
    let error = thrownError { () throws(TLAError) in
        _ = try compile(sources: [a, b], moduleName: "M")
    }
    guard let error else { Issue.record("expected an error"); return }
    let rendered = error.rendered(sources: [a, b])
    #expect(rendered.hasPrefix("B.swift:2:5:"))
    #expect(rendered.contains("    cuont < 3"))
    #expect(rendered.contains("did you mean 'count'?"))
}

@Test func renderedFallsBackWithoutLocation() {
    let error = TLAError.evaluation(message: "boom")
    #expect(error.rendered(source: "var count = 0") == "boom")
    #expect(error.rendered(sources: []) == "boom")
}

@Test func noSuggestionForDistantName() {
    let source = """
        var count = 0

        func small() -> Bool {
            zebra < 3
        }
        """
    let error = thrownError { () throws(TLAError) in
        _ = try compile(source: source, moduleName: "M")
    }
    guard let error else { Issue.record("expected an error"); return }
    #expect(error.description.contains("unknown name 'zebra'"))
    #expect(!error.description.contains("did you mean"))
}
