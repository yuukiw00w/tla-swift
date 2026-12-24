import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Ninety-fifth slice: string operations. Interpolation,
// count / isEmpty, hasPrefix / hasSuffix / contains, and
// prefix / suffix / dropFirst / dropLast / uppercased /
// lowercased are model expressions in every frontend. A
// string is a TLA+ sequence of characters, so count is
// Len, the affix tests are SubSeq equalities, contains is
// an existential over start positions, and the case
// conversions go through recursive helper operators
// (ASCII letters only, in the checker and the generated
// module alike). Interpolation converts Int through
// ToString, Bool through the Swift spelling, and reads a
// plain enum case as its name; anything else is a
// diagnostic. The same model in the source frontend, the
// DSL, and the macros generates byte-identical TLA+ and
// identical check results.

private let labelSource = """
    var label = "ab"
    var ready = false
    func extend(suffix: String) {
        if label.count < 3 { label = label + suffix }
    }
    func shout() {
        if label.hasPrefix("a") { label = label.uppercased() }
    }
    func trim() {
        if label.hasSuffix("B") { label = String(label.dropLast()) }
    }
    func head() {
        if label.contains("b") { label = String(label.prefix(2)) }
    }
    func tag(n: Int) {
        label = "n=\\(n)-\\(ready)"
    }
    func toggle() { ready = !ready }
    func small() -> Bool { label.count <= 10 && !label.isEmpty }
    """

@Test func stringOperationsMatchDSLAndMacros() throws {
    let model = TLAModel {
        let label = Var("label", initial: "ab")
        let ready = Var("ready", initial: false)
        Declare(label)
        Declare(ready)
        Action("extend", Param<String>("suffix")) { suffix in
            If(label.term.count < 3) {
                Assign(label, label.term + suffix)
            }
        }
        Action("shout") {
            If(label.term.hasPrefix(Term("a"))) {
                Assign(label, label.term.uppercased())
            }
        }
        Action("trim") {
            If(label.term.hasSuffix(Term("B"))) {
                Assign(label, label.term.dropLast())
            }
        }
        Action("head") {
            If(label.term.contains(Term("b"))) {
                Assign(label, label.term.prefix(Term(2)))
            }
        }
        Action("tag", Param<Int>("n")) { n in
            Assign(
                label,
                Term("n=") + Stringify(n) + Term("-")
                    + Stringify(ready.term))
        }
        Action("toggle") {
            Assign(ready, !ready.term)
        }
        Invariant(
            "small", label.term.count <= 10 && !label.term.isEmpty)
    }
    let tla = try compile(source: labelSource, moduleName: "Label")
    #expect(tla.contains("Len(label)"))
    #expect(tla.contains("ToString(n)"))
    #expect(try tla == compile(model, moduleName: "Label"))
    #expect(try tla == compile(S95MacroJob.tlaModel, moduleName: "Label"))
    let result = try check(
        source: labelSource, moduleName: "Label", maxStates: 100_000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
    #expect(
        try result == check(model, moduleName: "Label", maxStates: 100_000))
    #expect(
        try result
            == check(S95MacroJob.tlaModel, moduleName: "Label", maxStates: 100_000))
}

@Model
private struct S95MacroJob {
    var label = "ab"
    var ready = false

    mutating func extend(suffix: String) {
        if label.count < 3 { label = label + suffix }
    }

    mutating func shout() {
        if label.hasPrefix("a") { label = label.uppercased() }
    }

    mutating func trim() {
        if label.hasSuffix("B") { label = String(label.dropLast()) }
    }

    mutating func head() {
        if label.contains("b") { label = String(label.prefix(2)) }
    }

    mutating func tag(n: Int) {
        label = "n=\(n)-\(ready)"
    }

    mutating func toggle() { ready = !ready }

    func small() -> Bool { label.count <= 10 && !label.isEmpty }
}

@Test func stringSlicingAndCaseSemantics() throws {
    // prefix / suffix / dropFirst / dropLast clamp at the
    // ends as Swift does, lowercased maps ASCII capitals,
    // and contains("") holds. The invariant is the
    // expected value after the one action, so a wrong
    // reading is a violation, not just a different count.
    let source = """
        var label = "AbC"
        var seen = ""
        func slice() {
            seen = label.prefix(9) + label.suffix(2)
                + label.dropFirst(9) + label.dropLast(1)
                + label.lowercased()
        }
        func expected() -> Bool {
            seen == "" || seen == "AbCbCAbabc"
        }
        """
    let result = try check(
        source: source, moduleName: "Slice", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 2))

    let emptyNeedle = """
        var label = "ab"
        var found = false
        func look() { found = label.contains("") }
        func expected() -> Bool { !found || label == "ab" }
        """
    let needleResult = try check(
        source: emptyNeedle, moduleName: "Needle", maxStates: 100)
    #expect(needleResult == .noViolationExhausted(exploredStates: 2))
}

@Test func stringInterpolationOfEnumAndString() throws {
    let source = """
        enum Phase { case idle; case running }
        var phase: Phase = .idle
        var label = ""
        func describe(name: String) {
            label = "\\(phase):\\(name)"
        }
        func advance() { phase = .running }
        func known() -> Bool { label.count <= 9 }
        """
    let result = try check(
        source: source, moduleName: "Describe", maxStates: 1000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
    let tla = try compile(source: source, moduleName: "Describe")
    #expect(tla.contains("phase \\o \":\" \\o name"))
}

@Test func stringOperationDiagnostics() throws {
    // A negative slice length traps in Swift, so the
    // checker crashes the step instead of clamping; a
    // payload enum, an optional, and a collection have no
    // interpolation spelling; string methods on a
    // non-string and unknown string members are semantic
    // errors naming the method.
    let negative = """
        var label = "ab"
        func slice() { label = label.prefix(-1) }
        func known() -> Bool { true }
        """
    let negativeResult = try check(
        source: negative, moduleName: "Negative", maxStates: 100)
    guard case .crashed = negativeResult else {
        Issue.record("expected a crash violation, got \(negativeResult)")
        return
    }

    let payload = """
        enum Status { case idle; case failed(code: Int) }
        var status: Status = .idle
        var label = ""
        func describe() { label = "\\(status)" }
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: payload, moduleName: "Payload")
    }

    let optional = """
        var pending: Int? = nil
        var label = ""
        func describe() { label = "\\(pending)" }
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: optional, moduleName: "Optional")
    }

    let wrongBase = """
        var count = 0
        var found = false
        func look() { found = count.hasPrefix("a") }
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: wrongBase, moduleName: "WrongBase")
    }

    let unknownMember = """
        var label = "ab"
        var size = 0
        func measure() { size = label.utf8.count }
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: unknownMember, moduleName: "UnknownMember")
    }
}

@Test func stringOperationsExampleExhaustsAndLintsClean() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Examples")
        .appendingPathComponent("string-operations.swift")
    let source = try String(contentsOf: examples, encoding: .utf8)
    let result = try check(
        source: source, moduleName: "StringOperations", maxStates: 100_000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
    #expect(
        try lint(source: source, moduleName: "StringOperations").isEmpty)
}
