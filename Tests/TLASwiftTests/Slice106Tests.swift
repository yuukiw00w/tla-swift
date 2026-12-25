import Foundation
import Testing
@testable import TLASwift

// Hundred-sixth slice: real TLC/SANY re-verification of
// every Example. The run found two generated-TLA+ shapes
// TLC rejects at evaluation time, both from examples added
// since the ninety-first slice:
//
// - A payload enum's plain cases printed as strings beside
//   its payload cases' records. TLC has no total test that
//   separates the two shapes: record-set membership errors
//   on the string, STRING membership errors on the record,
//   and equality across the shapes errors too. An enum with
//   any payload case now prints every case as a record
//   (`[tag |-> "idle"]`), so matches, equality, and domains
//   stay within one shape family. Plain-only enums keep
//   printing as strings.
// - The string case-conversion helpers read the first
//   character with `Head(s)` and the rest with `Tail(s)`.
//   TLC's Head/Tail reject strings (a string is not a
//   sequence value to them), so the helpers now slice with
//   `SubSeq`, as every other string operation already did.
//
// Each test pins the generated shape and re-checks the
// generated module through the TLA+ frontend, so the
// printed form itself carries the same verdict and state
// count as the Swift model.

private let payloadSource = """
    enum Status {
        case idle
        case failed(code: Int)
    }
    var status: Status = .idle
    var lastCode = 0
    func fail(code: Int) {
        if status == .idle { status = .failed(code: code) }
    }
    func recover() {
        switch status {
        case .idle:
            lastCode = 0
        case .failed(let code):
            lastCode = code
            status = .idle
        }
    }
    func small() -> Bool { lastCode >= -3 && lastCode <= 3 }
    """

@Test func payloadEnumPlainCasesPrintAsRecords() throws {
    let tla = try compile(source: payloadSource, moduleName: "Payload")
    // Every case of a payload enum is a record, so the plain
    // case never meets a record set or a record equality as
    // a string (both are TLC evaluation errors).
    #expect(tla.contains("status = [tag |-> \"idle\"]"))
    #expect(!tla.contains("status = \"idle\""))
    #expect(tla.contains(
        "status \\in [tag: {\"failed\"}, code: Int]"))
    // The payload read is guarded by the same match.
    #expect(tla.contains(
        "IF status \\in [tag: {\"failed\"}, code: Int] "
            + "THEN status.code ELSE 0"))
    // The parameter domain is records throughout too.
    let domainTLA = try compile(
        source: payloadSource + """

            func report(next: Status) { status = next }
            """,
        moduleName: "Payload")
    #expect(domainTLA.contains(
        "[tag: {\"idle\"}] \\cup "
            + "[tag: {\"failed\"}, code: -3..3]"))
    let sourceResult = try check(
        source: payloadSource, moduleName: "Payload")
    let generatedResult = try checkTLA(
        source: tla,
        config: "SPECIFICATION Spec\nINVARIANT\nsmall\n")
    #expect(generatedResult == sourceResult)
}

private let stringSource = """
    var label = "aB"
    func shout() {
        if label.count < 4 { label = label.uppercased() }
    }
    func whisper() {
        if label.count < 4 { label = label.lowercased() }
    }
    func small() -> Bool { label.count <= 4 }
    """

@Test func stringCaseHelpersSliceWithSubSeq() throws {
    let tla = try compile(source: stringSource, moduleName: "Shout")
    // TLC's Head/Tail reject string arguments; SubSeq is the
    // string slicing every other operation already prints.
    #expect(!tla.contains("Head(s)"))
    #expect(!tla.contains("Tail(s)"))
    #expect(tla.contains("SubSeq(s, 1, 1) = \"a\""))
    #expect(tla.contains("SubSeq(s, 1, 1) = \"A\""))
    #expect(tla.contains("UppercasedString(SubSeq(s, 2, Len(s)))"))
    #expect(tla.contains("LowercasedString(SubSeq(s, 2, Len(s)))"))
    let sourceResult = try check(
        source: stringSource, moduleName: "Shout")
    let generatedResult = try checkTLA(
        source: tla,
        config: "SPECIFICATION Spec\nINVARIANT\nsmall\n")
    #expect(generatedResult == sourceResult)
}
