import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Ninety-fourth slice: enums with associated values. A
// payload case is a finite domain member like a plain case:
// the payload ranges over its type's bounds-table domain
// (an `Int` payload over -3...3), so a parameter of the
// enum type ranges over every case/payload combination,
// and `@bounded` / `Param(in:)` narrow that as usual. In
// TLA+ a plain case stays its string and a payload case is
// a record carrying the tag and the payload fields
// (`[tag |-> "failed", code |-> 3]`), so equality, switch
// binding, and the parameter domain all print without a
// helper. The same model in the source frontend, the DSL
// (`ModelPayloadEnum`), and the macros (`@ModelEnum` on a
// payload enum) generates byte-identical TLA+ and
// identical check results.

private let statusSource = """
    enum Status {
        case idle
        case failed(code: Int)
    }
    var status: Status = .idle
    var lastCode = 0
    let initialFailure: Status = .failed(code: 1)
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
    func report(next: Status) {
        status = next
    }
    func small() -> Bool { lastCode >= -3 && lastCode <= 3 }
    """

private enum S94Status: Hashable {
    case idle
    case failed(code: Int)
}

extension S94Status: ModelPayloadEnum {
    static var payloadEnumCases: [PayloadEnumCase] {
        [
            .plain("idle"),
            .payload("failed", [Payload(label: "code", type: Int.self)]),
        ]
    }
}

@Test func payloadEnumMatchesDSLAndMacros() throws {
    let model = TLAModel {
        let status = Var<S94Status>("status", initial: .idle)
        let lastCode = Var("lastCode", initial: 0)
        let initialFailure = Constant<S94Status>(
            "initialFailure",
            term: Term<S94Status>.case(
                "failed", payloads: [EnumPayloadTerm("code", Term(1))]))
        Declare(status)
        Declare(lastCode)
        Declare(initialFailure)
        Action("fail", Param<Int>("code")) { code in
            If(status.term == Term<S94Status>(.idle)) {
                Assign(
                    status,
                    Term<S94Status>.case(
                        "failed",
                        payloads: [EnumPayloadTerm("code", code)]))
            }
        }
        Action("recover") {
            Switch(status.term) {
                Case(Term<S94Status>(.idle)) {
                    Assign(lastCode, Term(0))
                }
                Case(
                    "failed", binding: "code",
                    payload: status.term.payload("code", as: Int.self)
                ) { code in
                    Assign(lastCode, code)
                    Assign(status, Term<S94Status>(.idle))
                }
            }
        }
        Action("report", Param<S94Status>("next")) { next in
            Assign(status, next)
        }
        Invariant("small", lastCode >= -3 && lastCode <= 3)
    }
    let tla = try compile(source: statusSource, moduleName: "Status")
    #expect(tla.contains("[tag |-> \"failed\", code |->"))
    #expect(try tla == compile(model, moduleName: "Status"))
    #expect(try tla == compile(S94MacroJob.tlaModel, moduleName: "Status"))
    let result = try check(
        source: statusSource, moduleName: "Status", maxStates: 1000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
    #expect(
        try result == check(model, moduleName: "Status", maxStates: 1000))
    #expect(
        try result
            == check(S94MacroJob.tlaModel, moduleName: "Status", maxStates: 1000))
}

@ModelEnum
private enum S94MacroStatus: Hashable {
    case idle
    case failed(code: Int)
}

@Model
private struct S94MacroJob {
    var status: S94MacroStatus = .idle
    var lastCode = 0
    let initialFailure: S94MacroStatus = .failed(code: 1)

    mutating func fail(code: Int) {
        if status == .idle { status = .failed(code: code) }
    }

    mutating func recover() {
        switch status {
        case .idle:
            lastCode = 0
        case .failed(let code):
            lastCode = code
            status = .idle
        }
    }

    mutating func report(next: S94MacroStatus) {
        status = next
    }

    func small() -> Bool { lastCode >= -3 && lastCode <= 3 }
}

@Test func payloadEnumLiteralPatternAndEquality() throws {
    // A literal payload pattern matches only that payload;
    // it does not cover the case, so a default is required
    // for exhaustiveness. Equality distinguishes payloads.
    let source = """
        enum Status {
            case idle
            case failed(code: Int)
        }
        var status: Status = .failed(code: 2)
        var seen = 0
        func classify() {
            switch status {
            case .failed(2):
                seen = 2
            case .failed(let code):
                seen = code
            case .idle:
                seen = 0
            }
        }
        func bump() {
            if status == .failed(code: 2) { status = .failed(code: 3) }
        }
        func small() -> Bool { seen >= -3 && seen <= 3 }
        """
    let result = try check(
        source: source, moduleName: "Classify", maxStates: 100)
    // (failed(2), 0/2) and (failed(3), 0/2/3): bump moves
    // the payload, classify copies it into `seen`.
    #expect(result == .noViolationExhausted(exploredStates: 5))
}

@Test func payloadEnumBoundedParameter() throws {
    // `@bounded` narrows a payload-enum parameter to the
    // listed values, payloads included.
    let source = """
        enum Status {
            case idle
            case failed(code: Int)
        }
        var status: Status = .idle
        /// @bounded next [.idle, .failed(code: 5)]
        func report(next: Status) {
            status = next
        }
        func known() -> Bool {
            status == .idle || status == .failed(code: 5)
        }
        """
    let result = try check(
        source: source, moduleName: "Bounded", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 2))
    let tla = try compile(source: source, moduleName: "Bounded")
    #expect(tla.contains("[tag |-> \"failed\", code |-> 5]"))
}

@Test func payloadEnumDiagnostics() throws {
    // A payload case used without its payload, a wrong
    // label, a recursive payload, and `allCases` on a
    // payload enum are semantic errors naming the case.
    let missing = """
        enum Status { case idle; case failed(code: Int) }
        var status: Status = .failed
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: missing, moduleName: "Missing")
    }
    let wrongLabel = """
        enum Status { case idle; case failed(code: Int) }
        var status: Status = .failed(reason: 1)
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: wrongLabel, moduleName: "WrongLabel")
    }
    let recursive = """
        enum Tree { case leaf; case node(child: Tree) }
        var tree: Tree = .leaf
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: recursive, moduleName: "Recursive")
    }
    let allCases = """
        enum Status { case idle; case failed(code: Int) }
        var status: Status = .idle
        var count = 0
        func tally() { count = Status.allCases.count }
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: allCases, moduleName: "AllCases")
    }
}

@Test func payloadEnumInCollectionsAndOptional() throws {
    let source = """
        enum Status {
            case idle
            case failed(code: Int)
        }
        var history: [Status] = []
        var pending: Status? = nil
        func record(code: Int) {
            if history.count < 2 {
                history.append(.failed(code: code))
                pending = .failed(code: code)
            }
        }
        func clear() {
            if let current = pending {
                history = [current]
                pending = nil
            }
        }
        func small() -> Bool { history.count <= 2 }
        """
    let result = try check(
        source: source, moduleName: "History", maxStates: 100_000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
}

@Test func payloadEnumExampleExhaustsAndLintsClean() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Examples")
        .appendingPathComponent("payload-enum.swift")
    let source = try String(contentsOf: examples, encoding: .utf8)
    let result = try check(
        source: source, moduleName: "PayloadEnum", maxStates: 1000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
    #expect(try lint(source: source, moduleName: "PayloadEnum").isEmpty)
}
