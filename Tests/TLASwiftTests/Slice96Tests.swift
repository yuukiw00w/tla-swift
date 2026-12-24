import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Ninety-sixth slice: enum raw values and tuples. An
// `Int` / `String` raw enum keeps the plain-case domain
// and TLA+ spelling; `rawValue` reads the declared (or
// Swift-implicit) raw value and `init?(rawValue:)` is the
// optional case with that raw value, or nil. A tuple is a
// finite record value (`[arg1 |-> ..., arg2 |-> ...]` in
// TLA+, labels kept for access), so it can be state, a
// local, a parameter, and a helper result in every
// frontend. The same model in the source frontend, the
// DSL (`Tuple2`), and the macros generates byte-identical
// TLA+ and identical check results.

private let rawTupleSource = """
    enum Priority: Int, CaseIterable {
        case low = 1
        case normal
        case high = 5
    }
    var priority: Priority = .low
    var pair: (count: Int, ready: Bool) = (count: 0, ready: false)
    var seen = 0
    func setPriority(raw: Int) {
        if let next = Priority(rawValue: raw) {
            priority = next
        }
    }
    func setPair(next: (count: Int, ready: Bool)) {
        pair = next
        seen = pair.count + priority.rawValue
    }
    func bump() {
        if pair.0 < 3 {
            pair.0 += 1
            pair.ready = true
        }
    }
    var describe: (count: Int, ready: Bool) {
        let local: (count: Int, ready: Bool) = pair
        return (count: local.0, ready: local.ready)
    }
    func small() -> Bool {
        pair.count <= 10 && seen <= 15
            && describe.count == pair.count
    }
    """

private enum S96Priority: Int, ModelEnum {
    case low = 1
    case normal
    case high = 5
}

@Test func rawEnumAndTupleMatchDSLAndMacros() throws {
    let pair = Var<Tuple2<Int, Bool>>(
        "pair", initial: Tuple2(0, false))
    let priority = Var<S96Priority>("priority", initial: .low)
    let seen = Var("seen", initial: 0)
    let describe = Derived<Tuple2<Int, Bool>>(
        "describe", TupleTerm(pair.term.first, pair.term.second))
    let model = TLAModel {
        Declare(priority)
        Declare(pair)
        Declare(seen)
        Action("setPriority", Param<Int>("raw")) { raw in
            IfLet("next", Term<S96Priority>.fromRawValue(raw)) { next in
                Assign(priority, next)
            }
        }
        Action(
            "setPair",
            Param<Tuple2<Int, Bool>>("next")
        ) { next in
            Assign(pair, next)
            Assign(seen, pair.term.first + priority.term.rawValue)
        }
        Action("bump") {
            If(pair.term.first < 3) {
                AssignField(pair, "arg1", pair.term.first + Term(1))
                AssignField(pair, "arg2", Term(true))
            }
        }
        Declare(describe)
        Invariant(
            "small",
            pair.term.first <= 10 && seen.term <= 15
                && describe.term.first == pair.term.first)
    }
    let tla = try compile(source: rawTupleSource, moduleName: "RawTuple")
    #expect(tla.contains("[arg1 |-> 0, arg2 |-> FALSE]"))
    let dslTLA = try compile(model, moduleName: "RawTuple")
    let macroTLA = try compile(S96MacroJob.tlaModel, moduleName: "RawTuple")
    #expect(tla == dslTLA)
    #expect(tla == macroTLA)
    let result = try check(
        source: rawTupleSource, moduleName: "RawTuple", maxStates: 100_000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
    #expect(
        try result == check(model, moduleName: "RawTuple", maxStates: 100_000))
    #expect(
        try result
            == check(S96MacroJob.tlaModel, moduleName: "RawTuple", maxStates: 100_000))
}

@ModelEnum
private enum S96MacroPriority: Int {
    case low = 1
    case normal
    case high = 5
}

@Model
private struct S96MacroJob {
    var priority: S96MacroPriority = .low
    var pair: (count: Int, ready: Bool) = (count: 0, ready: false)
    var seen = 0

    mutating func setPriority(raw: Int) {
        if let next = S96MacroPriority(rawValue: raw) {
            priority = next
        }
    }

    mutating func setPair(next: (count: Int, ready: Bool)) {
        pair = next
        seen = pair.count + priority.rawValue
    }

    mutating func bump() {
        if pair.0 < 3 {
            pair.0 += 1
            pair.ready = true
        }
    }

    var describe: (count: Int, ready: Bool) {
        let local: (count: Int, ready: Bool) = pair
        return (count: local.0, ready: local.ready)
    }

    func small() -> Bool {
        pair.count <= 10 && seen <= 15
            && describe.count == pair.count
    }
}

@Test func rawEnumImplicitValuesAndStringRaw() throws {
    let source = """
        enum Offset: Int {
            case below = -2
            case here
            case above
        }
        enum Mode: String {
            case idle
            case running = "run"
        }
        var offset: Offset = .below
        var mode: Mode = .idle
        var code = 0
        var label = ""
        func advance() {
            if offset == .below { offset = .here }
            else if offset == .here { offset = .above }
            code = offset.rawValue
            label = mode.rawValue
        }
        func restore(raw: String) {
            if let next = Mode(rawValue: raw) { mode = next }
        }
        func expected() -> Bool {
            code >= -2 && code <= 0
                && (label == "" || label == "idle" || label == "run")
                && Offset.allCases.count == 3
        }
        """
    let result = try check(
        source: source, moduleName: "RawValues", maxStates: 1000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
}

@Test func tupleLocalParameterReturnAndEquality() throws {
    let source = """
        var pair: (Int, Bool) = (0, false)
        var total = 0
        func combine(
            left: (value: Int, flag: Bool),
            right: (Int, Bool)
        ) -> (sum: Int, both: Bool) {
            return (
                sum: left.value + right.0,
                both: left.flag && right.1)
        }
        func apply(next: (Int, Bool)) {
            var local = next
            local.0 += 1
            pair = local
            total = combine(left: pair, right: next).sum
        }
        func expected() -> Bool {
            pair == pair && total <= 20
        }
        """
    let result = try check(
        source: source, moduleName: "Tuples", maxStates: 100_000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
}

@Test func rawEnumAndTupleDiagnostics() throws {
    let duplicateRaw = """
        enum Priority: Int { case low = 1; case alsoLow = 1 }
        var priority: Priority = .low
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: duplicateRaw, moduleName: "DuplicateRaw")
    }

    let payloadRaw = """
        enum Status: Int { case idle = 0; case failed(code: Int) }
        var status: Status = .idle
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: payloadRaw, moduleName: "PayloadRaw")
    }

    let doubleRaw = """
        enum Ratio: Double { case half = 0.5 }
        var ratio: Ratio = .half
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: doubleRaw, moduleName: "DoubleRaw")
    }

    let plainRawValue = """
        enum Phase { case idle; case running }
        var phase: Phase = .idle
        var code = 0
        func read() { code = phase.rawValue }
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: plainRawValue, moduleName: "PlainRawValue")
    }

    let wrongArity = """
        var pair: (Int, Bool) = (0, false, true)
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: wrongArity, moduleName: "WrongArity")
    }

    let unknownField = """
        var pair: (count: Int, ready: Bool) = (0, false)
        var seen = 0
        func read() { seen = pair.total }
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: unknownField, moduleName: "UnknownField")
    }

    let emptyTuple = """
        var pair: () = ()
        func known() -> Bool { true }
        """
    #expect(throws: TLAError.self) {
        try compile(source: emptyTuple, moduleName: "EmptyTuple")
    }
}

@Test func rawEnumTupleExampleExhaustsAndLintsClean() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("raw-enum-tuple.swift")
    let source = try String(contentsOf: examples, encoding: .utf8)
    let result = try check(
        source: source, moduleName: "RawEnumTuple", maxStates: 100_000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
    #expect(try lint(source: source, moduleName: "RawEnumTuple").isEmpty)
}
