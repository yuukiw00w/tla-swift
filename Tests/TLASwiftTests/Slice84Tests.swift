import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Eighty-fourth slice: a readable handle for a record view.
// The source frontend reads a record view as a computed
// operator, but its fields could not be read at all: the
// operator was typed `[String: Int]` with an empty key
// domain, so `view["count"]` named a key outside the domain
// and `view.count` was read as a collection member. The DSL
// `View(fields:)` component and the macro `@View` record
// likewise produced no handle another component could read
// (the parity table's record-view row). A record view is now
// typed by its fields, each field keeps its own type, and
// every frontend reads a field the same way: `view.count` /
// `view["count"]` in the source frontend, a `RecordView`
// handle's dynamic member (or `field(_:as:)`) in the DSL,
// and the cast subscript real Swift requires for a
// `[String: Any]` read in the macros
// (`view["count"] as? Int ?? 0`). All three generate
// byte-identical TLA+ (`view.count`) and identical check
// results; an unknown field or a field read at the wrong
// type is a semantic error naming the fields, never a
// silent misreading.

private let recordViewSource = """
    struct M {
        var count = 0
        var nonce = false
        mutating func commit(flag: Bool) {
            guard count < 2 else { return }
            count += 1
            nonce = flag
        }
        /// @view
        var view: [String: Any] { ["count": count, "open": !nonce] }
        func bounded() -> Bool { view.count <= 2 }
        func openMatches() -> Bool { view["open"] == !nonce }
    }
    """

@Test func dslRecordViewHandleMatchesSource() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let nonce = Var("nonce", initial: false)
        let view = RecordView("view", fields: [
            MappingField("count", count),
            MappingField("open", !nonce),
        ])
        Action("commit", Param<Bool>("flag")) { flag in
            Guard(count < 2)
            Assign(count, count + 1)
            Assign(nonce, flag)
        }
        Declare(view)
        Invariant("bounded", view.count <= 2)
        Invariant("openMatches", view.field("open", as: Bool.self) == !nonce)
    }
    let tla = try compile(model, moduleName: "RecordView")
    let sourceTLA = try compile(
        source: recordViewSource, moduleName: "RecordView")
    #expect(tla == sourceTLA)
    #expect(tla.contains("view == [count |-> count, open |-> ~nonce]"))
    #expect(tla.contains("bounded == view.count <= 2"))
    #expect(tla.contains("openMatches == view.open = ~nonce"))
    // The projection keeps both fields, so the nonce still
    // splits states: (0, open), (1, open/closed),
    // (2, open/closed).
    #expect(
        try check(model, moduleName: "RecordView", maxStates: 100)
            == .noViolationExhausted(exploredStates: 5))
    #expect(
        try check(source: recordViewSource, moduleName: "RecordView",
                  maxStates: 100)
            == .noViolationExhausted(exploredStates: 5))
}

@Model
private struct S84MacroRecordView {
    var count = 0
    var nonce = false

    mutating func commit(flag: Bool) {
        guard count < 2 else { return }
        count += 1
        nonce = flag
    }

    @View
    var view: [String: Any] { ["count": count, "open": !nonce] }

    func bounded() -> Bool { (view["count"] as? Int ?? 0) <= 2 }
    func openMatches() -> Bool {
        (view["open"] as? Bool ?? false) == !nonce
    }
}

@Test func macroRecordViewHandleMatchesSource() throws {
    let tla = try compile(S84MacroRecordView.tlaModel, moduleName: "RecordView")
    let sourceTLA = try compile(
        source: recordViewSource, moduleName: "RecordView")
    #expect(tla == sourceTLA)
    #expect(
        try check(S84MacroRecordView.tlaModel, moduleName: "RecordView",
                  maxStates: 100)
            == .noViolationExhausted(exploredStates: 5))
}

@Model
private struct S84MacroRecordViewFunction {
    var count = 0
    var nonce = false

    mutating func commit(flag: Bool) {
        guard count < 2 else { return }
        count += 1
        nonce = flag
    }

    @View
    func view() -> [String: Any] { ["count": count, "open": !nonce] }

    func bounded() -> Bool { (view()["count"] as? Int ?? 0) <= 2 }
    func openMatches() -> Bool {
        (view()["open"] as? Bool ?? false) == !nonce
    }
}

@Test func macroRecordViewFunctionMatchesSource() throws {
    let tla = try compile(
        S84MacroRecordViewFunction.tlaModel, moduleName: "RecordView")
    let sourceTLA = try compile(
        source: recordViewSource, moduleName: "RecordView")
    #expect(tla == sourceTLA)
}

@Test func recordViewFieldReadErrorsNameTheFields() throws {
    // An unknown field, in the source frontend and through
    // the DSL handle alike.
    let unknownSource = recordViewSource.replacingOccurrences(
        of: "view.count", with: "view.total")
    #expect(throws: TLAError.self) {
        try compile(source: unknownSource, moduleName: "RecordView")
    }
    do {
        _ = try compile(source: unknownSource, moduleName: "RecordView")
        Issue.record("expected an unknown-field error")
    } catch let error {
        #expect("\(error)".contains("total"))
        #expect("\(error)".contains("count"))
    }
    let unknownModel = TLAModel {
        let count = Var("count", initial: 0)
        let view = RecordView("view", fields: [
            MappingField("count", count),
        ])
        Action("inc") { Assign(count, count + 1) }
        Declare(view)
        Invariant("bounded", view.total <= 2)
    }
    #expect(throws: TLAError.self) {
        try compile(unknownModel, moduleName: "RecordView")
    }
    // A field read at the wrong type: `open` is Bool.
    let wrongTypeSource = recordViewSource.replacingOccurrences(
        of: "view.count <= 2", with: "view.open <= 2")
    #expect(throws: TLAError.self) {
        try compile(source: wrongTypeSource, moduleName: "RecordView")
    }
    let wrongTypeModel = TLAModel {
        let count = Var("count", initial: 0)
        let nonce = Var("nonce", initial: false)
        let view = RecordView("view", fields: [
            MappingField("count", count),
            MappingField("open", !nonce),
        ])
        Action("inc") { Assign(count, count + 1) }
        Declare(view)
        Invariant("bounded", view.field("open", as: Int.self) <= 2)
    }
    #expect(throws: TLAError.self) {
        try compile(wrongTypeModel, moduleName: "RecordView")
    }
}

@Test func recordViewFieldInvariantProves() throws {
    // The field read reaches the prover as the record
    // selection it is: `view.count <= 2` is inductive given
    // the guard, with the view operator expanded.
    // (`openMatches` is a Bool equality, outside the linear
    // fragment with or without a record view, so the proof
    // selects the linear invariant.)
    let result = try prove(
        source: recordViewSource, moduleName: "RecordView",
        invariants: ["bounded"])
    guard case .proved = result else {
        Issue.record("expected proved, got \(result)")
        return
    }
}

@Test func recordViewExampleExhausts() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Examples")
        .appendingPathComponent("record-view.swift")
    let source = try String(contentsOf: examples, encoding: .utf8)
    #expect(
        try check(
            source: source, moduleName: "RecordView", maxStates: 100)
            == .noViolationExhausted(exploredStates: 5))
}
