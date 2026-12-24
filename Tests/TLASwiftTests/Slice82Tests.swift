import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Eighty-second slice: multiple conditions in one `if` (and
// mixed `guard` conditions), closing the slice-78 parity
// table's "multiple if conditions are unsupported everywhere"
// row. Conditions apply left to right with Swift's
// short-circuit order: a later condition is only evaluated on
// the path where every earlier one held, so it may read an
// optional binding an earlier condition introduced
// (`if let value = pending, value > 0`) without the nil path
// ever evaluating it. The spelling lowers to the nested
// `if` / `if let` the IR already has (the else body rides
// each failing path), so the same model written with several
// conditions, nested, in the DSL, or with the macros
// generates byte-identical TLA+ and identical check results.
// A mixed `guard` lowers to the sequential guards the macros
// already generated. `if var` / `guard var` stay unsupported
// in every frontend, with a diagnostic naming the fix instead
// of the macros silently reading the binding as a `let`.

private let multiIfSource = """
    var open = true
    var count = 0
    func step() {
        if open, count < 2 {
            count += 1
        } else {
            open = false
        }
    }
    func reopen() { open = true }
    func small() -> Bool { count <= 2 }
    """

@Model
private struct S82MacroMultiIf {
    var open = true
    var count = 0

    mutating func step() {
        if open, count < 2 {
            count += 1
        } else {
            open = false
        }
    }

    mutating func reopen() { open = true }

    func small() -> Bool { count <= 2 }
}

@Test func multiConditionIfMatchesNestedDSLAndMacros() throws {
    let nested = """
        var open = true
        var count = 0
        func step() {
            if open {
                if count < 2 {
                    count += 1
                } else {
                    open = false
                }
            } else {
                open = false
            }
        }
        func reopen() { open = true }
        func small() -> Bool { count <= 2 }
        """
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let open = Var("open", initial: true)
        Action("step") {
            If(open.term) {
                If(count < 2) {
                    Assign(count, count + 1)
                } else: {
                    Assign(open, Term(false))
                }
            } else: {
                Assign(open, Term(false))
            }
        }
        Action("reopen") {
            Assign(open, Term(true))
        }
        Invariant("small", count <= 2)
    }
    let tla = try compile(source: multiIfSource, moduleName: "Step")
    #expect(try tla == compile(source: nested, moduleName: "Step"))
    #expect(try tla == compile(model, moduleName: "Step"))
    #expect(
        try tla == compile(S82MacroMultiIf.tlaModel, moduleName: "Step"))
    #expect(
        try check(source: multiIfSource, moduleName: "Step", maxStates: 100)
            == check(model, moduleName: "Step", maxStates: 100))
    #expect(
        try check(source: multiIfSource, moduleName: "Step", maxStates: 100)
            == check(
                S82MacroMultiIf.tlaModel, moduleName: "Step", maxStates: 100))
}

private let ifLetConditionSource = """
    var pending: Int? = nil
    var total = 0
    func submit(amount: Int) { pending = amount }
    func add() {
        if let value = pending, value > 0 {
            total = value
            pending = nil
        } else {
            pending = nil
        }
    }
    func small() -> Bool { total <= 3 }
    """

@Model
private struct S82MacroIfLetCondition {
    var pending: Int? = nil
    var total = 0

    mutating func submit(amount: Int) { pending = amount }

    mutating func add() {
        if let value = pending, value > 0 {
            total = value
            pending = nil
        } else {
            pending = nil
        }
    }

    func small() -> Bool { total <= 3 }
}

@Test func ifLetThenConditionReadsTheBinding() throws {
    // The second condition reads the binding the first one
    // introduced. On the nil path it is never evaluated: the
    // check exhausts instead of crashing on the unwrap, in
    // every frontend.
    let nested = """
        var pending: Int? = nil
        var total = 0
        func submit(amount: Int) { pending = amount }
        func add() {
            if let value = pending {
                if value > 0 {
                    total = value
                    pending = nil
                } else {
                    pending = nil
                }
            } else {
                pending = nil
            }
        }
        func small() -> Bool { total <= 3 }
        """
    let model = TLAModel {
        let pending = Var<Int?>("pending", initial: nil)
        let total = Var("total", initial: 0)
        Action("submit", Param<Int>("amount")) { amount in
            Assign(pending, amount)
        }
        Action("add") {
            IfLet("value", pending.term) { value in
                If(value > 0) {
                    Assign(total, value)
                    Assign(pending, Term<Int?>(nil))
                } else: {
                    Assign(pending, Term<Int?>(nil))
                }
            } else: {
                Assign(pending, Term<Int?>(nil))
            }
        }
        Invariant("small", total <= 3)
    }
    let tla = try compile(source: ifLetConditionSource, moduleName: "Add")
    #expect(try tla == compile(source: nested, moduleName: "Add"))
    #expect(try tla == compile(model, moduleName: "Add"))
    #expect(
        try tla
            == compile(S82MacroIfLetCondition.tlaModel, moduleName: "Add"))
    let result = try check(
        source: ifLetConditionSource, moduleName: "Add", maxStates: 100)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
    #expect(
        try result == check(model, moduleName: "Add", maxStates: 100))
    #expect(
        try result
            == check(
                S82MacroIfLetCondition.tlaModel,
                moduleName: "Add", maxStates: 100))
}

@Test func conditionThenBindingThenCondition() throws {
    // Conditions and bindings interleave in either order, and
    // a second binding may read the first.
    let source = """
        var open = true
        var pending: Int? = nil
        var other: Int? = nil
        var total = 0
        func submit(amount: Int) { pending = amount }
        func submitOther(amount: Int) { other = amount }
        func add() {
            if open, let value = pending, let limit = other, value < limit {
                total = value
                pending = nil
            }
        }
        func small() -> Bool { total <= 3 }
        """
    let nested = """
        var open = true
        var pending: Int? = nil
        var other: Int? = nil
        var total = 0
        func submit(amount: Int) { pending = amount }
        func submitOther(amount: Int) { other = amount }
        func add() {
            if open {
                if let value = pending {
                    if let limit = other {
                        if value < limit {
                            total = value
                            pending = nil
                        }
                    }
                }
            }
        }
        func small() -> Bool { total <= 3 }
        """
    #expect(
        try compile(source: source, moduleName: "Add")
            == compile(source: nested, moduleName: "Add"))
    #expect(
        try check(source: source, moduleName: "Add", maxStates: 1000)
            == check(source: nested, moduleName: "Add", maxStates: 1000))
}

private let mixedGuardSource = """
    var pending: Int? = nil
    var open = true
    var total = 0
    func submit(amount: Int) { pending = amount }
    func add() {
        guard open, let value = pending, value > 0 else { return }
        total = value
        pending = nil
    }
    func small() -> Bool { total <= 3 }
    """

@Model
private struct S82MacroMixedGuard {
    var pending: Int? = nil
    var open = true
    var total = 0

    mutating func submit(amount: Int) { pending = amount }

    mutating func add() {
        guard open, let value = pending, value > 0 else { return }
        total = value
        pending = nil
    }

    func small() -> Bool { total <= 3 }
}

@Test func mixedGuardMatchesSequentialDSLAndMacros() throws {
    let sequential = """
        var pending: Int? = nil
        var open = true
        var total = 0
        func submit(amount: Int) { pending = amount }
        func add() {
            guard open else { return }
            guard let value = pending else { return }
            guard value > 0 else { return }
            total = value
            pending = nil
        }
        func small() -> Bool { total <= 3 }
        """
    let model = TLAModel {
        let open = Var("open", initial: true)
        let pending = Var<Int?>("pending", initial: nil)
        let total = Var("total", initial: 0)
        Action("submit", Param<Int>("amount")) { amount in
            Assign(pending, amount)
        }
        Action("add") {
            Guard(open.term)
            IfLet("value", pending.term) { value in
                Guard(value > 0)
                Assign(total, value)
                Assign(pending, Term<Int?>(nil))
            }
        }
        Invariant("small", total <= 3)
    }
    let tla = try compile(source: mixedGuardSource, moduleName: "Add")
    #expect(try tla == compile(source: sequential, moduleName: "Add"))
    #expect(try tla == compile(model, moduleName: "Add"))
    #expect(
        try tla == compile(S82MacroMixedGuard.tlaModel, moduleName: "Add"))
    #expect(
        try check(source: mixedGuardSource, moduleName: "Add", maxStates: 100)
            == check(model, moduleName: "Add", maxStates: 100))
}

@Model
private struct S82MacroIfLetNoElse {
    var pending: Int? = nil
    var total = 0

    mutating func submit(amount: Int) { pending = amount }

    mutating func add() {
        if let value = pending, value > 0 {
            total = value
            pending = nil
        }
    }

    func small() -> Bool { total <= 3 }
}

@Test func multiConditionIfLetWithoutElseStutters() throws {
    // Without an `else`, a failing condition does nothing --
    // the action still runs and stutters, as the source
    // frontend's `if let` does. It is not a `guard let`,
    // which disables the action; the macros used to generate
    // the guard form here. The DSL spells the empty else
    // explicitly to say the same thing.
    let source = """
        var pending: Int? = nil
        var total = 0
        func submit(amount: Int) { pending = amount }
        func add() {
            if let value = pending, value > 0 {
                total = value
                pending = nil
            }
        }
        func small() -> Bool { total <= 3 }
        """
    let model = TLAModel {
        let pending = Var<Int?>("pending", initial: nil)
        let total = Var("total", initial: 0)
        Action("submit", Param<Int>("amount")) { amount in
            Assign(pending, amount)
        }
        Action("add") {
            IfLet("value", pending.term) { value in
                If(value > 0) {
                    Assign(total, value)
                    Assign(pending, Term<Int?>(nil))
                }
            } else: {
            }
        }
        Invariant("small", total <= 3)
    }
    let tla = try compile(source: source, moduleName: "Add")
    #expect(try tla == compile(model, moduleName: "Add"))
    #expect(
        try tla == compile(S82MacroIfLetNoElse.tlaModel, moduleName: "Add"))
    #expect(
        try check(source: source, moduleName: "Add", maxStates: 100)
            == check(
                S82MacroIfLetNoElse.tlaModel, moduleName: "Add", maxStates: 100))
}

@Test func multiConditionErrorsAreClear() {
    // A non-Bool condition, wherever it stands.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            var open = true
            func step() {
                if count, open { count += 1 }
            }
            func small() -> Bool { count <= 2 }
            """, moduleName: "Step")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            var open = true
            func step() {
                if open, count { count += 1 }
            }
            func small() -> Bool { count <= 2 }
            """, moduleName: "Step")
    }
    // The shorthand binding stays unsupported in a list too.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var pending: Int? = nil
            var total = 0
            func add() {
                if pending != nil, let pending {
                    total = pending
                }
            }
            func small() -> Bool { total <= 3 }
            """, moduleName: "Add")
    }
    // Binding the same name twice: locals do not shadow.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var pending: Int? = nil
            var other: Int? = nil
            var total = 0
            func add() {
                if let value = pending, let value = other {
                    total = value
                }
            }
            func small() -> Bool { total <= 3 }
            """, moduleName: "Add")
    }
    // `if var` / `guard var`: unsupported, with the fix named.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var pending: Int? = nil
            var total = 0
            func add() {
                if var value = pending {
                    value += 1
                    total = value
                }
            }
            func small() -> Bool { total <= 3 }
            """, moduleName: "Add")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
            var pending: Int? = nil
            var total = 0
            func add() {
                guard var value = pending else { return }
                value += 1
                total = value
            }
            func small() -> Bool { total <= 3 }
            """, moduleName: "Add")
    }
    // A mixed guard whose else does not just return.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var pending: Int? = nil
            var total = 0
            func add() {
                guard let value = pending, value > 0 else {
                    total = 0
                    return
                }
                total = value
            }
            func small() -> Bool { total <= 3 }
            """, moduleName: "Add")
    }
}

@Test func multiConditionExampleExhausts() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Examples")
        .appendingPathComponent("multi-condition.swift")
    let source = try String(contentsOf: examples, encoding: .utf8)
    #expect(
        try check(source: source, moduleName: "MultiCondition", maxStates: 100)
            == .noViolationExhausted(exploredStates: 12))
}
