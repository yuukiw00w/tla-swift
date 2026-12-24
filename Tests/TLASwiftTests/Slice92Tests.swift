import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Ninety-second slice: `while` and `repeat`-`while` loops.
// A loop unrolls at analysis time, as `for` does over its
// finite sequence: each iteration is a branch on the
// condition clauses (Bool expressions and `while let`
// bindings, applied left to right as in `if`), so an action
// gets one path per exit depth and a pure body gets the
// nested conditional it means. The unrolling is capped;
// a loop that still has not exited at the cap crashes the
// check with a message naming the limit, instead of
// silently truncating the transitions (which could hide a
// violation) or disabling the action. The same model in the
// source frontend, the DSL (`While` / `WhileLet` /
// `RepeatWhile`), and the macros generates byte-identical
// TLA+ and identical check results. `break` / `continue`
// stay diagnostics, as do non-Bool conditions and
// `while let` over a non-optional.

private let whileSource = """
    var count = 0
    var total = 0
    var pending: Int? = nil
    func fill() {
        if count < 3 && total < 6 { count += 1 }
    }
    func drain() {
        while count > 0 {
            let step = count
            total += step
            count -= 1
        }
    }
    func submit() {
        if pending == nil {
            if total < 6 { pending = 2 }
        }
    }
    func consume() {
        while let value = pending {
            total += value
            pending = nil
        }
    }
    func reset() {
        if count > 0 {
            repeat {
                count -= 1
            } while count > 0
        }
    }
    func small() -> Bool {
        var remaining = count
        var sum = total
        while remaining > 0 {
            sum += remaining
            remaining -= 1
        }
        return sum <= 14
    }
    """

@Test func whileLoopsMatchDSLAndMacros() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let total = Var("total", initial: 0)
        let pending = Var<Int?>("pending", initial: nil)
        Declare(count)
        Declare(total)
        Declare(pending)
        Action("fill") {
            If(count < 3 && total < 6) { Assign(count, count + 1) }
        }
        Action("drain") {
            While(count > 0) {
                Local("step", count.term) { step in
                    Assign(total, total + step)
                    Assign(count, count - 1)
                }
            }
        }
        Action("submit") {
            If(pending.term == Term<Int?>(nil)) {
                If(total < 6) { Assign(pending, Term(2)) }
            }
        }
        Action("consume") {
            WhileLet("value", pending.term) { value in
                Assign(total, total + value)
                Assign(pending, Term<Int?>(nil))
            }
        }
        Action("reset") {
            If(count > 0) {
                RepeatWhile(count > 0) {
                    Assign(count, count - 1)
                }
            }
        }
        Invariant("small") {
            Local("remaining", count.term, mutable: true) { remaining in
                Local("sum", total.term, mutable: true) { sum in
                    While(remaining > 0) {
                        AssignLocal("sum", sum + remaining)
                        AssignLocal("remaining", remaining - 1)
                    }
                    Return(sum <= 14)
                }
            }
        }
    }
    let tla = try compile(source: whileSource, moduleName: "Drain")
    #expect(try tla == compile(model, moduleName: "Drain"))
    #expect(try tla == compile(S92MacroDrain.tlaModel, moduleName: "Drain"))
    let result = try check(
        source: whileSource, moduleName: "Drain", maxStates: 1000)
    #expect(result == .noViolationExhausted(exploredStates: 68))
    #expect(try result == check(model, moduleName: "Drain", maxStates: 1000))
    #expect(
        try result
            == check(S92MacroDrain.tlaModel, moduleName: "Drain", maxStates: 1000))
}

@Model
private struct S92MacroDrain {
    var count = 0
    var total = 0
    var pending: Int? = nil

    mutating func fill() {
        if count < 3 && total < 6 { count += 1 }
    }

    mutating func drain() {
        while count > 0 {
            let step = count
            total += step
            count -= 1
        }
    }

    mutating func submit() {
        if pending == nil {
            if total < 6 { pending = 2 }
        }
    }

    mutating func consume() {
        while let value = pending {
            total += value
            pending = nil
        }
    }

    mutating func reset() {
        if count > 0 {
            repeat {
                count -= 1
            } while count > 0
        }
    }

    func small() -> Bool {
        var remaining = count
        var sum = total
        while remaining > 0 {
            sum += remaining
            remaining -= 1
        }
        return sum <= 14
    }
}

@Test func whileMultiClauseConditions() throws {
    // Several clauses apply left to right, as in `if`: a
    // later clause reads an earlier binding and is only
    // evaluated where the earlier clauses held.
    let source = """
        var count = 0
        var total = 0
        var pending: Int? = nil
        var open = true
        func fill() {
            if count < 3 && total < 6 { count += 1 }
        }
        func submit() {
            if pending == nil {
                if total < 6 { pending = 2 }
            }
        }
        func toggle() { open = !open }
        func drain() {
            while open, count > 0 {
                total += count
                count -= 1
            }
        }
        func consume() {
            while let value = pending, value > 0 {
                total += value
                pending = nil
            }
        }
        func small() -> Bool { total <= 14 }
        """
    let result = try check(
        source: source, moduleName: "Drain", maxStates: 1000)
    #expect(result == .noViolationExhausted(exploredStates: 136))
    // The binding-plus-condition spelling is also the
    // macros' `WhileLet` with extra conditions, so the
    // macro model checks identically.
    #expect(
        try result
            == check(S92MacroMulti.tlaModel, moduleName: "Drain", maxStates: 1000))
    #expect(
        try compile(source: source, moduleName: "Drain")
            == compile(S92MacroMulti.tlaModel, moduleName: "Drain"))
}

@Model
private struct S92MacroMulti {
    var count = 0
    var total = 0
    var pending: Int? = nil
    var open = true

    mutating func fill() {
        if count < 3 && total < 6 { count += 1 }
    }

    mutating func submit() {
        if pending == nil {
            if total < 6 { pending = 2 }
        }
    }

    mutating func toggle() { open = !open }

    mutating func drain() {
        while open, count > 0 {
            total += count
            count -= 1
        }
    }

    mutating func consume() {
        while let value = pending, value > 0 {
            total += value
            pending = nil
        }
    }

    func small() -> Bool { total <= 14 }
}

@Test func whileExceedingUnrollCapCrashes() throws {
    // A loop that has not exited at the unroll cap is a
    // crash with a trace, never a silently truncated or
    // disabled action: `spin` would run forever, so the
    // check fails instead of passing on the truncated
    // transitions.
    let source = """
        var count = 0
        func spin() {
            while count >= 0 {
                count += 1
            }
        }
        func small() -> Bool { count <= 3 }
        """
    let result = try check(
        source: source, moduleName: "Spin", maxStates: 1000)
    guard case .crashed(let crash) = result else {
        Issue.record("expected a crash, got \(result)")
        return
    }
    #expect(crash.message.contains("while"))
    #expect(crash.message.contains("unroll"))
    // The same in a predicate: an invariant whose loop
    // never exits crashes where it is evaluated.
    let predicate = """
        var count = 0
        func step() {
            if count < 3 { count += 1 }
        }
        func small() -> Bool {
            var n = count
            while n >= 0 {
                n += 1
            }
            return true
        }
        """
    let predicateResult = try check(
        source: predicate, moduleName: "Spin", maxStates: 1000)
    guard case .crashed(let predicateCrash) = predicateResult else {
        Issue.record("expected a crash, got \(predicateResult)")
        return
    }
    #expect(predicateCrash.message.contains("while"))
}

@Test func whileLoopErrorsAreClear() {
    // A non-Bool condition.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func drain() {
                while count {
                    count -= 1
                }
            }
            func small() -> Bool { count <= 3 }
            """, moduleName: "Drain")
    }
    // `while let` over a non-optional.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func drain() {
                while let value = count {
                    count -= value
                }
            }
            func small() -> Bool { count <= 3 }
            """, moduleName: "Drain")
    }
    // `break` / `continue` stay diagnostics with guidance.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func drain() {
                while count > 0 {
                    if count == 1 { break }
                    count -= 1
                }
            }
            func small() -> Bool { count <= 3 }
            """, moduleName: "Drain")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func drain() {
                while count > 0 {
                    count -= 1
                    continue
                }
            }
            func small() -> Bool { count <= 3 }
            """, moduleName: "Drain")
    }
    // A repeat-while without its condition.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func drain() {
                repeat {
                    count -= 1
                }
            }
            func small() -> Bool { count <= 3 }
            """, moduleName: "Drain")
    }
}

@Test func whileLoopsExampleExhausts() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Examples")
        .appendingPathComponent("while-loops.swift")
    let source = try String(contentsOf: examples, encoding: .utf8)
    #expect(
        try check(
            source: source, moduleName: "WhileLoops",
            maxStates: 1000)
            == .noViolationExhausted(exploredStates: 68))
}
