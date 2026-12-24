import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Ninety-ninth slice: `break` / `continue`, labelled and
// unlabelled, in `while` / `repeat`-`while` / `for` loops
// and `switch` (an unlabelled `break` in a switch inside a
// loop breaks the switch, as in Swift; a labelled one can
// break or continue an outer loop). Loops unroll at
// analysis time, so a jump is a path that exits the unroll
// at that depth (break) or proceeds to the next iteration
// without the rest of the body (continue); in a pure body
// the same jumps select the nested conditional's branch.
// `guard ... else { break }` / `{ continue }` work as in
// Swift. A jump with no enclosing loop or switch, an
// unknown label, `continue` to a switch label, and a label
// reused on an enclosing statement are diagnostics. The
// same model in the source frontend, the DSL (`Break` /
// `Continue`, `label:` on `While` / `ForEach` / `Switch`),
// and the macros generates byte-identical TLA+ and
// identical check results.

private let jumpSource = """
    var count = 0
    var total = 0
    var hits = 0
    var queue: [Int] = []
    func fill() {
        if count < 3 && total < 4 { count += 1 }
    }
    func drain() {
        while count > 0 {
            if count == 2 { break }
            total += count
            count -= 1
        }
    }
    func enqueue() {
        if queue.count < 2 && total < 4 { queue.append(count) }
    }
    func scan() {
        if total < 4 {
            var seen = 0
            for value in queue {
                if value == 0 { continue }
                seen += value
            }
            total += seen
        }
    }
    func classify() {
        if hits < 3 {
            search: for i in 1...3 {
                switch count {
                case 0: break
                case 1: continue search
                default:
                    hits += i
                    break search
                }
                hits += 10
            }
        }
    }
    func bounded() -> Bool { total <= 12 && hits <= 40 }
    """

@Test func breakContinueMatchDSLAndMacros() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let total = Var("total", initial: 0)
        let hits = Var("hits", initial: 0)
        let queue = Var<[Int]>("queue", initial: [])
        Declare(count)
        Declare(total)
        Declare(hits)
        Declare(queue)
        Action("fill") {
            If(count < 3 && total < 4) { Assign(count, count + 1) }
        }
        Action("drain") {
            While(count > 0) {
                If(count == 2) { Break() }
                Assign(total, total + count)
                Assign(count, count - 1)
            }
        }
        Action("enqueue") {
            If(queue.term.count < 2 && total < 4) {
                Append(queue, count.term)
            }
        }
        Action("scan") {
            If(total < 4) {
                Local("seen", Term(0), mutable: true) { seen in
                    ForEach("value", in: queue.term) { value in
                        If(value == 0) { Continue() }
                        AssignLocal("seen", seen + value)
                    }
                    Assign(total, total + seen)
                }
            }
        }
        Action("classify") {
            If(hits < 3) {
                ForEach("i", in: 1...3, label: "search") { i in
                    Switch(count.term) {
                        Case(Term(0)) { Break() }
                        Case(Term(1)) { Continue(label: "search") }
                        DefaultCase {
                            Assign(hits, hits + i)
                            Break(label: "search")
                        }
                    }
                    Assign(hits, hits + 10)
                }
            }
        }
        Invariant("bounded") {
            Return(total <= 12 && hits <= 40)
        }
    }
    let tla = try compile(source: jumpSource, moduleName: "Jump")
    #expect(try tla == compile(model, moduleName: "Jump"))
    #expect(try tla == compile(S99MacroJump.tlaModel, moduleName: "Jump"))
    let result = try check(
        source: jumpSource, moduleName: "Jump", maxStates: 100_000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
    #expect(try result == check(model, moduleName: "Jump", maxStates: 100_000))
    #expect(
        try result
            == check(S99MacroJump.tlaModel, moduleName: "Jump", maxStates: 100_000))
}

@Model
private struct S99MacroJump {
    var count = 0
    var total = 0
    var hits = 0
    var queue: [Int] = []

    mutating func fill() {
        if count < 3 && total < 4 { count += 1 }
    }

    mutating func drain() {
        while count > 0 {
            if count == 2 { break }
            total += count
            count -= 1
        }
    }

    mutating func enqueue() {
        if queue.count < 2 && total < 4 { queue.append(count) }
    }

    mutating func scan() {
        if total < 4 {
            var seen = 0
            for value in queue {
                if value == 0 { continue }
                seen += value
            }
            total += seen
        }
    }

    mutating func classify() {
        if hits < 3 {
            search: for i in 1...3 {
                switch count {
                case 0: break
                case 1: continue search
                default:
                    hits += i
                    break search
                }
                hits += 10
            }
        }
    }

    func bounded() -> Bool { total <= 12 && hits <= 40 }
}

@Test func breakAndContinueOutcomes() throws {
    // Hand-computed outcomes: each action is deterministic
    // and stutters once done, so the explored count is the
    // initial state plus each distinct successor.
    // drain: count 3 -> total += 3, count 2, break. Then
    // drain breaks at once (stutter). 2 states.
    let drain = """
        var count = 3
        var total = 0
        func drain() {
            while count > 0 {
                if count == 2 { break }
                total += count
                count -= 1
            }
        }
        func ok() -> Bool { total == 0 || (count == 2 && total == 3) }
        """
    #expect(
        try check(source: drain, moduleName: "D", maxStates: 100)
            == .noViolationExhausted(exploredStates: 2))
    // continue skips the rest of the body: 1 + 3 = 4, once.
    let skip = """
        var total = 0
        var done = false
        func run() {
            if !done {
                done = true
                for i in 1...3 {
                    if i == 2 { continue }
                    total += i
                }
            }
        }
        func ok() -> Bool { total == 0 || total == 4 }
        """
    #expect(
        try check(source: skip, moduleName: "S", maxStates: 100)
            == .noViolationExhausted(exploredStates: 2))
    // A labelled break exits the outer loop from the inner
    // one; a labelled continue restarts the outer loop.
    // Outer i=1: inner j=1 hits += 1, j=2 continue outer.
    // Outer i=2: inner j=1 hits += 1, j=2 break outer.
    // hits == 2, once.
    let labelled = """
        var hits = 0
        var done = false
        func run() {
            if !done {
                done = true
                outer: for i in 1...3 {
                    for j in 1...3 {
                        if j == 2 && i == 1 { continue outer }
                        if j == 2 { break outer }
                        hits += 1
                    }
                }
            }
        }
        func ok() -> Bool { hits == 0 || hits == 2 }
        """
    #expect(
        try check(source: labelled, moduleName: "L", maxStates: 100)
            == .noViolationExhausted(exploredStates: 2))
    // guard else { break } / { continue }, and continue in
    // repeat-while goes to the condition check.
    // count 3: repeat { count -= 1; guard count != 2 else
    // { continue }; total += 10 } while count > 0
    // -> count 2 continue, count 1 total 10, count 0
    // total 20, exit. 2 states.
    let guarded = """
        var count = 3
        var total = 0
        func run() {
            if count > 0 {
                repeat {
                    count -= 1
                    guard count != 2 else { continue }
                    total += 10
                } while count > 0
            }
        }
        func ok() -> Bool { total == 0 || total == 20 }
        """
    #expect(
        try check(source: guarded, moduleName: "G", maxStates: 100)
            == .noViolationExhausted(exploredStates: 2))
    // guard else { break } in a dynamic-array loop stops
    // at the first zero: seen == 2 + 1.
    let scan = """
        var queue = [2, 1, 0, 3]
        var seen = 0
        var done = false
        func run() {
            if !done {
                done = true
                for value in queue {
                    guard value != 0 else { break }
                    seen += value
                }
            }
        }
        func ok() -> Bool { seen == 0 || seen == 3 }
        """
    #expect(
        try check(source: scan, moduleName: "Q", maxStates: 100)
            == .noViolationExhausted(exploredStates: 2))
    // A pure body: continue in a for loop, break out of a
    // switch with a label, returning after the loop.
    let pure = """
        var count = 2
        func bump() {
            if count < 3 { count += 1 }
        }
        func ok() -> Bool {
            var sum = 0
            check: for i in 1...4 {
                if i == 2 { continue }
                switch count {
                case 0: break check
                default: sum += i
                }
            }
            return sum <= 8
        }
        """
    #expect(
        try check(source: pure, moduleName: "P", maxStates: 100)
            == .noViolationExhausted(exploredStates: 2))
}

@Test func jumpDiagnostics() throws {
    func error(_ source: String) -> String {
        do {
            _ = try compile(source: source, moduleName: "E")
            return ""
        } catch {
            return "\(error)"
        }
    }
    #expect(error("""
        var count = 0
        func run() { break }
        """).contains("'break'"))
    #expect(error("""
        var count = 0
        func run() { continue }
        """).contains("'continue'"))
    #expect(error("""
        var count = 0
        func run() {
            while count > 0 { break nowhere }
        }
        """).contains("nowhere"))
    #expect(error("""
        var count = 0
        func run() {
            pick: switch count {
            case 0: continue pick
            default: count = 1
            }
        }
        """).contains("continue"))
    #expect(error("""
        var count = 0
        func run() {
            outer: while count > 0 {
                outer: while count > 1 { break outer }
                count -= 1
            }
        }
        """).contains("outer"))
    #expect(error("""
        var count = 0
        func ok() -> Bool {
            break
        }
        """).contains("'break'"))
    // A label on an 'if' is not a jump target here.
    #expect(!error("""
        var count = 0
        func run() {
            check: if count > 0 { count -= 1 }
        }
        """).isEmpty)
}

@Test func jumpExample() throws {
    let url = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples/break-continue.swift")
    let source = try String(contentsOf: url, encoding: .utf8)
    let result = try check(
        source: source, moduleName: "BreakContinue", maxStates: 100_000)
    guard case .noViolationExhausted = result else {
        Issue.record("example did not exhaust: \(result)")
        return
    }
    #expect(try lint(source: source, moduleName: "BreakContinue").isEmpty)
}
