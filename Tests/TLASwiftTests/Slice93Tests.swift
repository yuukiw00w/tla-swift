import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Ninety-third slice: dynamic-array iteration. A `for` over
// a state array unrolls at analysis time, as `while` does:
// each index is a branch on the length condition against
// the array as it stood at loop entry (Swift evaluates the
// sequence once), so mutating the array in the body changes
// neither what is iterated nor how many iterations run. The
// unrolling is capped at 100 iterations; an array longer
// than the cap crashes the check with a message naming the
// limit instead of silently truncating the iteration
// (which could hide a violation) or disabling the action.
// A dynamic set keeps branching over every order in an
// action and stays an error in a pure body, and a
// dictionary stays an error: their order is unspecified,
// so no single length condition can spell them. The same
// model in the source frontend, the DSL (`ForEach` over an
// array term), and the macros generates byte-identical
// TLA+ and identical check results.

private let queueSource = """
    var queue: [Int] = []
    var total = 0
    func enqueue() {
        if queue.count < 3 && total < 3 { queue.append(1) }
    }
    func sumAll() {
        var sum = 0
        for value in queue {
            sum += value
        }
        total = sum
    }
    func drain() {
        for value in queue {
            total += value
            queue = []
        }
    }
    func small() -> Bool {
        var sum = 0
        for value in queue {
            sum += value
        }
        return sum <= 3 && total <= 6
    }
    """

@Test func dynamicArrayIterationMatchesDSLAndMacros() throws {
    let model = TLAModel {
        let queue = Var<[Int]>("queue", initial: [])
        let total = Var("total", initial: 0)
        Declare(queue)
        Declare(total)
        Action("enqueue") {
            If(queue.term.count < 3 && total < 3) { Append(queue, Term(1)) }
        }
        Action("sumAll") {
            Local("sum", Term(0), mutable: true) { sum in
                ForEach("value", in: queue.term) { value in
                    AssignLocal("sum", sum + value)
                }
                Assign(total, sum)
            }
        }
        Action("drain") {
            ForEach("value", in: queue.term) { value in
                Assign(total, total + value)
                Assign(queue, Term<[Int]>([]))
            }
        }
        Invariant("small") {
            Local("sum", Term(0), mutable: true) { sum in
                ForEach("value", in: queue.term) { value in
                    AssignLocal("sum", sum + value)
                }
                Return(sum <= 3 && total <= 6)
            }
        }
    }
    let tla = try compile(source: queueSource, moduleName: "QueueSum")
    #expect(try tla == compile(model, moduleName: "QueueSum"))
    #expect(try tla == compile(S93MacroQueue.tlaModel, moduleName: "QueueSum"))
    let result = try check(
        source: queueSource, moduleName: "QueueSum", maxStates: 1000)
    #expect(result == .noViolationExhausted(exploredStates: 17))
    #expect(
        try result == check(model, moduleName: "QueueSum", maxStates: 1000))
    #expect(
        try result
            == check(S93MacroQueue.tlaModel, moduleName: "QueueSum", maxStates: 1000))
}

@Model
private struct S93MacroQueue {
    var queue: [Int] = []
    var total = 0

    mutating func enqueue() {
        if queue.count < 3 && total < 3 { queue.append(1) }
    }

    mutating func sumAll() {
        var sum = 0
        for value in queue {
            sum += value
        }
        total = sum
    }

    mutating func drain() {
        for value in queue {
            total += value
            queue = []
        }
    }

    func small() -> Bool {
        var sum = 0
        for value in queue {
            sum += value
        }
        return sum <= 3 && total <= 6
    }
}

@Test func dynamicArrayIterationSnapshotsAtEntry() throws {
    // Swift evaluates the sequence once: appending in the
    // body does not extend the iteration, and clearing the
    // array does not shorten it. `grow` doubles the queue
    // (bounded by the guard) while counting the snapshot's
    // length into `seen`; if the iteration followed the
    // growing array, `seen` would outrun the invariant.
    let source = """
        var queue: [Int] = [1]
        var seen = 0
        func grow() {
            if queue.count < 3 {
                for value in queue {
                    queue.append(value)
                    seen += 1
                }
            }
        }
        func small() -> Bool { seen <= 3 && queue.count <= 4 }
        """
    let result = try check(
        source: source, moduleName: "Grow", maxStates: 1000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
}

@Test func dynamicArrayIterationBodyGuardsAndReturn() throws {
    // Guards the body itself branches on survive the
    // length-guard simplification, and a body that returns
    // early exits the loop at that depth: `firstPositive`
    // stops at the first positive element, so `total`
    // never accumulates past it.
    let source = """
        var queue: [Int] = []
        var total = 0
        func enqueue() {
            if queue.count < 3 && total < 3 { queue.append(total - 1) }
        }
        func firstPositive() {
            for value in queue {
                if value > 0 {
                    total += value
                    return
                }
            }
            total = 0
        }
        func small() -> Bool { total <= 3 }
        """
    let result = try check(
        source: source, moduleName: "FirstPositive", maxStates: 1000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
}

@Test func dynamicArrayIterationPastCapCrashes() throws {
    // An array longer than the unroll cap is a crash with a
    // trace, never a silently truncated iteration: the
    // 101st element is never read, so the check fails
    // instead of passing on the truncated transitions.
    let elements = Array(repeating: "0", count: 101)
        .joined(separator: ", ")
    let source = """
        var queue: [Int] = [\(elements)]
        var total = 0
        func sumAll() {
            for value in queue {
                total += value
            }
        }
        func small() -> Bool { total <= 1 }
        """
    let result = try check(
        source: source, moduleName: "LongQueue", maxStates: 1000)
    guard case .crashed(let crash) = result else {
        Issue.record("expected a crash, got \(result)")
        return
    }
    #expect(crash.message.contains("for"))
    #expect(crash.message.contains("100"))
    // The same in a predicate: an invariant iterating a
    // too-long array crashes where it is evaluated.
    let predicate = """
        var queue: [Int] = [\(elements)]
        var total = 0
        func step() {
            if total < 1 { total += 1 }
        }
        func small() -> Bool {
            var sum = 0
            for value in queue {
                sum += value
            }
            return sum <= 1
        }
        """
    let predicateResult = try check(
        source: predicate, moduleName: "LongQueue", maxStates: 1000)
    guard case .crashed(let predicateCrash) = predicateResult else {
        Issue.record("expected a crash, got \(predicateResult)")
        return
    }
    #expect(predicateCrash.message.contains("for"))
}

@Test func dynamicArrayIterationErrorsStayClear() {
    // A dictionary's order is unspecified; iterating one
    // stays an error with guidance.
    #expect(throws: TLAError.self) {
        try compile(source: """
            enum Account { case alice, bob }
            var balances: [Account: Int] = [.alice: 0, .bob: 0]
            var total = 0
            func sumAll() {
                for value in balances {
                    total += value
                }
            }
            func small() -> Bool { total <= 3 }
            """, moduleName: "Balances")
    }
    // A dynamic set in a pure body cannot branch over the
    // orders, so it stays an error there.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var pending: Set<Int> = []
            var total = 0
            func step() {
                if total < 3 { total += 1 }
            }
            func small() -> Bool {
                var sum = 0
                for value in pending {
                    sum += value
                }
                return sum <= 3
            }
            """, moduleName: "Pending")
    }
    // Iterating a non-collection is an error naming what
    // was found.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func step() {
                for value in count {
                    count += value
                }
            }
            func small() -> Bool { count <= 3 }
            """, moduleName: "Count")
    }
}

@Test func dynamicArrayIterationExampleExhausts() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Examples")
        .appendingPathComponent("dynamic-array-iteration.swift")
    let source = try String(contentsOf: examples, encoding: .utf8)
    #expect(
        try check(
            source: source, moduleName: "DynamicArrayIteration",
            maxStates: 1000)
            == .noViolationExhausted(exploredStates: 17))
}
