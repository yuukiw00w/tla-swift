import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Eighty-fifth slice: nested structs. A struct model may
// declare a struct type inside itself and hold state of that
// type, as real Swift code does: `var progress = Progress()`,
// read and assigned field by field (`progress.done += 1`),
// or assigned whole through the memberwise initializer
// (`progress = Progress(done: 0, open: true)`, omitted fields
// taking their defaults). The IR has no record state
// variable, so a nested-struct value desugars to one flat
// state variable per field (`progressDone`, `progressTotal`,
// `progressOpen`), as the struct sugar itself desugars to the
// top-level spelling: the nested spelling and the flat
// spelling of the same model generate byte-identical TLA+
// and identical check results in every frontend. A whole
// value is not a term (it cannot be passed, returned, or
// stored in a collection); comparing two whole values is
// the conjunction of the field comparisons.

private let nestedStructSource = """
    struct Job {
        struct Progress {
            var done = 0
            var total = 2
            var open = true
        }
        var progress = Progress()
        var retries = 0
        mutating func advance() {
            guard progress.open, progress.done < progress.total
            else { return }
            progress.done += 1
            if progress.done == progress.total {
                progress.open = false
            }
        }
        mutating func reset() {
            guard !progress.open, retries < 2 else { return }
            progress = Progress(done: 0, open: true)
            retries += 1
        }
        func bounded() -> Bool {
            progress.done <= progress.total && retries <= 2
        }
    }
    """

private let flatStructSource = """
    struct Job {
        var progressDone = 0
        var progressTotal = 2
        var progressOpen = true
        var retries = 0
        mutating func advance() {
            guard progressOpen, progressDone < progressTotal
            else { return }
            progressDone += 1
            if progressDone == progressTotal {
                progressOpen = false
            }
        }
        mutating func reset() {
            guard !progressOpen, retries < 2 else { return }
            progressDone = 0
            progressTotal = 2
            progressOpen = true
            retries += 1
        }
        func bounded() -> Bool {
            progressDone <= progressTotal && retries <= 2
        }
    }
    """

@Test func sourceNestedStructMatchesFlatSpelling() throws {
    #expect(
        try compile(source: nestedStructSource, moduleName: "Job")
            == compile(source: flatStructSource, moduleName: "Job")
    )
    #expect(
        try check(source: nestedStructSource, moduleName: "Job",
                  maxStates: 100)
            == check(source: flatStructSource, moduleName: "Job",
                     maxStates: 100)
    )
    let tla = try compile(source: nestedStructSource, moduleName: "Job")
    #expect(tla.contains("VARIABLES progressDone, progressTotal, progressOpen, retries"))
}

@Test func dslStructVarMatchesSource() throws {
    let model = TLAModel {
        let progress = StructVar("progress", fields: [
            StructField("done", initial: 0),
            StructField("total", initial: 2),
            StructField("open", initial: true),
        ])
        let retries = Var("retries", initial: 0)
        let done: Var<Int> = progress.done
        let total: Var<Int> = progress.total
        let open: Var<Bool> = progress.open
        Declare(progress)
        Action("advance") {
            Guard(open.term)
            Guard(done < total)
            Assign(done, done + 1)
            If(done == total) {
                Assign(open, false)
            }
        }
        Action("reset") {
            Guard(!open.term)
            Guard(retries < 2)
            Assign(progress, fields: [
                MappingField("done", Term(0)),
                MappingField("open", Term(true)),
            ])
            Assign(retries, retries + 1)
        }
        Invariant("bounded", done <= total && retries <= 2)
    }
    #expect(
        try compile(model, moduleName: "Job")
            == compile(source: nestedStructSource, moduleName: "Job")
    )
    #expect(
        try check(model, moduleName: "Job", maxStates: 100)
            == check(source: nestedStructSource, moduleName: "Job",
                     maxStates: 100)
    )
}

@Model
private struct S85MacroJob {
    struct Progress {
        var done = 0
        var total = 2
        var open = true
    }

    var progress = Progress()
    var retries = 0

    mutating func advance() {
        guard progress.open, progress.done < progress.total
        else { return }
        progress.done += 1
        if progress.done == progress.total {
            progress.open = false
        }
    }

    mutating func reset() {
        guard !progress.open, retries < 2 else { return }
        progress = Progress(done: 0, open: true)
        retries += 1
    }

    func bounded() -> Bool {
        progress.done <= progress.total && retries <= 2
    }
}

@Test func macroNestedStructMatchesSource() throws {
    #expect(
        try compile(S85MacroJob.tlaModel, moduleName: "Job")
            == compile(source: nestedStructSource, moduleName: "Job")
    )
    #expect(
        try check(S85MacroJob.tlaModel, moduleName: "Job", maxStates: 100)
            == check(source: nestedStructSource, moduleName: "Job",
                     maxStates: 100)
    )
}

@Test func sourceNestedStructCollectionsEnumsAndQualifiedNames() throws {
    let source = """
        struct Worker {
            enum Phase { case idle, busy }
            struct Queue {
                var items: [Int] = []
                var seen: Set<Int> = []
                var phase: Phase = .idle
                var balances: [Phase: Int] = [.idle: 0, .busy: 0]
            }
            var queue: Worker.Queue = Worker.Queue()
            mutating func enqueue(item: Int) {
                guard queue.items.count < 2, queue.balances[.busy] < 3
                else { return }
                queue.items.append(item)
                queue.seen.insert(item)
                queue.phase = .busy
                queue.balances[.busy] += 1
            }
            mutating func dequeue() {
                guard queue.items.count > 0 else { return }
                queue.items.removeFirst()
                if queue.items.isEmpty {
                    queue.phase = .idle
                }
            }
            func bounded() -> Bool {
                queue.items.count <= 2 && queue.balances[.busy] >= 0
            }
        }
        """
    let result = try check(
        source: source, moduleName: "Worker", maxStates: 10_000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
    let tla = try compile(source: source, moduleName: "Worker")
    #expect(tla.contains(
        "VARIABLES queueItems, queueSeen, queuePhase, queueBalances"))
}

@Test func sourceNestedStructInNestedStruct() throws {
    let source = """
        struct Outer {
            struct Inner {
                var value = 0
            }
            struct Wrapper {
                var inner = Inner()
                var flag = false
            }
            var wrapper = Wrapper()
            mutating func bump() {
                guard wrapper.inner.value < 2 else { return }
                wrapper.inner.value += 1
                if wrapper.inner.value == 2 {
                    wrapper.flag = true
                }
            }
            func bounded() -> Bool { wrapper.inner.value <= 2 }
        }
        """
    let flat = """
        struct Outer {
            var wrapperInnerValue = 0
            var wrapperFlag = false
            mutating func bump() {
                guard wrapperInnerValue < 2 else { return }
                wrapperInnerValue += 1
                if wrapperInnerValue == 2 {
                    wrapperFlag = true
                }
            }
            func bounded() -> Bool { wrapperInnerValue <= 2 }
        }
        """
    #expect(
        try compile(source: source, moduleName: "Outer")
            == compile(source: flat, moduleName: "Outer")
    )
    #expect(
        try check(source: source, moduleName: "Outer", maxStates: 100)
            == .noViolationExhausted(exploredStates: 3)
    )
}

@Model
private struct S85MacroOuter {
    struct Inner {
        var value = 0
    }

    struct Wrapper {
        var inner = Inner()
        var flag = false
    }

    var wrapper = Wrapper()

    mutating func bump() {
        guard wrapper.inner.value < 2 else { return }
        wrapper.inner.value += 1
        if wrapper.inner.value == 2 {
            wrapper.flag = true
        }
    }

    func bounded() -> Bool { wrapper.inner.value <= 2 }
}

@Test func macroNestedStructInNestedStructMatchesSource() throws {
    let source = """
        struct Outer {
            struct Inner {
                var value = 0
            }
            struct Wrapper {
                var inner = Inner()
                var flag = false
            }
            var wrapper = Wrapper()
            mutating func bump() {
                guard wrapper.inner.value < 2 else { return }
                wrapper.inner.value += 1
                if wrapper.inner.value == 2 {
                    wrapper.flag = true
                }
            }
            func bounded() -> Bool { wrapper.inner.value <= 2 }
        }
        """
    #expect(
        try compile(S85MacroOuter.tlaModel, moduleName: "Outer")
            == compile(source: source, moduleName: "Outer")
    )
}

@Test func dslNestedStructFieldMatchesSource() throws {
    let model = TLAModel {
        let wrapper = StructVar("wrapper", fields: [
            StructField("inner", fields: [
                StructField("value", initial: 0),
            ]),
            StructField("flag", initial: false),
        ])
        let value: Var<Int> = wrapper.structField("inner").value
        let flag: Var<Bool> = wrapper.flag
        Declare(wrapper)
        Action("bump") {
            Guard(value < 2)
            Assign(value, value + 1)
            If(value == 2) {
                Assign(flag, true)
            }
        }
        Invariant("bounded", value <= 2)
    }
    let source = """
        struct Outer {
            struct Inner {
                var value = 0
            }
            struct Wrapper {
                var inner = Inner()
                var flag = false
            }
            var wrapper = Wrapper()
            mutating func bump() {
                guard wrapper.inner.value < 2 else { return }
                wrapper.inner.value += 1
                if wrapper.inner.value == 2 {
                    wrapper.flag = true
                }
            }
            func bounded() -> Bool { wrapper.inner.value <= 2 }
        }
        """
    #expect(
        try compile(model, moduleName: "Outer")
            == compile(source: source, moduleName: "Outer")
    )
}

@Test func sourceWholeStructComparisonAndCopy() throws {
    let source = """
        struct Job {
            struct Progress: Equatable {
                var done = 0
                var open = true
            }
            var progress = Progress()
            var snapshot = Progress(done: 0, open: false)
            mutating func advance() {
                guard progress.done < 2 else { return }
                progress.done += 1
                if progress.done == 2 {
                    progress.open = false
                }
            }
            mutating func snap() {
                snapshot = progress
            }
            func finished() -> Bool {
                progress != Progress(done: 2, open: true)
            }
            func snapshotBounded() -> Bool { snapshot.done <= 2 }
        }
        """
    let result = try check(
        source: source, moduleName: "Job", maxStates: 1_000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
}

@Test func nestedStructErrorsAreSemantic() {
    // An unknown field names the fields there are.
    do {
        _ = try compile(source: """
            struct Job {
                struct Progress { var done = 0 }
                var progress = Progress()
                func bounded() -> Bool { progress.total <= 2 }
            }
            """, moduleName: "Job")
        Issue.record("expected an unknown-field error")
    } catch let error {
        #expect("\(error)".contains("total"))
        #expect("\(error)".contains("done"))
    }
    // An unknown memberwise-initializer label, and a missing
    // field with no default.
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                struct Progress { var done = 0 }
                var progress = Progress(total: 2)
            }
            """, moduleName: "Job")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                struct Progress { var done: Int }
                var progress = Progress()
            }
            """, moduleName: "Job")
    }
    // A whole value is not a term: reading it, taking it as a
    // parameter, or holding it in a collection is an error,
    // never a silent flattening of something else.
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                struct Progress { var done = 0 }
                var progress = Progress()
                var copy = progress
            }
            """, moduleName: "Job")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                struct Progress { var done = 0 }
                var progress = Progress()
                mutating func take(_ value: Progress) {
                    progress.done = value.done
                }
            }
            """, moduleName: "Job")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                struct Progress { var done = 0 }
                var all: [Progress] = []
            }
            """, moduleName: "Job")
    }
    // A recursive nested struct would expand forever.
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                struct Node { var next = Node() }
                var node = Node()
            }
            """, moduleName: "Job")
    }
    // A flattened field name colliding with a declared
    // variable is a duplicate declaration.
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                struct Progress { var done = 0 }
                var progress = Progress()
                var progressDone = 0
            }
            """, moduleName: "Job")
    }
    // Methods and computed properties inside a nested struct
    // are not state; they are diagnosed, not dropped.
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                struct Progress {
                    var done = 0
                    mutating func advance() { done += 1 }
                }
                var progress = Progress()
            }
            """, moduleName: "Job")
    }
    // Assigning a `let` field.
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                struct Progress {
                    var done = 0
                    let total = 2
                }
                var progress = Progress()
                mutating func grow() { progress.total += 1 }
            }
            """, moduleName: "Job")
    }
}

@Test func nestedStructExampleExhausts() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Examples")
        .appendingPathComponent("nested-struct.swift")
    let source = try String(contentsOf: examples, encoding: .utf8)
    #expect(source == nestedStructSource + "\n")
    let result = try check(
        source: source, moduleName: "NestedStruct", maxStates: 100)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
}
