import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Eighty-third slice: `if` / `switch` / `for` statements
// inside a predicate or helper body, closing the slice-78
// parity table's last statement-shape row. A pure body is no
// longer only local bindings plus one expression: branches
// return early, a `guard` else returns the value for the
// failing path, a switch case may assign a local and fall
// through to the statements after the switch, and a `for`
// loop unrolls over its finite sequence accumulating into a
// local (or returning early). The body desugars to the
// conditional expression it means, so the same model written
// in the source frontend, the DSL statement builder, or the
// macros generates byte-identical TLA+ and identical check
// results. A path that can finish without returning, a
// `guard` else that falls through, assigning to state, and
// iterating a dynamic set (whose order is unspecified, so a
// single returned value cannot branch over it as an action
// does) are diagnostics, never silent misreadings.

private let predicateStatementsSource = """
    enum Phase { case idle, running, done }
    var phase: Phase = .idle
    var count = 0
    var pending: Int? = nil
    func advance() {
        if count < 2 {
            switch phase {
            case .idle:
                phase = .running
            case .running:
                phase = .done
                count += 1
            case .done:
                phase = .idle
            }
        } else {
            phase = .done
        }
    }
    func submit(amount: Int) { pending = amount }
    func score(_ value: Int) -> Int {
        switch value {
        case 0:
            return 0
        case 1:
            return 10
        default:
            if value < 0 {
                return -1
            }
            return 20
        }
    }
    var total: Int {
        var sum = 0
        for step in 1...3 {
            sum += step
        }
        if let value = pending {
            sum += value
        }
        return sum
    }
    func small() -> Bool {
        guard count <= 2 else { return false }
        if phase == .done {
            return total <= 9
        }
        return score(count) >= 0
    }
    /// @always
    func neverDecreases(before: (count: Int)) -> Bool {
        if count < before.count {
            return false
        }
        return true
    }
    """

private struct S83Holder {
    enum Phase: ModelEnum { case idle, running, done }
}

@Test func predicateStatementsMatchDSLAndMacros() throws {
    let model = TLAModel {
        let phase = Var<S83Holder.Phase>("phase", initial: .idle)
        let count = Var("count", initial: 0)
        let pending = Var<Int?>("pending", initial: nil)
        Declare(phase)
        Declare(count)
        Declare(pending)
        Action("advance") {
            If(count < 2) {
                Switch(phase.term) {
                    Case(Term<S83Holder.Phase>(.idle)) { Assign(phase, Term<S83Holder.Phase>(.running)) }
                    Case(Term<S83Holder.Phase>(.running)) {
                        Assign(phase, Term<S83Holder.Phase>(.done))
                        Assign(count, count + 1)
                    }
                    Case(Term<S83Holder.Phase>(.done)) { Assign(phase, Term<S83Holder.Phase>(.idle)) }
                }
            } else: {
                Assign(phase, Term<S83Holder.Phase>(.done))
            }
        }
        Action("submit", Param<Int>("amount")) { amount in
            Assign(pending, amount)
        }
        let score: Helper<Int, Int> = Helper(
            "score", Param<Int>("value", unlabeled: true)
        ) { value in
            Switch(value) {
                Case(Term(0)) { Return(Term(0)) }
                Case(Term(1)) { Return(Term(10)) }
                DefaultCase {
                    If(value < 0) { Return(Term(-1)) }
                    Return(Term(20))
                }
            }
        }
        let total = Derived<Int>("total") {
            Local("sum", Term(0), mutable: true) { sum in
                ForEach("step", in: 1...3) { step in
                    AssignLocal("sum", sum + step)
                }
                IfLet("value", pending.term) { value in
                    AssignLocal("sum", sum + value)
                } else: {
                }
                Return(sum)
            }
        }
        Declare(score)
        Declare(total)
        Invariant("small") {
            Guard(count <= 2) { Return(Term(false)) }
            If(phase == Term<S83Holder.Phase>(.done)) {
                Return(total.term <= 9)
            }
            Return(score(count.term) >= 0)
        }
        Always("neverDecreases", statements: { before in
            If(count.term < before.count) {
                Return(Term(false))
            }
            Return(Term(true))
        })
    }
    let tla = try compile(source: predicateStatementsSource, moduleName: "Job")
    #expect(try tla == compile(model, moduleName: "Job"))
    #expect(
        try tla == compile(S83MacroJob.tlaModel, moduleName: "Job"))
    let result = try check(
        source: predicateStatementsSource, moduleName: "Job", maxStates: 1000)
    #expect(result == .noViolationExhausted(exploredStates: 48))
    #expect(try result == check(model, moduleName: "Job", maxStates: 1000))
    #expect(
        try result
            == check(S83MacroJob.tlaModel, moduleName: "Job", maxStates: 1000))
}

@Model
private struct S83MacroJob {
    @ModelEnum
    enum Phase { case idle, running, done }

    var phase: Phase = .idle
    var count = 0
    var pending: Int? = nil

    mutating func advance() {
        if count < 2 {
            switch phase {
            case .idle:
                phase = .running
            case .running:
                phase = .done
                count += 1
            case .done:
                phase = .idle
            }
        } else {
            phase = .done
        }
    }

    mutating func submit(amount: Int) { pending = amount }

    func score(_ value: Int) -> Int {
        switch value {
        case 0:
            return 0
        case 1:
            return 10
        default:
            if value < 0 {
                return -1
            }
            return 20
        }
    }

    var total: Int {
        var sum = 0
        for step in 1...3 {
            sum += step
        }
        if let value = pending {
            sum += value
        }
        return sum
    }

    func small() -> Bool {
        guard count <= 2 else { return false }
        if phase == .done {
            return total <= 9
        }
        return score(count) >= 0
    }

    @Always
    func neverDecreases(before: BeforeState) -> Bool {
        if count < before.count {
            return false
        }
        return true
    }
}

@Test func predicateBranchFallthroughAndEarlyReturn() throws {
    // A switch case that assigns a local falls through to the
    // statements after the switch; a `for` body returns early;
    // a `guard let` else returns the failing path's value.
    let source = """
        enum Phase { case idle, running, done }
        var phase: Phase = .idle
        var pending: Int? = nil
        func start() { phase = .running }
        func finish() { phase = .done }
        func submit(amount: Int) { pending = amount }
        var weight: Int {
            var result = 0
            switch phase {
            case .idle:
                result = 1
            case .running:
                result = 2
            case .done:
                result = 3
            }
            return result
        }
        func bounded() -> Bool {
            guard let value = pending else { return true }
            for limit in [1, 2, 3] {
                if value > limit {
                    return false
                }
            }
            return weight <= 3
        }
        """
    let result = try check(source: source, moduleName: "Job", maxStates: 1000)
    guard case .violated(let violation) = result else {
        Issue.record("expected a violation, got \(result)")
        return
    }
    #expect(violation.invariant == "bounded")
    // The same predicate with the loop spelled as the
    // conjunction it unrolls to checks identically.
    let spelled = """
        enum Phase { case idle, running, done }
        var phase: Phase = .idle
        var pending: Int? = nil
        func start() { phase = .running }
        func finish() { phase = .done }
        func submit(amount: Int) { pending = amount }
        var weight: Int {
            phase == .idle ? 1 : (phase == .running ? 2 : 3)
        }
        func bounded() -> Bool {
            pending == nil || (pending ?? 0) <= 1
        }
        """
    #expect(
        try check(source: spelled, moduleName: "Job", maxStates: 1000)
            == result)
}

@Test func predicateLocalCollectionMutation() throws {
    let source = """
        var count = 0
        func step() {
            if count < 3 { count += 1 }
        }
        var seenCount: Int {
            var seen: [Int] = []
            for n in 1...3 {
                if n <= count {
                    seen.append(n)
                }
            }
            return seen.count
        }
        func small() -> Bool {
            if seenCount > 3 {
                return false
            }
            return true
        }
        """
    let model = TLAModel {
        let count = Var("count", initial: 0)
        Action("step") {
            If(count < 3) { Assign(count, count + 1) }
        }
        let seenCount = Derived<Int>("seenCount") {
            Local("seen", Term<[Int]>([]), mutable: true) { seen in
                ForEach("n", in: 1...3) { n in
                    If(n <= count.term) {
                        AppendLocal("seen", n)
                    }
                }
                Return(seen.count)
            }
        }
        Invariant("small") {
            If(seenCount.term > 3) { Return(Term(false)) }
            Return(Term(true))
        }
    }
    #expect(
        try compile(source: source, moduleName: "Seen")
            == compile(model, moduleName: "Seen"))
    #expect(
        try compile(source: source, moduleName: "Seen")
            == compile(S83MacroSeen.tlaModel, moduleName: "Seen"))
    #expect(
        try check(source: source, moduleName: "Seen", maxStates: 100)
            == .noViolationExhausted(exploredStates: 4))
}

@Model
private struct S83MacroSeen {
    var count = 0

    mutating func step() {
        if count < 3 { count += 1 }
    }

    var seenCount: Int {
        var seen: [Int] = []
        for n in 1...3 {
            if n <= count {
                seen.append(n)
            }
        }
        return seen.count
    }

    func small() -> Bool {
        if seenCount > 3 {
            return false
        }
        return true
    }
}

@Test func predicateStatementErrorsAreClear() {
    // A path that finishes without returning.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func small() -> Bool {
                if count < 2 {
                    return true
                }
            }
            """, moduleName: "Small")
    }
    // A guard else that falls through instead of returning.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func small() -> Bool {
                guard count <= 2 else { count = 0 }
                return true
            }
            """, moduleName: "Small")
    }
    // A bare return in a predicate.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func small() -> Bool {
                if count < 2 {
                    return
                }
                return true
            }
            """, moduleName: "Small")
    }
    // Assigning to state from a predicate.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func small() -> Bool {
                if count > 2 {
                    count = 0
                }
                return true
            }
            """, moduleName: "Small")
    }
    // Assigning to a let local inside a branch.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func small() -> Bool {
                let limit = 2
                if count > limit {
                    limit = 3
                }
                return count <= limit
            }
            """, moduleName: "Small")
    }
    // Iterating a dynamic set: its order is unspecified, so
    // one returned value cannot branch over the orders as an
    // action does.
    #expect(throws: TLAError.self) {
        try compile(source: """
            enum Item { case a, b }
            var seen: Set<Item> = []
            func small() -> Bool {
                var total = 0
                for item in seen {
                    total += 1
                }
                return total <= 2
            }
            """, moduleName: "Small")
    }
    // A non-exhaustive switch in a helper.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func score(_ value: Int) -> Int {
                switch value {
                case 0:
                    return 0
                }
            }
            func small() -> Bool { score(count) >= 0 }
            """, moduleName: "Small")
    }
    // A branch returning the wrong type.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func small() -> Bool {
                if count < 2 {
                    return 1
                }
                return true
            }
            """, moduleName: "Small")
    }
    // Statements after a return in the same block.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var count = 0
            func small() -> Bool {
                return true
                return count <= 2
            }
            """, moduleName: "Small")
    }
}

@Test func predicateStatementsExampleExhausts() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Examples")
        .appendingPathComponent("predicate-statements.swift")
    let source = try String(contentsOf: examples, encoding: .utf8)
    #expect(
        try check(
            source: source, moduleName: "PredicateStatements",
            maxStates: 1000)
            == .noViolationExhausted(exploredStates: 48))
}
