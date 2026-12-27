import Foundation
import Testing
@testable import TLASwift

// Eighth slice: `@always` (action properties), `@actionConstraint`
// (transition pruning), and Swift's truncating `/` / `%`. The state
// before the step is a labelled tuple parameter, mirroring tla-ts's
// `(before: { count: number }) => count >= before.count`.

private let neverDecreasesSource = """
var count = 0
func step(by amount: Int) {
    guard amount == 1 || amount == 2 else { return }
    if count < 4 { count += amount }
}
func reset() {
    guard count == 5 else { return }
    count = 0
}
/// @always
func neverDecreases(before: (count: Int)) -> Bool { count >= before.count }
"""

@Test func alwaysIsViolatedByTheResetStep() throws {
    // The tla-ts neverDecreases example: stepping up is fine, the
    // reset from 5 to 0 breaks the rule, and that step ends the trace.
    let result = try check(
        source: neverDecreasesSource, moduleName: "Counter", maxStates: 100
    )
    guard case .actionViolated(let violation) = result else {
        Issue.record("expected action violation, got \(result)")
        return
    }
    #expect(violation.property == "neverDecreases")
    #expect(violation.actions.last == "reset")
    #expect(violation.actions.count == 4)
    #expect(violation.trace.last?.state == [
        VariableValue(name: "count", value: .int(0))
    ])
    #expect(result.isViolation)
}

@Test func alwaysHoldsWhenNoStepBreaksIt() throws {
    let source = """
    var count = 0
    func step(by amount: Int) {
        guard amount == 1 || amount == 2 else { return }
        if count < 4 { count += amount }
    }
    /// @always
    func neverDecreases(before: (count: Int)) -> Bool { count >= before.count }
    """
    let result = try check(source: source, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 6))
}

@Test func alwaysExemptsStepsThatChangeNoVariable() throws {
    // `[][P]_vars`: a stuttering step is exempt even when P is false
    // for it. Here `stay` never changes count, so `count` never
    // strictly increases on that step, yet the property holds.
    let source = """
    var count = 0
    func stay() {
        count = count
    }
    func increment() {
        guard count < 2 else { return }
        count += 1
    }
    /// @always
    func alwaysIncreases(before: (count: Int)) -> Bool { count > before.count }
    """
    let result = try check(source: source, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func alwaysCompilesToAnActionProperty() throws {
    let tla = try compile(source: neverDecreasesSource, moduleName: "Counter")
    #expect(tla.contains("neverDecreases == [][count' >= count]_vars"))
    #expect(tla.contains("\\* PROPERTY neverDecreases"))
}

@Test func alwaysReadsCollectionsAndComputedAfterState() throws {
    // `before` fields may be collections; a computed property read
    // plainly is the after state, so generation primes through it.
    let source = """
    var queue: [Int] = []
    var total: Int { queue.count }
    func enqueue(item: Int) {
        guard queue.count < 2 else { return }
        queue.append(item)
    }
    /// @always
    func growsByAtMostOne(before: (queue: [Int])) -> Bool {
        total - before.queue.count <= 1
    }
    """
    let result = try check(source: source, moduleName: "Queue", maxStates: 10_000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhausted, got \(result)")
        return
    }
    let tla = try compile(source: source, moduleName: "Queue")
    #expect(tla.contains("growsByAtMostOne == [][Len(queue') - Len(queue) <= 1]_vars"))
}

@Test func alwaysSignatureErrorsAreSemantic() throws {
    let cases: [(source: String, message: String)] = [
        // No before parameter: tla-ts says to remove the tag.
        ("""
        var count = 0
        func increment() { count += 1 }
        /// @always
        func small() -> Bool { count < 3 }
        """, "remove @always"),
        // Unknown field.
        ("""
        var count = 0
        func increment() { count += 1 }
        /// @always
        func p(before: (total: Int)) -> Bool { count >= before.total }
        """, "'total' is not a state variable"),
        // Mistyped field.
        ("""
        var count = 0
        func increment() { count += 1 }
        /// @always
        func p(before: (count: Bool)) -> Bool { count >= 0 }
        """, "before.count is Bool but 'count' is Int"),
        // Two parameters.
        ("""
        var count = 0
        func increment() { count += 1 }
        /// @always
        func p(before: (count: Int), other: Int) -> Bool { count >= before.count }
        """, "one parameter"),
        // Combined with another tag.
        ("""
        var count = 0
        func increment() { count += 1 }
        /// @always
        /// @eventually
        func p(before: (count: Int)) -> Bool { count >= before.count }
        """, "cannot combine"),
        // On an action.
        ("""
        var count = 0
        /// @always
        func increment() { count += 1 }
        """, "@always"),
    ]
    for (source, message) in cases {
        #expect(throws: TLAError.self) {
            try check(source: source, moduleName: "M", maxStates: 10)
        }
        do {
            _ = try check(source: source, moduleName: "M", maxStates: 10)
            Issue.record("expected error containing '\(message)'")
        } catch {
            #expect(
                error.description.lowercased().contains(message.lowercased()),
                "error '\(error)' should mention '\(message)'"
            )
        }
    }
}

@Test func actionPropertyCannotBeReferencedAsAStatePredicate() throws {
    let source = """
    var count = 0
    func increment() { count += 1 }
    /// @always
    func neverDecreases(before: (count: Int)) -> Bool { count >= before.count }
    func combined() -> Bool { neverDecreases }
    """
    #expect(throws: TLAError.self) {
        try check(source: source, moduleName: "M", maxStates: 10)
    }
}

private let smallStepSource = """
var count = 0
func jump(delta: Int) {
    guard delta > 0 && count + delta <= 5 else { return }
    count += delta
}
/// @actionConstraint
func smallStep(before: (count: Int)) -> Bool { count - before.count <= 1 }
func maxFive() -> Bool { count <= 5 }
"""

@Test func actionConstraintPrunesLargeSteps() throws {
    // The tla-ts smallStep example: jumps of 2 and 3 are dropped
    // before exploring, keeping the search to 6 distinct states.
    let result = try check(source: smallStepSource, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 6))
    let tla = try compile(source: smallStepSource, moduleName: "Counter")
    #expect(tla.contains("smallStep == count' - count <= 1"))
    #expect(tla.contains("\\* ACTION_CONSTRAINT smallStep"))
}

@Test func actionConstraintMayOmitTheBeforeParameter() throws {
    // Without `before`, the predicate reads the after state only:
    // the transition to 3 is pruned, so the search stops at 2.
    let source = """
    var count = 0
    func increment() { count += 1 }
    /// @actionConstraint
    func small() -> Bool { count < 3 }
    """
    let result = try check(source: source, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func prunedTransitionsAreNotEnabledForDeadlockOrFairness() throws {
    // Every jump is pruned by the action constraint. TLC does not
    // call that a deadlock (a successor was generated, then
    // excluded; conformance corpus, slice 16), and fairness does
    // not force the pruned call, so the liveness property stalls.
    let source = """
    var count = 0
    /// @fair
    func jump() {
        guard count < 5 else { return }
        count += 2
    }
    /// @actionConstraint
    func smallStep(before: (count: Int)) -> Bool { count - before.count <= 1 }
    /// @eventually
    func reachesFive() -> Bool { count >= 5 }
    """
    let deadlocked = try check(
        source: source, moduleName: "Counter", maxStates: 100, checkDeadlock: true
    )
    guard case .temporalViolated = deadlocked else {
        Issue.record("expected temporal violation, got \(deadlocked)")
        return
    }
    let stalled = try check(source: source, moduleName: "Counter", maxStates: 100)
    guard case .temporalViolated(let violation) = stalled else {
        Issue.record("expected temporal violation, got \(stalled)")
        return
    }
    #expect(violation.isStuttering)
}

@Test func prunedTransitionsAreNotCheckedByAlways() throws {
    // The jump of 2 would break the action property, but the action
    // constraint removes it from the model first.
    let source = """
    var count = 0
    func jump() {
        guard count < 4 else { return }
        count += 2
    }
    /// @actionConstraint
    func smallStep(before: (count: Int)) -> Bool { count - before.count <= 1 }
    /// @always
    func smallStepsOnly(before: (count: Int)) -> Bool { count - before.count <= 1 }
    """
    let result = try check(source: source, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 1))
}

@Test func crashInAStepPredicateIsACrash() throws {
    let source = """
    var queue: [Int] = [1]
    func dequeue() {
        guard !queue.isEmpty else { return }
        queue.removeFirst()
    }
    /// @always
    func headIsSmall(before: (queue: [Int])) -> Bool { queue[0] < 3 }
    """
    let result = try check(source: source, moduleName: "Queue", maxStates: 100)
    guard case .crashed(let crash) = result else {
        Issue.record("expected crash, got \(result)")
        return
    }
    #expect(crash.message.contains("headIsSmall"))
}

@Test func divisionAndRemainderTruncateTowardZero() throws {
    // Swift semantics, not TLA+ floor: -7 / 2 is -3, -7 % 2 is -1,
    // 7 % -2 is 1. The invariant pins all of them at once.
    let source = """
    var a = -7 / 2
    var b = -7 % 2
    var c = 7 % -2
    var d = 7 / -2
    var e = -7 % -2
    func stay() { a = a }
    func values() -> Bool { a == -3 && b == -1 && c == 1 && d == -3 && e == -1 }
    """
    let result = try check(source: source, moduleName: "Div", maxStates: 10)
    #expect(result == .noViolationExhausted(exploredStates: 1))
}

@Test func divisionOfAParameterTruncates() throws {
    // value = -3: truncating -3 / 2 is -1; flooring would give -2
    // and break the invariant.
    let source = """
    var result = 0
    func set(to value: Int) { result = value / 2 }
    func bounded() -> Bool { result >= -1 && result <= 1 }
    """
    let result = try check(source: source, moduleName: "Div", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func divisionCompilesWithTheFloorCorrection() throws {
    // Slice 155: the correction divides absolute values
    // and restores Swift's sign, because TLC now rejects
    // a negative divisor for \div as well as %.
    let source = """
    var count = 0
    func halve() { count = count / 2 }
    func shrink() { count = count % 3 }
    func ok() -> Bool { count >= 0 }
    """
    let tla = try compile(source: source, moduleName: "Div")
    #expect(tla.contains(
        "count' = (IF (count >= 0) = (2 > 0) THEN 1 ELSE -1) "
            + "* ((IF count >= 0 THEN count ELSE -(count)) "
            + "\\div (IF 2 > 0 THEN 2 ELSE -(2)))"
    ))
    #expect(tla.contains(
        "count' = (IF count >= 0 THEN 1 ELSE -1) "
            + "* ((IF count >= 0 THEN count ELSE -(count)) "
            + "% (IF 3 > 0 THEN 3 ELSE -(3)))"
    ))
}

@Test func divisionByZeroCrashes() throws {
    let source = """
    var result = 0
    func divide(by divisor: Int) { result = 6 / divisor }
    func ok() -> Bool { result >= -6 }
    """
    let result = try check(source: source, moduleName: "Div", maxStates: 100)
    guard case .crashed(let crash) = result else {
        Issue.record("expected crash, got \(result)")
        return
    }
    #expect(crash.message.contains("division by zero"))
    #expect(crash.actions == ["divide(by: 0)"])
}

@Test func remainderByZeroCrashes() throws {
    let source = """
    var result = 0
    func remainder(by divisor: Int) { result = 6 % divisor }
    func ok() -> Bool { result >= 0 }
    """
    let result = try check(source: source, moduleName: "Div", maxStates: 100)
    guard case .crashed(let crash) = result else {
        Issue.record("expected crash, got \(result)")
        return
    }
    #expect(crash.message.contains("remainder by zero"))
}

@Test func compoundDivisionAssignmentWorks() throws {
    let source = """
    var count = 7
    func halve() {
        guard count > 0 else { return }
        count /= 2
    }
    func trim() {
        guard count > 2 else { return }
        count %= 3
    }
    func ok() -> Bool { count >= 0 && count <= 7 }
    """
    let result = try check(source: source, moduleName: "Div", maxStates: 100)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhausted, got \(result)")
        return
    }
}

@Test func floatingPointIsAClearError() throws {
    let annotation = """
    var ratio: Double = 0
    func stay() { ratio = ratio }
    func ok() -> Bool { true }
    """
    do {
        _ = try check(source: annotation, moduleName: "M", maxStates: 10)
        Issue.record("expected Double to be rejected")
    } catch {
        #expect(error.description.contains("Double"))
        #expect(error.description.contains("not supported"))
    }
    let floatLiteral = """
    var count = 0
    func set() { count = 1 }
    func ok() -> Bool { 1.5 > 0 }
    """
    do {
        _ = try check(source: floatLiteral, moduleName: "M", maxStates: 10)
        Issue.record("expected float literal to be rejected")
    } catch {
        #expect(error.description.contains("floating-point"))
    }
}

@Test func alwaysWorksInStructSugar() throws {
    let source = """
    struct Counter {
        var count = 0
        mutating func increment() {
            guard count < 2 else { return }
            count += 1
        }
        mutating func reset() {
            guard count == 2 else { return }
            count = 0
        }
        /// @always
        func neverDecreases(before: (count: Int)) -> Bool { count >= before.count }
    }
    """
    let result = try check(source: source, moduleName: "Counter", maxStates: 100)
    guard case .actionViolated(let violation) = result else {
        Issue.record("expected action violation, got \(result)")
        return
    }
    #expect(violation.actions == ["increment", "increment", "reset"])
}

@Test func beforeTupleMayReadADictionaryField() throws {
    let source = """
    enum Account { case alice, bob }
    var balances: [Account: Int] = [.alice: 2, .bob: 2]
    func drain() {
        guard balances[.alice] > 0 else { return }
        balances[.alice] -= 1
    }
    /// @always
    func aliceNeverDrops(
        before: (balances: [Account: Int])
    ) -> Bool { balances[.alice] >= before.balances[.alice] }
    """
    let result = try check(source: source, moduleName: "Bank", maxStates: 100)
    guard case .actionViolated(let violation) = result else {
        Issue.record("expected action violation, got \(result)")
        return
    }
    #expect(violation.actions == ["drain"])
    let tla = try compile(source: source, moduleName: "Bank")
    #expect(tla.contains("aliceNeverDrops == [][balances'[\"alice\"] >= balances[\"alice\"]]_vars"))
}

@Test func alwaysViolationBeyondTheBoundIsBoundedNotUndecided() throws {
    // @always is safety: a cut-off search is the ordinary bounded
    // result, not the liveness-undecided one.
    let result = try check(
        source: neverDecreasesSource, moduleName: "Counter", maxStates: 2
    )
    guard case .noViolationWithinBound = result else {
        Issue.record("expected bounded result, got \(result)")
        return
    }
}

@Test func constraintCutTransitionsAreNotCheckedByAlways() throws {
    // The step to 3 breaks the action property, but @constraint cuts
    // that state out of the search, so the step is not checked --
    // the same promise @constraint already makes for invariants.
    let source = """
    var count = 0
    func jump() { count += 3 }
    /// @constraint
    func small() -> Bool { count < 3 }
    /// @always
    func smallSteps(before: (count: Int)) -> Bool { count - before.count <= 1 }
    """
    let result = try check(source: source, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 1))
}

@Test func tupleTypeElsewhereIsAClearError() throws {
    // Tuples landed in slice 96 (this expectation replaces
    // slice 8's rejection, which the new semantics
    // supersedes): a single-field labelled tuple is a
    // value now, and the empty tuple is the clear error.
    let source = """
    var pair: (count: Int) = (count: 0)
    func stay() { pair = pair }
    func ok() -> Bool { pair.count == 0 }
    """
    let result = try check(source: source, moduleName: "M", maxStates: 10)
    #expect(result == .noViolationExhausted(exploredStates: 1))
    do {
        _ = try check(
            source: "var pair: () = ()",
            moduleName: "M", maxStates: 10)
        Issue.record("expected empty tuple type to be rejected")
    } catch {
        #expect(error.description.contains("tuple"))
    }
}

@Test func divisionPrecedenceAndNesting() throws {
    let source = """
    var a = 1 + 6 / 2
    var b = (0 - 7) / 2 / 2
    var c = 2 * 7 % 4
    func stay() { a = a }
    func values() -> Bool { a == 4 && b == -1 && c == 2 }
    """
    let result = try check(source: source, moduleName: "Div", maxStates: 10)
    #expect(result == .noViolationExhausted(exploredStates: 1))
    let tla = try compile(source: source, moduleName: "Div")
    // The nested division's inner correction is parenthesised
    // (slice 155 absolute-value form).
    #expect(tla.contains("* ((IF"))
}
