import Foundation
import Testing
@testable import TLASwift

// The tla-ts temporal-properties examples, in Swift spelling: tags are
// doc comments (`/// @eventually`) immediately above the declaration.

private let jobSource = """
enum Status { case queued, running, done }
var status: Status = .queued
func start() {
    guard status == .queued else { return }
    status = .running
}
func finish() {
    guard status == .running else { return }
    status = .done
}
/// @eventually
func finishes() -> Bool { status == .done }
"""

private let fairJobSource = """
enum Status { case queued, running, done }
var status: Status = .queued
/// @fair
func start() {
    guard status == .queued else { return }
    status = .running
}
/// @fair
func finish() {
    guard status == .running else { return }
    status = .done
}
/// @eventually
func finishes() -> Bool { status == .done }
"""

@Test func eventuallyFailsWhenTheJobCanStall() throws {
    // Every path ends in done, but nothing says finish is ever called:
    // stuttering in running is a legal run, as in tla-ts.
    let result = try check(source: jobSource, moduleName: "Job", maxStates: 100)
    guard case .temporalViolated(let violation) = result else {
        Issue.record("expected temporal violation, got \(result)")
        return
    }
    #expect(violation.property == "finishes")
    #expect(violation.kind == .eventually)
    #expect(violation.isStuttering)
    #expect(violation.loopBackToState == nil)
    // The shortest lasso: start is never called at all. (tla-ts
    // reports stuttering in running; both are legal runs, and the
    // choice between counterexamples is search order, not semantics.)
    #expect(violation.actions == ["Stuttering"])
    #expect(violation.trace.last?.state == [
        VariableValue(name: "status", value: .enumeration(typeName: "Status", caseName: "queued"))
    ])
    #expect(violation.exploredStates == 3)
}

@Test func fairnessRulesOutTheStalledRuns() throws {
    let result = try check(source: fairJobSource, moduleName: "Job", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func fairnessOnOnlyOneActionStillStalls() throws {
    // Only finish is fair: start may never be called, so the run
    // stutters in the initial state (tla-ts: "State 2: Stuttering").
    let source = jobSource.replacingOccurrences(
        of: "func finish()",
        with: "/// @fair\nfunc finish()"
    )
    let result = try check(source: source, moduleName: "Job", maxStates: 100)
    guard case .temporalViolated(let violation) = result else {
        Issue.record("expected temporal violation, got \(result)")
        return
    }
    #expect(violation.actions == ["Stuttering"])
    #expect(violation.trace.count == 2)
    #expect(violation.trace.last?.state.first?.value
        == .enumeration(typeName: "Status", caseName: "queued"))
}

private func flapSource(sendTag: String) -> String {
    """
    enum Server { case up, down }
    var server: Server = .up
    var isSent = false
    /// @fair
    func flap() {
        server = server == .up ? .down : .up
    }
    /// \(sendTag)
    func send() {
        guard server == .up && !isSent else { return }
        isSent = true
    }
    /// @eventually
    func delivers() -> Bool { isSent }
    """
}

@Test func weakFairnessDoesNotCoverAnActionThatKeepsSwitchingOff() throws {
    // The tla-ts flap example: send is enabled only while the server is
    // up, so weak fairness allows flapping forever without sending.
    let result = try check(
        source: flapSource(sendTag: "@fair"), moduleName: "Flap", maxStates: 100
    )
    guard case .temporalViolated(let violation) = result else {
        Issue.record("expected temporal violation, got \(result)")
        return
    }
    #expect(violation.property == "delivers")
    #expect(!violation.isStuttering)
    #expect(violation.loopBackToState == 1)
    #expect(violation.loopAction == "flap")
    #expect(violation.actions == ["flap"])
}

@Test func strongFairnessCoversTheFlappingAction() throws {
    let result = try check(
        source: flapSource(sendTag: "@strongFair"), moduleName: "Flap", maxStates: 100
    )
    #expect(result == .noViolationExhausted(exploredStates: 4))
}

private func signalSource(tag: String) -> String {
    """
    enum Light { case red, green }
    var light: Light = .red
    /// @fair
    func toggle() {
        light = light == .red ? .green : .red
    }
    /// \(tag)
    func green() -> Bool { light == .green }
    """
}

@Test func alwaysEventuallyHoldsOnALoop() throws {
    let result = try check(
        source: signalSource(tag: "@alwaysEventually"), moduleName: "Signal", maxStates: 100
    )
    #expect(result == .noViolationExhausted(exploredStates: 2))
}

@Test func eventuallyAlwaysFailsOnALoop() throws {
    let result = try check(
        source: signalSource(tag: "@eventuallyAlways"), moduleName: "Signal", maxStates: 100
    )
    guard case .temporalViolated(let violation) = result else {
        Issue.record("expected temporal violation, got \(result)")
        return
    }
    #expect(violation.kind == .eventuallyAlways)
    #expect(violation.loopBackToState == 1)
    #expect(violation.loopAction == "toggle")
}

@Test func eventuallyAlwaysHoldsWhenTheJobSettles() throws {
    let source = fairJobSource.replacingOccurrences(
        of: "@eventually", with: "@eventuallyAlways"
    )
    let result = try check(source: source, moduleName: "Job", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func alwaysEventuallyFailsWhenTheJobSettles() throws {
    // Once done, running never happens again: []<>running fails on the
    // stuttering run in done, where both fair actions are disabled.
    let source = fairJobSource
        .replacingOccurrences(of: "@eventually", with: "@alwaysEventually")
        .replacingOccurrences(of: "status == .done", with: "status == .running")
    let result = try check(source: source, moduleName: "Job", maxStates: 100)
    guard case .temporalViolated(let violation) = result else {
        Issue.record("expected temporal violation, got \(result)")
        return
    }
    #expect(violation.isStuttering)
    #expect(violation.actions == ["start", "finish", "Stuttering"])
}

@Test func leadsToHoldsWithFairnessAndFailsWithout() throws {
    let leadsTo = """
    var isDone: Bool { status == .done }
    /// @leadsTo isDone
    func isRunning() -> Bool { status == .running }
    """
    let fair = fairJobSource
        .replacingOccurrences(of: "/// @eventually\nfunc finishes() -> Bool { status == .done }",
                              with: leadsTo)
    #expect(try check(source: fair, moduleName: "Job", maxStates: 100)
        == .noViolationExhausted(exploredStates: 3))

    let unfair = jobSource
        .replacingOccurrences(of: "/// @eventually\nfunc finishes() -> Bool { status == .done }",
                              with: leadsTo)
    let result = try check(source: unfair, moduleName: "Job", maxStates: 100)
    guard case .temporalViolated(let violation) = result else {
        Issue.record("expected temporal violation, got \(result)")
        return
    }
    #expect(violation.property == "isRunning")
    #expect(violation.kind == .leadsTo(target: "isDone"))
    #expect(violation.actions == ["start", "Stuttering"])
}

@Test func constraintCutsTheSearch() throws {
    // The tla-ts constraint counter: without the constraint the search
    // is unbounded; with it, three states and the invariant holds.
    let result = try check(source: """
    var count = 0
    func increment() { count += 1 }
    /// @constraint
    func small() -> Bool { count < 3 }
    func notNegative() -> Bool { count >= 0 }
    """, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func constraintIsNotAnInvariant() throws {
    // TLC checks invariants on a generated successor even when a
    // state constraint excludes it from the search (conformance
    // corpus, slice 16), so count = 3 is reported even though it is
    // never explored. The constraint itself is not an invariant.
    let result = try check(source: """
    var count = 0
    func increment() { count += 1 }
    /// @constraint
    func small() -> Bool { count < 3 }
    func neverThree() -> Bool { count != 3 }
    """, moduleName: "Counter", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.invariant == "neverThree")
    #expect(violation.trace.count == 4)
}

@Test func temporalPredicateIsNotAnInvariant() throws {
    // finishes is false in the initial state; if it were also checked
    // as an invariant the fair job would fail immediately.
    let result = try check(source: fairJobSource, moduleName: "Job", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func boundReachedLeavesLivenessUndecided() throws {
    let result = try check(source: """
    var count = 0
    /// @fair
    func increment() { count += 1 }
    /// @eventually
    func reachesThree() -> Bool { count == 3 }
    """, moduleName: "Counter", maxStates: 3)
    #expect(result == .temporalUndecidedWithinBound(
        exploredStates: 3, bound: 3, properties: ["reachesThree"]
    ))
}

@Test func invariantViolationBeatsTemporalViolation() throws {
    // Both fail; the safety violation is found during the search and
    // reported first (the order is fixed here, not incidental).
    let result = try check(source: """
    var count = 0
    func increment() { if count < 2 { count += 1 } }
    func small() -> Bool { count < 2 }
    /// @eventually
    func reachesFive() -> Bool { count == 5 }
    """, moduleName: "Counter", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected invariant violation, got \(result)")
        return
    }
    #expect(violation.invariant == "small")
}

@Test func crashBeatsTemporalViolation() throws {
    let result = try check(source: """
    var queue: [Int] = []
    func consume() { queue.removeFirst() }
    /// @eventually
    func nonempty() -> Bool { !queue.isEmpty }
    """, moduleName: "Queue", maxStates: 100)
    guard case .crashed = result else {
        Issue.record("expected crash, got \(result)")
        return
    }
}

@Test func deadlockIsNotReportedByDefault() throws {
    // tla-ts does not report deadlock for a source file by default:
    // the fair job ends in done, where no action can run, and passes.
    let result = try check(source: fairJobSource, moduleName: "Job", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func deadlockIsReportedWhenAsked() throws {
    let result = try check(
        source: fairJobSource, moduleName: "Job", maxStates: 100, checkDeadlock: true
    )
    guard case .deadlocked(let deadlock) = result else {
        Issue.record("expected deadlock, got \(result)")
        return
    }
    #expect(deadlock.actions == ["start", "finish"])
    #expect(deadlock.trace.last?.state.first?.value
        == .enumeration(typeName: "Status", caseName: "done"))
    #expect(deadlock.exploredStates == 3)
}

@Test func deadlockBeatsTemporalViolationWhenAsked() throws {
    // With deadlock checking on, the stalled job reports the deadlock
    // (tla-ts reports deadlock before liveness).
    let result = try check(
        source: jobSource, moduleName: "Job", maxStates: 100, checkDeadlock: true
    )
    guard case .deadlocked(let deadlock) = result else {
        Issue.record("expected deadlock, got \(result)")
        return
    }
    #expect(deadlock.actions == ["start", "finish"])
}

@Test func constraintBoundaryIsNotADeadlock() throws {
    // At count = 2 the only successor is cut by the constraint, but
    // increment is still enabled in the model: not a deadlock.
    let result = try check(source: """
    var count = 0
    func increment() { count += 1 }
    /// @constraint
    func small() -> Bool { count < 3 }
    """, moduleName: "Counter", maxStates: 100, checkDeadlock: true)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func fairnessIgnoresStepsThatChangeNothing() throws {
    // WF_vars: an action whose step leaves every variable unchanged is
    // a stuttering step, so fairness does not force progress through it.
    let result = try check(source: """
    var count = 0
    /// @fair
    func touch() { count = count }
    /// @eventually
    func positive() -> Bool { count > 0 }
    """, moduleName: "Counter", maxStates: 100)
    guard case .temporalViolated(let violation) = result else {
        Issue.record("expected temporal violation, got \(result)")
        return
    }
    #expect(violation.actions == ["Stuttering"])
}

@Test func fairnessIsPerArgumentInstance() throws {
    // As tla-ts prints it: \\A to \\in -3..3 : WF_vars(set(to)). Each
    // argument instance is fair on its own, so set(to: 2) cannot be
    // skipped forever while it stays enabled.
    let result = try check(source: """
    var count = 0
    /// @fair
    func set(to: Int) {
        guard to >= 0 && to <= 2 else { return }
        count = to
    }
    /// @eventually
    func reachesTwo() -> Bool { count == 2 }
    """, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func temporalCodegenEmitsFairnessAndProperties() throws {
    let tla = try compile(source: fairJobSource, moduleName: "Job")
    #expect(tla.contains("Spec == /\\ Init"))
    #expect(tla.contains("/\\ WF_vars(start)"))
    #expect(tla.contains("/\\ WF_vars(finish)"))
    #expect(tla.contains("finishes == status = \"done\""))
    #expect(tla.contains("finishesProperty == <>finishes"))
}

@Test func temporalCodegenEmitsEachOperatorShape() throws {
    let tla = try compile(source: """
    var count = 0
    /// @strongFair
    func increment(by amount: Int) { count += amount }
    /// @alwaysEventually
    func positive() -> Bool { count > 0 }
    /// @eventuallyAlways
    func settled() -> Bool { count > 0 }
    var isPositive: Bool { count > 0 }
    /// @leadsTo isPositive
    func started() -> Bool { count > 0 }
    /// @constraint
    func small() -> Bool { count < 3 }
    """, moduleName: "Counter")
    #expect(tla.contains("/\\ \\A amount \\in -3..3 : SF_vars(increment(amount))"))
    #expect(tla.contains("positiveProperty == []<>positive"))
    #expect(tla.contains("settledProperty == <>[]settled"))
    #expect(tla.contains("startedProperty == started ~> isPositive"))
    #expect(tla.contains("\\* CONSTRAINT small"))
}

@Test func tagPlacementAndSpellingErrorsAreClear() {
    let cases: [(source: String, fragment: String)] = [
        // Unknown tag (a typo must not silently become a comment).
        ("""
        var count = 0
        func increment() { count += 1 }
        /// @eventualy
        func positive() -> Bool { count > 0 }
        """, "unknown tag '@eventualy'"),
        // Temporal tag on an action.
        ("""
        var count = 0
        /// @eventually
        func increment() { count += 1 }
        """, "@eventually"),
        // Fairness tag on a predicate.
        ("""
        var count = 0
        func increment() { count += 1 }
        /// @fair
        func positive() -> Bool { count > 0 }
        """, "@fair"),
        // Tag on a state variable.
        ("""
        /// @eventually
        var count = 0
        func increment() { count += 1 }
        """, "state variable"),
        // Temporal predicate with parameters.
        ("""
        var count = 0
        func increment() { count += 1 }
        /// @eventually
        func exceeds(limit: Int) -> Bool { count > limit }
        """, "parameters"),
        // leadsTo without a target, and with an unknown target.
        ("""
        var count = 0
        func increment() { count += 1 }
        /// @leadsTo
        func started() -> Bool { count > 0 }
        """, "@leadsTo"),
        ("""
        var count = 0
        func increment() { count += 1 }
        /// @leadsTo nowhere
        func started() -> Bool { count > 0 }
        """, "nowhere"),
        // Both fairness tags on one action.
        ("""
        var count = 0
        /// @fair
        /// @strongFair
        func increment() { count += 1 }
        """, "both"),
        // A tag detached from its declaration by a blank line.
        ("""
        var count = 0
        func increment() { count += 1 }
        /// @eventually

        func positive() -> Bool { count > 0 }
        """, "immediately above"),
    ]
    for (source, fragment) in cases {
        #expect(throws: TLAError.self) {
            try compile(source: source, moduleName: "Counter")
        }
        do {
            _ = try compile(source: source, moduleName: "Counter")
            Issue.record("expected error containing '\(fragment)'")
        } catch {
            #expect("\(error)".contains(fragment), "error '\(error)' should mention '\(fragment)'")
        }
    }
}

@Test func ordinaryCommentsAreNotTags() throws {
    // Only doc comments carry tags; a plain comment mentioning one is
    // prose, and a doc comment without tags is prose too.
    let result = try check(source: """
    var count = 0
    // @eventually this will grow
    func increment() { if count < 1 { count += 1 } }
    /// Whether the counter has started.
    func started() -> Bool { count >= 0 }
    """, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 2))
}

@Test func structMembersCanCarryTags() throws {
    let result = try check(source: """
    enum Status { case queued, done }
    struct Job {
        var status: Status = .queued
        /// @fair
        mutating func finish() {
            guard status == .queued else { return }
            status = .done
        }
        /// @eventually
        func finishes() -> Bool { status == .done }
    }
    """, moduleName: "Job", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 2))
}

@Test func multipleTemporalTagsOnOnePredicate() throws {
    // Both properties are checked; the first violated one in tag
    // order is reported.
    let result = try check(source: signalSource(tag: "@alwaysEventually")
        .replacingOccurrences(
            of: "/// @alwaysEventually",
            with: "/// @alwaysEventually\n/// @eventuallyAlways"
        ), moduleName: "Signal", maxStates: 100)
    guard case .temporalViolated(let violation) = result else {
        Issue.record("expected temporal violation, got \(result)")
        return
    }
    #expect(violation.kind == .eventuallyAlways)
    let tla = try compile(source: signalSource(tag: "@alwaysEventually")
        .replacingOccurrences(
            of: "/// @alwaysEventually",
            with: "/// @alwaysEventually\n/// @eventuallyAlways"
        ), moduleName: "Signal")
    #expect(tla.contains("greenAlwaysEventuallyProperty == []<>green"))
    #expect(tla.contains("greenEventuallyAlwaysProperty == <>[]green"))
}

@Test func constraintFalseInInitialStateStopsThere() throws {
    // A constraint-excluded initial state is invariant-checked but
    // never added to the search: TLC reports 0 distinct states.
    let result = try check(source: """
    var count = 5
    func increment() { count += 1 }
    /// @constraint
    func small() -> Bool { count < 3 }
    func notNegative() -> Bool { count >= 0 }
    """, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 0))
}

@Test func temporalPredicateCrashIsACrash() throws {
    let result = try check(source: """
    var queue: [Int] = []
    func produce() { if queue.count < 1 { queue.append(1) } }
    /// @eventually
    func headIsOne() -> Bool { queue[0] == 1 }
    """, moduleName: "Queue", maxStates: 100)
    guard case .crashed(let crash) = result else {
        Issue.record("expected crash, got \(result)")
        return
    }
    #expect(crash.message.contains("headIsOne"))
}

@Test func leadsToWhereTargetAlreadyHolds() throws {
    // P and Q in the same state: the obligation is already met there.
    let result = try check(source: """
    var count = 0
    func increment() { if count < 2 { count += 1 } }
    var atLeastOne: Bool { count >= 1 }
    /// @leadsTo atLeastOne
    func positive() -> Bool { count >= 1 }
    """, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}
