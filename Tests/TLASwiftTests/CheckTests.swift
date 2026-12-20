import Testing
@testable import TLASwift

@Test func checkReportsBoundedWhenSearchIsCutOff() throws {
    // count <= 3 holds for the first states, but increment is unbounded, so
    // a small bound must report "no violation within bound", not a proof.
    let result = try check(source: """
    var count = 0
    func increment() { count += 1 }
    func small() -> Bool { count <= 3 }
    """, moduleName: "Counter", maxStates: 3)
    #expect(result == .noViolationWithinBound(exploredStates: 3, bound: 3))
}

@Test func checkReportsExhaustedForGuardedCounter() throws {
    let result = try check(source: """
    var count = 0
    func increment() {
        if count < 3 {
            count += 1
        }
    }
    func bounded() -> Bool { count <= 3 }
    """, moduleName: "Bounded", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 4))
}

@Test func checkFindsViolationInInitialState() throws {
    let result = try check(source: """
    var count = 5
    func increment() { count += 1 }
    func small() -> Bool { count < 3 }
    """, moduleName: "Counter", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == [])
    #expect(violation.trace.count == 1)
    #expect(violation.exploredStates == 1)
}

@Test func checkExploresBothActionsAndFindsShortestTrace() throws {
    let result = try check(source: """
    var count = 0
    func increment() { count += 1 }
    func decrement() {
        if count > 0 {
            count -= 1
        }
    }
    func small() -> Bool { count < 2 }
    """, moduleName: "Counter", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["increment", "increment"])
    #expect(violation.trace.last?.state == [VariableValue(name: "count", value: .int(2))])
}

@Test func checkHandlesBoolAndStringState() throws {
    let result = try check(source: """
    var phase = "idle"
    var started = false
    func start() {
        if !started {
            started = true
            phase = "running"
        }
    }
    func consistent() -> Bool { !started || phase == "running" }
    """, moduleName: "Phase", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 2))
}

@Test func checkWithNoInvariantsExhaustsFiniteModel() throws {
    let result = try check(source: """
    var flag = false
    func turnOn() { flag = true }
    """, moduleName: "Flag", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 2))
}

@Test func checkRejectsNonPositiveBound() {
    #expect(throws: TLAError.invalidBound(0)) {
        try check(source: counterSource, moduleName: "Counter", maxStates: 0)
    }
}
