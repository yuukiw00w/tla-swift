import Testing
@testable import TLASwift

let counterSource = """
var count = 0

func increment() {
    count += 1
}

func small() -> Bool {
    count < 3
}
"""

@Test func compileCounterMatchesTLATSReadmeShape() throws {
    let tla = try compile(source: counterSource, moduleName: "Counter")
    #expect(tla == """
    ---- MODULE Counter ----
    EXTENDS Integers, Sequences, FiniteSets, TLC
    VARIABLES count
    vars == <<count>>
    Init == count = 0
    increment == count' = count + 1
    Next == increment
    Spec == /\\ Init
            /\\ [][Next]_vars
    small == count < 3
    ====

    """)
}

@Test func checkCounterFindsViolationAfterThreeIncrements() throws {
    let result = try check(source: counterSource, moduleName: "Counter", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.invariant == "small")
    #expect(violation.actions == ["increment", "increment", "increment"])
    #expect(violation.trace.map { $0.state.first?.value } == [.int(0), .int(1), .int(2), .int(3)])
    #expect(violation.exploredStates == 4)
}
