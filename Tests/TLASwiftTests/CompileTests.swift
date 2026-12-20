import Testing
@testable import TLASwift

@Test func compileEmitsUnchangedForUntouchedVariables() throws {
    let tla = try compile(source: """
    var count = 0
    var flag = false
    func increment() { count += 1 }
    func toggle() { flag = !flag }
    """, moduleName: "Two")
    #expect(tla.contains("VARIABLES count, flag"))
    #expect(tla.contains("vars == <<count, flag>>"))
    #expect(tla.contains("Init ==\n    /\\ count = 0\n    /\\ flag = FALSE"))
    #expect(tla.contains("increment ==\n    /\\ count' = count + 1\n    /\\ UNCHANGED flag"))
    #expect(tla.contains("toggle ==\n    /\\ flag' = ~flag\n    /\\ UNCHANGED count"))
    #expect(tla.contains("Next == increment \\/ toggle"))
}

@Test func compileEmitsConstantsAndUsesThem() throws {
    let tla = try compile(source: """
    let limit = 3
    var count = 0
    func increment() { count += 1 }
    func small() -> Bool { return count < limit }
    """, moduleName: "Limited")
    #expect(tla.contains("limit == 3"))
    #expect(tla.contains("VARIABLES count"))
    #expect(tla.contains("small == count < limit"))
}

@Test func compileGuardedActionBecomesEnablingCondition() throws {
    let tla = try compile(source: """
    var count = 0
    func increment() {
        if count < 3 {
            count += 1
        }
    }
    func bounded() -> Bool { count <= 3 }
    """, moduleName: "Bounded")
    #expect(tla.contains("increment ==\n    /\\ count < 3\n    /\\ count' = count + 1"))
}

@Test func compileIfElseBecomesDisjunction() throws {
    let tla = try compile(source: """
    var count = 0
    var up = true
    func step() {
        if up {
            count += 1
        } else {
            count -= 1
        }
    }
    """, moduleName: "Step")
    #expect(tla.contains("step ==\n    \\/"))
    #expect(tla.contains("/\\ up\n       /\\ count' = count + 1\n       /\\ UNCHANGED up"))
    #expect(tla.contains("/\\ ~up\n       /\\ count' = count - 1\n       /\\ UNCHANGED up"))
}

@Test func compileSequentialStatementsSubstitutePreState() throws {
    // Swift runs statements in order; TLA+ primed equations all refer to the
    // pre-state, so `doubled` must become (count + 1) * 2, not count * 2.
    let tla = try compile(source: """
    var count = 0
    var doubled = 0
    func bump() {
        count += 1
        doubled = count * 2
    }
    """, moduleName: "Bump")
    #expect(tla.contains("count' = count + 1"))
    #expect(tla.contains("doubled' = (count + 1) * 2"))
}

@Test func compileOperatorsAndPrecedence() throws {
    let tla = try compile(source: """
    var count = 0
    var flag = false
    func reset() { count = 0 }
    func ok() -> Bool { count >= 0 && count != 10 || flag }
    func neg() -> Bool { !(count < 0) }
    """, moduleName: "Ops")
    #expect(tla.contains("ok == (count >= 0 /\\ count /= 10) \\/ flag"))
    #expect(tla.contains("neg == ~(count < 0)"))
}

@Test func compileStringStateAndConcatenation() throws {
    let tla = try compile(source: """
    var phase = "idle"
    func start() { phase = phase + "!" }
    func known() -> Bool { phase == "idle" || phase == "idle!" }
    """, moduleName: "Phase")
    #expect(tla.contains("Init == phase = \"idle\""))
    #expect(tla.contains("start == phase' = phase \\o \"!\""))
    #expect(tla.contains("known == phase = \"idle\" \\/ phase = \"idle!\""))
}

@Test func compileAcceptsAnnotationsCommentsAndSemicolons() throws {
    let tla = try compile(source: """
    // a counter /* with a nested /* comment */ inside */
    var count: Int = 0;
    func increment() { count += 1; }
    func small() -> Bool { count < 3 }
    """, moduleName: "Counter")
    #expect(tla.contains("increment == count' = count + 1"))
}

@Test func compileNegativeInitialValue() throws {
    let tla = try compile(source: """
    var balance = -5
    func deposit() { balance += 10 }
    """, moduleName: "Account")
    #expect(tla.contains("Init == balance = -5"))
}
