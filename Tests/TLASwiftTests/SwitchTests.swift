import Testing
@testable import TLASwift

// switch lowers to the same ActionPaths as if/else: each case is a path
// whose enabling condition is subject == pattern (default: none of the
// other patterns). Exhaustiveness follows the Swift compiler.

@Test func compileEnumSwitchBecomesGuardedPaths() throws {
    let tla = try compile(source: """
    enum Account { case alice, bob }
    var alice = 2
    var bob = 2
    func debit(from: Account, amount: Int) {
        switch from {
        case .alice:
            alice -= amount
        case .bob:
            bob -= amount
        }
    }
    """, moduleName: "Bank")
    #expect(tla.contains("from = \"alice\""))
    #expect(tla.contains("alice' = alice - amount"))
    #expect(tla.contains("from = \"bob\""))
    #expect(tla.contains("bob' = bob - amount"))
    #expect(tla.contains(
        "Next == \\E from \\in {\"alice\", \"bob\"}, amount \\in -3..3 : debit(from, amount)"
    ))
}

@Test func checkSwitchDispatchesOnState() throws {
    let result = try check(source: """
    enum Phase { case idle, running, done }
    var phase: Phase = .idle
    var ticks = 0
    func step() {
        switch phase {
        case .idle:
            phase = .running
        case .running:
            ticks += 1
            phase = .done
        case .done:
            ticks += 10
        }
    }
    func small() -> Bool { ticks < 10 }
    """, moduleName: "Phase", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["step", "step", "step"])
    #expect(violation.trace.last?.state == [
        VariableValue(name: "phase", value: .enumeration(typeName: "Phase", caseName: "done")),
        VariableValue(name: "ticks", value: .int(11)),
    ])
}

@Test func switchIntPatternsAndDefault() throws {
    let source = """
    var count = 0
    var label = "none"
    func classify() {
        switch count {
        case 0:
            label = "zero"
        case 1, 2:
            label = "small"
        default:
            label = "big"
        }
        count += 1
    }
    func neverBig() -> Bool { label != "big" }
    """
    let tla = try compile(source: source, moduleName: "Classify")
    #expect(tla.contains("count = 0"))
    #expect(tla.contains("count = 1 \\/ count = 2"))
    // default is the negation of every other pattern.
    #expect(tla.contains("~(count = 0 \\/ count = 1 \\/ count = 2)"))
    let result = try check(source: source, moduleName: "Classify", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["classify", "classify", "classify", "classify"])
}

@Test func switchBoolAndStringPatterns() throws {
    let result = try check(source: """
    var on = false
    var phase = "idle"
    var hits = 0
    func poke() {
        switch on {
        case true:
            hits += 1
        case false:
            on = true
        }
        switch phase {
        case "idle":
            phase = "running"
        default:
            phase = "idle"
        }
    }
    func few() -> Bool { hits < 1 }
    """, moduleName: "Poke", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["poke", "poke"])
}

@Test func switchAfterGuardAndReturnInCase() throws {
    // Guards before the switch compose with case conditions; return in a
    // case ends that path (later statements do not run on it).
    let result = try check(source: """
    enum Account { case alice, bob }
    var alice = 2
    var bob = 2
    var fees = 0
    func debit(from: Account, amount: Int) {
        guard amount > 0 else { return }
        switch from {
        case .alice:
            alice -= amount
            return
        case .bob:
            bob -= amount
        }
        fees += 1
    }
    func noFees() -> Bool { fees == 0 }
    """, moduleName: "Bank", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    // The alice path returns before the fee, so the first violation is
    // the bob path charging a fee (amount 1 is tried before 2, 3).
    #expect(violation.actions == ["debit(from: .bob, amount: 1)"])
}

@Test func switchExhaustivenessMatchesSwiftCompiler() {
    // Enum switch missing a case, no default.
    #expect(throws: TLAError.self) {
        try compile(source: """
        enum Phase { case idle, running, done }
        var phase: Phase = .idle
        var ticks = 0
        func step() {
            switch phase {
            case .idle:
                ticks += 1
            case .running:
                ticks += 2
            }
        }
        """, moduleName: "Phase")
    }
    // Int switch without default.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var count = 0
        func step() {
            switch count {
            case 0:
                count = 1
            }
        }
        """, moduleName: "Counter")
    }
    // Bool switch with only true.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var on = false
        func step() {
            switch on {
            case true:
                on = false
            }
        }
        """, moduleName: "Switch")
    }
    // Missing case is fine with default; duplicate default is not.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var count = 0
        func step() {
            switch count {
            default:
                count = 1
            default:
                count = 2
            }
        }
        """, moduleName: "Counter")
    }
}

@Test func switchUnsupportedFormsFailClearly() {
    // fallthrough.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var count = 0
        func step() {
            switch count {
            case 0:
                count = 1
                fallthrough
            default:
                count = 2
            }
        }
        """, moduleName: "Counter")
    }
    // Pattern of the wrong type; unknown enum case in a pattern.
    #expect(throws: TLAError.self) {
        try compile(source: """
        enum Account { case alice, bob }
        var owner: Account = .alice
        var ticks = 0
        func step() {
            switch owner {
            case 0:
                ticks += 1
            default:
                ticks += 2
            }
        }
        """, moduleName: "Owner")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
        enum Account { case alice, bob }
        var owner: Account = .alice
        var ticks = 0
        func step() {
            switch owner {
            case .carol:
                ticks += 1
            default:
                ticks += 2
            }
        }
        """, moduleName: "Owner")
    }
    // where clause and value-binding pattern.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var count = 0
        func step() {
            switch count {
            case let value where value > 0:
                count = value
            default:
                count = 0
            }
        }
        """, moduleName: "Counter")
    }
}
