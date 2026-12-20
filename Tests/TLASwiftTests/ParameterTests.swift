import Testing
@testable import TLASwift

// Action parameters are nondeterministic inputs over the tla-ts bounds:
// Int is -3..3, Bool is BOOLEAN, String is {"", "a", "b"}. The domain comes
// from the type; there is no flag that changes it.

@Test func compileIntParameterQuantifiesOverBounds() throws {
    let tla = try compile(source: """
    var balance = 0
    func deposit(amount: Int) { balance += amount }
    func nonNegative() -> Bool { balance >= 0 }
    """, moduleName: "Account")
    #expect(tla.contains("deposit(amount) == balance' = balance + amount"))
    #expect(tla.contains("Next == \\E amount \\in -3..3 : deposit(amount)"))
}

@Test func compileBoolAndStringParameterDomains() throws {
    let tla = try compile(source: """
    var on = false
    var phase = "idle"
    func setOn(value: Bool) { on = value }
    func setPhase(value: String) { phase = value }
    """, moduleName: "Domains")
    #expect(tla.contains("setOn(value) =="))
    #expect(tla.contains("setPhase(value) =="))
    // The same parameter name in different actions is kept as-is: each
    // definition and each \\E binds its own name.
    #expect(tla.contains("Next ==\n    \\/ \\E value \\in BOOLEAN : setOn(value)"))
    #expect(tla.contains("    \\/ \\E value \\in {\"\", \"a\", \"b\"} : setPhase(value)"))
}

@Test func compileSeveralParametersAndMixedActions() throws {
    let tla = try compile(source: """
    var alice = 2
    var bob = 2
    func transfer(amount: Int, fee: Int) {
        alice -= amount + fee
        bob += amount
    }
    func reset() {
        alice = 2
        bob = 2
    }
    """, moduleName: "Bank")
    #expect(tla.contains("transfer(amount, fee) =="))
    #expect(tla.contains(
        "Next ==\n    \\/ \\E amount \\in -3..3, fee \\in -3..3 : transfer(amount, fee)\n    \\/ reset"
    ))
}

@Test func checkIntParameterFindsNegativeDeposit() throws {
    // amount = -3 is in the Int domain, so one deposit overdraws.
    let result = try check(source: """
    var balance = 0
    func deposit(amount: Int) { balance += amount }
    func nonNegative() -> Bool { balance >= 0 }
    """, moduleName: "Account", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.invariant == "nonNegative")
    #expect(violation.actions == ["deposit(amount: -3)"])
    #expect(violation.trace.last?.state == [VariableValue(name: "balance", value: .int(-3))])
    #expect(violation.exploredStates == 2)
}

@Test func checkBoolParameterTriesTrue() throws {
    let result = try check(source: """
    var on = false
    func setOn(value: Bool) { on = value }
    func staysOff() -> Bool { !on }
    """, moduleName: "Switch", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["setOn(value: true)"])
}

@Test func checkStringParameterTriesBoundedStrings() throws {
    let result = try check(source: """
    var phase = "idle"
    func setPhase(value: String) { phase = value }
    func neverA() -> Bool { phase != "a" }
    """, moduleName: "Phase", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    // "" is tried first and is fine; "a" violates.
    #expect(violation.actions == ["setPhase(value: \"a\")"])
    #expect(violation.exploredStates == 3)
}

@Test func checkSeveralParametersEnumerateEveryCombination() throws {
    let result = try check(source: """
    var count = 0
    func add(a: Int, b: Int) { count = a + b }
    func small() -> Bool { count < 6 }
    """, moduleName: "Add", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    // Only (3, 3) reaches 6, so every combination really was tried.
    #expect(violation.actions == ["add(a: 3, b: 3)"])
    #expect(violation.exploredStates == 13)
}

@Test func parameterLabelFormsAppearInTrace() throws {
    let unlabelled = try check(source: """
    var balance = 0
    func deposit(_ amount: Int) { balance += amount }
    func nonNegative() -> Bool { balance >= 0 }
    """, moduleName: "Account", maxStates: 100)
    guard case .violated(let first) = unlabelled else {
        Issue.record("expected violation, got \(unlabelled)")
        return
    }
    #expect(first.actions == ["deposit(-3)"])

    let labelled = try check(source: """
    var balance = 0
    func deposit(by amount: Int) { balance += amount }
    func nonNegative() -> Bool { balance >= 0 }
    """, moduleName: "Account", maxStates: 100)
    guard case .violated(let second) = labelled else {
        Issue.record("expected violation, got \(labelled)")
        return
    }
    #expect(second.actions == ["deposit(by: -3)"])
}

@Test func parameterNameCollisionsAreSemanticErrors() {
    // A parameter that shadows a state variable would be the same identifier
    // in the generated TLA+, so it is an error, not shadowing.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var balance = 0
        func deposit(balance: Int) { balance += balance }
        """, moduleName: "Account")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
        let limit = 3
        var balance = 0
        func deposit(limit: Int) { balance += limit }
        """, moduleName: "Account")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
        var balance = 0
        func deposit(amount: Int, amount: Int) { balance += amount }
        """, moduleName: "Account")
    }
}

@Test func assigningToParameterIsRejected() {
    #expect(throws: TLAError.self) {
        try compile(source: """
        var balance = 0
        func deposit(amount: Int) { amount += 1 }
        """, moduleName: "Account")
    }
}

@Test func invariantParametersAreRejected() {
    #expect(throws: TLAError.self) {
        try compile(source: """
        var balance = 0
        func atLeast(amount: Int) -> Bool { balance >= amount }
        """, moduleName: "Account")
    }
}

@Test func parameterTypeProblemsAreParseErrors() {
    // Missing annotation: the domain comes from the type, so it is required.
    #expect(throws: TLAError.self) {
        try compile(source: "var balance = 0\nfunc deposit(amount) { balance += amount }",
                    moduleName: "Account")
    }
    // Unsupported type.
    #expect(throws: TLAError.self) {
        try compile(source: "var balance = 0\nfunc deposit(amount: Double) { balance += 1 }",
                    moduleName: "Account")
    }
    // Default values: the domain already says what a caller may pass.
    #expect(throws: TLAError.self) {
        try compile(source: "var balance = 0\nfunc deposit(amount: Int = 1) { balance += amount }",
                    moduleName: "Account")
    }
}

@Test func parameterTypeMismatchIsRejected() {
    #expect(throws: TLAError.self) {
        try compile(source: """
        var balance = 0
        func deposit(amount: String) { balance += amount }
        """, moduleName: "Account")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
        var balance = 0
        func deposit(amount: Int) { balance = amount == 1 }
        """, moduleName: "Account")
    }
}

@Test func compileStringParameterConcatenation() throws {
    // The parameter's type must reach the printer, or `+` would print as
    // integer addition instead of sequence concatenation.
    let tla = try compile(source: """
    var phase = "idle"
    func setPhase(value: String) { phase = value + "!" }
    """, moduleName: "Phase")
    #expect(tla.contains("setPhase(value) == phase' = value \\o \"!\""))
}
