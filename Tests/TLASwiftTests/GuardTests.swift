import Testing
@testable import TLASwift

// A guard is an enabling condition: when it does not hold the action does
// not fire for that state/arguments. It is not a stuttering step.

@Test func guardStatementBecomesEnablingCondition() throws {
    let tla = try compile(source: """
    var balance = 0
    func deposit(amount: Int) {
        guard amount > 0 else { return }
        balance += amount
    }
    """, moduleName: "Account")
    #expect(tla.contains(
        "deposit(amount) ==\n    /\\ amount > 0\n    /\\ balance' = balance + amount"
    ))
}

@Test func earlyReturnInIfBecomesEnablingCondition() throws {
    let tla = try compile(source: """
    var balance = 0
    func deposit(amount: Int) {
        if amount <= 0 { return }
        balance += amount
    }
    """, moduleName: "Account")
    #expect(tla.contains(
        "deposit(amount) ==\n    /\\ ~(amount <= 0)\n    /\\ balance' = balance + amount"
    ))
}

@Test func checkGuardedDepositExhausts() throws {
    // Two guards compose: only positive deposits that stay within the cap
    // fire, so the reachable balances are exactly 0...3. If a failed guard
    // stuttered instead of disabling, this would still exhaust, so the
    // compile tests above pin the shape and this pins the state count.
    let result = try check(source: """
    var balance = 0
    func deposit(amount: Int) {
        guard amount > 0 else { return }
        guard balance + amount <= 3 else { return }
        balance += amount
    }
    func capped() -> Bool { balance >= 0 && balance <= 3 }
    """, moduleName: "Account", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 4))
}

@Test func checkEarlyReturnDepositExhausts() throws {
    let result = try check(source: """
    var balance = 0
    func deposit(amount: Int) {
        if amount <= 0 { return }
        if balance + amount > 3 { return }
        balance += amount
    }
    func capped() -> Bool { balance >= 0 && balance <= 3 }
    """, moduleName: "Account", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 4))
}

@Test func guardWithoutParameters() throws {
    let result = try check(source: """
    var count = 0
    func increment() {
        guard count < 3 else { return }
        count += 1
    }
    func bounded() -> Bool { count <= 3 }
    """, moduleName: "Bounded", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 4))
}

@Test func returnAfterAssignmentEndsThatPath() throws {
    // `if up { count += 1; return }` then `count += 10` is +1 or +10,
    // never +11: statements after the return do not run on that path.
    let tla = try compile(source: """
    var count = 0
    var up = true
    func step() {
        if up {
            count += 1
            return
        }
        count += 10
    }
    """, moduleName: "Step")
    #expect(tla.contains("count' = count + 1"))
    #expect(tla.contains("count' = count + 10"))
    #expect(!tla.contains("count + 11"))
}

@Test func guardElseMustReturn() {
    #expect(throws: TLAError.self) {
        try compile(source: """
        var count = 0
        func increment() {
            guard count < 3 else { count = 0 }
            count += 1
        }
        """, moduleName: "Bounded")
    }
}

@Test func returnWithValueInActionIsRejected() {
    #expect(throws: TLAError.self) {
        try compile(source: """
        var count = 0
        func increment() {
            count += 1
            return count
        }
        """, moduleName: "Counter")
    }
}

@Test func guardConditionMustBeBool() {
    #expect(throws: TLAError.self) {
        try compile(source: """
        var count = 0
        func increment() {
            guard count else { return }
            count += 1
        }
        """, moduleName: "Counter")
    }
}

@Test func guardWithCommaConditions() throws {
    let tla = try compile(source: """
    var balance = 0
    func deposit(amount: Int) {
        guard amount > 0, balance + amount <= 3 else { return }
        balance += amount
    }
    """, moduleName: "Account")
    #expect(tla.contains("/\\ amount > 0\n    /\\ balance + amount <= 3"))
}
