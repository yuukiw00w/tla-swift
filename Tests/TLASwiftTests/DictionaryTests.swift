import Testing
@testable import TLASwift

// A dictionary state variable is a total function over a finite key
// domain: an enum's cases, or the String keys it is initialised with.
// In TLA+ it is a record, as tla-ts prints a TypeScript object
// (`balances = [alice |-> 2, bob |-> 2]`), and an update is EXCEPT.
// Deviation from Swift: subscript reads the value type, not an Optional,
// because the function is total over its key domain.

@Test func compileDictionaryBankTransferShape() throws {
    let tla = try compile(source: """
    enum Account { case alice, bob }
    var balances: [Account: Int] = [.alice: 2, .bob: 2]
    func transfer(from: Account, to: Account, amount: Int) {
        guard balances[from] >= amount else { return }
        balances[from] -= amount
        balances[to] += amount
    }
    func noOverdraft() -> Bool {
        balances[.alice] >= 0 && balances[.bob] >= 0
    }
    """, moduleName: "Bank")
    #expect(tla.contains("Init == balances = [alice |-> 2, bob |-> 2]"))
    #expect(tla.contains("balances[from] >= amount"))
    #expect(tla.contains(
        "balances' = [[balances EXCEPT ![from] = balances[from] - amount] "
            + "EXCEPT ![to] = [balances EXCEPT ![from] = balances[from] - amount][to] + amount]"
    ))
    #expect(tla.contains("noOverdraft == balances[\"alice\"] >= 0 /\\ balances[\"bob\"] >= 0"))
}

@Test func checkDictionaryTransferViolatesWithNegativeAmount() throws {
    let result = try check(source: """
    enum Account { case alice, bob }
    var balances: [Account: Int] = [.alice: 2, .bob: 2]
    func transfer(from: Account, to: Account, amount: Int) {
        balances[from] -= amount
        balances[to] += amount
    }
    func noOverdraft() -> Bool {
        balances[.alice] >= 0 && balances[.bob] >= 0
    }
    """, moduleName: "Bank", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["transfer(from: .alice, to: .bob, amount: -3)"])
    #expect(violation.trace.last?.state == [
        VariableValue(name: "balances", value: .dictionary([
            DictionaryEntry(
                key: .enumeration(typeName: "Account", caseName: "alice"), value: .int(5)
            ),
            DictionaryEntry(
                key: .enumeration(typeName: "Account", caseName: "bob"), value: .int(-1)
            ),
        ])),
    ])
    // The trace value prints Swift-like.
    #expect(violation.trace.last?.state.first?.value.description == "[.alice: 5, .bob: -1]")
}

@Test func checkGuardedDictionaryTransferExhausts() throws {
    let result = try check(source: """
    enum Account { case alice, bob }
    var balances: [Account: Int] = [.alice: 2, .bob: 2]
    func transfer(from: Account, to: Account, amount: Int) {
        guard amount > 0 else { return }
        guard balances[from] >= amount else { return }
        balances[from] -= amount
        balances[to] += amount
    }
    func noOverdraft() -> Bool {
        balances[.alice] >= 0 && balances[.bob] >= 0
    }
    """, moduleName: "Bank", maxStates: 100)
    // Total conserved at 4, neither negative: alice ranges over 0...4.
    #expect(result == .noViolationExhausted(exploredStates: 5))
}

@Test func stringKeyedDictionary() throws {
    let tla = try compile(source: """
    var scores: [String: Int] = ["alice": 2, "bob": 2]
    func award() { scores["alice"] += 1 }
    func small() -> Bool { scores["alice"] < 3 }
    """, moduleName: "Scores")
    #expect(tla.contains("Init == scores = [alice |-> 2, bob |-> 2]"))
    #expect(tla.contains("scores' = [scores EXCEPT ![\"alice\"] = scores[\"alice\"] + 1]"))
    let result = try check(source: """
    var scores: [String: Int] = ["alice": 2, "bob": 2]
    func award() { scores["alice"] += 1 }
    func small() -> Bool { scores["alice"] < 3 }
    """, moduleName: "Scores", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.trace.last?.state.first?.value.description == "[\"alice\": 3, \"bob\": 2]")
}

@Test func dictionaryInferredFromQualifiedKeysAndEquality() throws {
    let result = try check(source: """
    enum Account { case alice, bob }
    var balances = [Account.alice: 2, Account.bob: 2]
    func reset() { balances = [.alice: 2, .bob: 2] }
    func drain() { balances[.alice] = 0 }
    func untouched() -> Bool { balances == [.alice: 2, .bob: 2] }
    """, moduleName: "Bank", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["drain"])
}

@Test func dictionaryErrorsAreSemantic() throws {
    // Missing a case: the function would not be total over Account.
    #expect(throws: TLAError.self) {
        try compile(source: """
        enum Account { case alice, bob }
        var balances: [Account: Int] = [.alice: 2]
        func noop() { balances[.alice] = 2 }
        func ok() -> Bool { true }
        """, moduleName: "Bank")
    }
    // Duplicate key.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var scores: [String: Int] = ["alice": 2, "alice": 3]
        func noop() { scores["alice"] = 2 }
        func ok() -> Bool { true }
        """, moduleName: "Scores")
    }
    // Unknown literal key: outside the initial key domain.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var scores: [String: Int] = ["alice": 2]
        func award() { scores["carol"] += 1 }
        func ok() -> Bool { true }
        """, moduleName: "Scores")
    }
    // Dynamic String key: its domain {"", "a", "b"} is not a subset of
    // the dictionary's keys, so the read would not be total.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var scores: [String: Int] = ["alice": 2, "bob": 2]
        var seen = 0
        func look(name: String) { seen = scores[name] }
        func ok() -> Bool { true }
        """, moduleName: "Scores")
    }
    // Dictionary parameter: domain explosion, not supported yet.
    #expect(throws: TLAError.self) {
        try compile(source: """
        enum Account { case alice, bob }
        var seen = 0
        func take(balances: [Account: Int]) { seen = balances[.alice] }
        func ok() -> Bool { true }
        """, moduleName: "Bank")
    }
    // Wrong key type.
    #expect(throws: TLAError.self) {
        try compile(source: """
        enum Account { case alice, bob }
        var balances: [Account: Int] = [.alice: 2, .bob: 2]
        func award() { balances["alice"] += 1 }
        func ok() -> Bool { true }
        """, moduleName: "Bank")
    }
}
