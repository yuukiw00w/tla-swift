import Testing
@testable import TLASwift

// Optionals follow tla-ts's `number | null`: nil is the TLC model value
// Null (declared CONSTANTS Null), and a parameter of optional type
// ranges over nil plus the wrapped type's bounds.

@Test func compileOptionalStateAndNullConstant() throws {
    let tla = try compile(source: """
    var pending: Int? = nil
    func submit(amount: Int) { pending = amount }
    func clear() { pending = nil }
    func empty() -> Bool { pending == nil }
    """, moduleName: "Pending")
    #expect(tla.contains("CONSTANTS Null"))
    #expect(tla.contains("Init == pending = Null"))
    #expect(tla.contains("submit(amount) == pending' = amount"))
    #expect(tla.contains("clear == pending' = Null"))
    #expect(tla.contains("empty == pending = Null"))
}

@Test func checkOptionalPendingRaceShape() throws {
    // The tla-ts separate-models shape: submit only into an empty slot,
    // process only a full one; the invariant says the processed value
    // is never negative, and a negative submission breaks it.
    let result = try check(source: """
    var pending: Int? = nil
    var processed = 0
    func submit(amount: Int) {
        guard pending == nil else { return }
        pending = amount
    }
    func process() {
        guard let value = pending else { return }
        processed = value
        pending = nil
    }
    func nonNegative() -> Bool { processed >= 0 }
    """, moduleName: "Pending", maxStates: 1000)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["submit(amount: -3)", "process"])
    #expect(violation.trace.last?.state == [
        VariableValue(name: "pending", value: .optional(nil)),
        VariableValue(name: "processed", value: .int(-3)),
    ])
}

@Test func optionalParameterDomainIncludesNil() throws {
    let tla = try compile(source: """
    var seen: Int? = nil
    func take(amount: Int?) { seen = amount }
    func ok() -> Bool { seen != nil || seen == nil }
    """, moduleName: "Take")
    #expect(tla.contains("Next == \\E amount \\in {Null} \\cup -3..3 : take(amount)"))
    let result = try check(source: """
    var seen: Int? = 0
    func take(amount: Int?) { seen = amount }
    func present() -> Bool { seen != nil }
    """, moduleName: "Take", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["take(amount: nil)"])
}

@Test func ifLetAndCoalesce() throws {
    let tla = try compile(source: """
    var pending: Int? = nil
    var total = 0
    func submit(amount: Int) { pending = amount }
    func addPending() {
        if let value = pending {
            total += value
        }
    }
    func addOrZero() { total += pending ?? 0 }
    func small() -> Bool { total < 3 }
    """, moduleName: "Pending")
    #expect(tla.contains("pending /= Null"))
    #expect(tla.contains("total' = total + pending"))
    #expect(tla.contains("IF pending = Null THEN 0 ELSE pending"))
    let result = try check(source: """
    var pending: Int? = 3
    var total = 0
    func addPending() {
        if let value = pending {
            total += value
            pending = nil
        }
    }
    func small() -> Bool { total < 3 }
    """, moduleName: "Pending", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["addPending"])
    #expect(violation.trace.last?.state.first?.value == .optional(nil))
}

@Test func optionalDictionaryValues() throws {
    // The finding-a-race shape: per-client optional reads.
    let result = try check(source: """
    enum Client { case alice, bob }
    var seen: [Client: Int?] = [.alice: nil, .bob: nil]
    func read(client: Client, value: Int) {
        guard seen[client] == nil else { return }
        seen[client] = value
    }
    func aliceUnseen() -> Bool { seen[.alice] == nil }
    """, moduleName: "Race", maxStates: 1000)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["read(client: .alice, value: -3)"])
    #expect(
        violation.trace.last?.state.first?.value.description == "[.alice: -3, .bob: nil]"
    )
}

@Test func optionalErrorsAreClear() throws {
    // Force unwrap: a model must not crash.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var pending: Int? = nil
        var total = 0
        func add() { total += pending! }
        func ok() -> Bool { true }
        """, moduleName: "Pending")
    }
    // Arithmetic on an optional without unwrapping.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var pending: Int? = nil
        var total = 0
        func add() { total = pending + 1 }
        func ok() -> Bool { true }
        """, moduleName: "Pending")
    }
    // nil with no annotation: the wrapped type is unknown.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var pending = nil
        func clear() { pending = nil }
        func ok() -> Bool { true }
        """, moduleName: "Pending")
    }
    // Assigning an optional to a non-optional.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var pending: Int? = nil
        var total = 0
        func copy() { total = pending }
        func ok() -> Bool { true }
        """, moduleName: "Pending")
    }
}
