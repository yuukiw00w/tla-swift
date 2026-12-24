import Testing
@testable import TLASwift

// Sixth slice: locals, helpers, computed properties, for-in, struct sugar.

@Test func localLetInActionSubstitutesSequentially() throws {
    let source = """
    var balance = 0
    var fees = 0

    func deposit(amount: Int) {
        guard amount > 0 else { return }
        let fee = amount + 1
        balance += amount
        fees += fee
    }

    func small() -> Bool {
        let limit = 3
        return balance < limit
    }
    """
    let tla = try compile(source: source, moduleName: "Fees")
    #expect(tla.contains("fees' = fees + amount + 1"))
    #expect(tla.contains("small == balance < 3"))
    let result = try check(source: source, moduleName: "Fees", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["deposit(amount: 3)"])
}

@Test func localVarCanBeReassignedAndMutated() throws {
    let source = """
    var total = 0

    func add(amount: Int) {
        var running = amount
        running += 1
        running = running * 2
        total = running
    }

    func bounded() -> Bool { total <= 8 }
    """
    // amount max 3: (3 + 1) * 2 = 8, so the invariant holds everywhere.
    let result = try check(source: source, moduleName: "Local", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 7))
}

@Test func localShadowingAndLetAssignmentAreErrors() {
    let shadowState = """
    var count = 0
    func bump() {
        let count = 1
        count += 1
    }
    """
    #expect(throws: TLAError.self) { try compile(source: shadowState, moduleName: "M") }

    let assignLet = """
    var count = 0
    func bump() {
        let step = 1
        step = 2
        count += step
    }
    """
    #expect(throws: TLAError.self) { try compile(source: assignLet, moduleName: "M") }

    let branchScope = """
    var count = 0
    func bump() {
        if count < 3 {
            let step = 1
            count += step
        }
        count += step
    }
    """
    #expect(throws: TLAError.self) { try compile(source: branchScope, moduleName: "M") }
}

@Test func pureHelperIsEmittedAsOperator() throws {
    let source = """
    var balance = 0

    func fee(for amount: Int) -> Int {
        amount > 0 ? 1 : 0
    }

    func deposit(amount: Int) {
        guard amount > 0 else { return }
        balance += amount - fee(for: amount)
    }

    func small() -> Bool { balance < 3 }
    """
    let tla = try compile(source: source, moduleName: "Fees")
    #expect(tla.contains("fee(amount) == IF amount > 0 THEN 1 ELSE 0"))
    #expect(tla.contains("balance' = balance + (amount - fee(amount))"))
    // A deposit nets amount - 1, so 2 then 3 reaches 3 in two steps.
    let result = try check(source: source, moduleName: "Fees", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["deposit(amount: 2)", "deposit(amount: 3)"])
}

@Test func helpersCallHelpersAndBoolHelperWithParameters() throws {
    let source = """
    var count = 0

    func doubled(_ value: Int) -> Int { value * 2 }
    func quadrupled(_ value: Int) -> Int { doubled(doubled(value)) }
    func isPositive(_ value: Int) -> Bool { value > 0 }

    func bump(amount: Int) {
        guard isPositive(amount) else { return }
        count = quadrupled(amount)
    }

    func small() -> Bool { count < 12 }
    """
    let tla = try compile(source: source, moduleName: "Helpers")
    // Dependency order: doubled is defined before quadrupled uses it.
    let doubledIndex = tla.range(of: "doubled(value) ==")!.lowerBound
    let quadrupledIndex = tla.range(of: "quadrupled(value) ==")!.lowerBound
    #expect(doubledIndex < quadrupledIndex)
    let result = try check(source: source, moduleName: "Helpers", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["bump(amount: 3)"])
}

@Test func helperErrorsAreClear() {
    let recursive = """
    var count = 0
    func f(_ value: Int) -> Int { f(value) }
    func bump() { count = f(1) }
    """
    #expect(throws: TLAError.self) { try compile(source: recursive, moduleName: "M") }

    let mutual = """
    var count = 0
    func f(_ value: Int) -> Int { g(value) }
    func g(_ value: Int) -> Int { f(value) }
    func bump() { count = f(1) }
    """
    #expect(throws: TLAError.self) { try compile(source: mutual, moduleName: "M") }

    let readsState = """
    var count = 0
    func current() -> Int { count }
    func bump() { count = current() }
    """
    #expect(throws: TLAError.self) { try compile(source: readsState, moduleName: "M") }

    let wrongLabel = """
    var count = 0
    func fee(for amount: Int) -> Int { amount }
    func bump() { count = fee(amount: 1) }
    """
    #expect(throws: TLAError.self) { try compile(source: wrongLabel, moduleName: "M") }

    let unknown = """
    var count = 0
    func bump() { count = missing(1) }
    """
    #expect(throws: TLAError.self) { try compile(source: unknown, moduleName: "M") }
}

@Test func computedPropertyReadsState() throws {
    let source = """
    enum Account { case alice, bob }
    var balances: [Account: Int] = [.alice: 2, .bob: 2]
    var total: Int { balances[.alice] + balances[.bob] }

    func transfer(amount: Int) {
        guard amount > 0 else { return }
        guard balances[.alice] >= amount else { return }
        balances[.alice] -= amount
        balances[.bob] += amount
    }

    func conserved() -> Bool { total == 4 }
    """
    let tla = try compile(source: source, moduleName: "Bank")
    #expect(tla.contains("total == balances[\"alice\"] + balances[\"bob\"]"))
    #expect(tla.contains("conserved == total = 4"))
    let result = try check(source: source, moduleName: "Bank", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func computedBoolIsNotAnInvariantByItself() throws {
    // Declaring `var small: Bool` states a derived value, not a proof
    // obligation; only the invariant function asserts it.
    let source = """
    var count = 0
    var small: Bool { count < 3 }
    func increment() { count += 1 }
    """
    let result = try check(source: source, moduleName: "Counter", maxStates: 5)
    #expect(result == .noViolationWithinBound(exploredStates: 5, bound: 5))
}

@Test func computedCycleIsAnError() {
    let source = """
    var count = 0
    var a: Int { b + 1 }
    var b: Int { a + 1 }
    func bump() { count = a }
    """
    #expect(throws: TLAError.self) { try compile(source: source, moduleName: "M") }
}

@Test func forInAllCasesUnrolls() throws {
    let source = """
    enum Account { case alice, bob }
    var balances: [Account: Int] = [.alice: 2, .bob: 2]

    func chargeFee() {
        for account in Account.allCases {
            balances[account] -= 1
        }
    }

    func noOverdraft() -> Bool { balances[.alice] >= 0 && balances[.bob] >= 0 }
    """
    let tla = try compile(source: source, moduleName: "Fees")
    #expect(tla.contains("EXCEPT ![\"alice\"]"))
    #expect(tla.contains("EXCEPT ![\"bob\"]"))
    let result = try check(source: source, moduleName: "Fees", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["chargeFee", "chargeFee", "chargeFee"])
}

@Test func forInLiteralAndRangeUnroll() throws {
    let source = """
    var total = 0

    func addAll() {
        for value in [1, 2] {
            total += value
        }
        for step in 1...2 {
            total += step
        }
    }

    func small() -> Bool { total < 6 }
    """
    // One call adds 1 + 2 + 1 + 2 = 6.
    let result = try check(source: source, moduleName: "Loop", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["addAll"])
}

@Test func forInDynamicSetBranchesOverOrders() throws {
    // Swift set iteration order is unspecified. Subtracting then
    // recording the last visited account can end at either account, so
    // both orders must be explored: an invariant that only one order
    // violates is still violated.
    let source = """
    enum Account { case alice, bob }
    var pending: Set<Account> = [.alice, .bob]
    var last: Account = .alice

    func drain() {
        for account in pending {
            last = account
        }
        pending = []
    }

    func lastIsAlice() -> Bool { pending.isEmpty == false || last == .alice }
    """
    let result = try check(source: source, moduleName: "Drain", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["drain"])
    #expect(violation.trace.last?.state.last?.value == .enumeration(typeName: "Account", caseName: "bob"))
}

@Test func forInDynamicArrayUnrolls() throws {
    // Dynamic-array iteration landed in the ninety-third
    // slice (bounded unrolling against the entry length);
    // this was a clear error before that.
    let source = """
    var queue: [Int] = [1, 2]
    var total = 0
    func sum() {
        if total == 0 {
            for value in queue {
                total += value
            }
        }
    }
    func small() -> Bool { total <= 3 }
    """
    #expect(
        try check(source: source, moduleName: "M", maxStates: 100)
            == .noViolationExhausted(exploredStates: 2))
}

@Test func structCounterMatchesTopLevelSpelling() throws {
    let structSource = """
    struct Counter {
        var count = 0

        mutating func increment() {
            self.count += 1
        }

        func small() -> Bool {
            count < 3
        }
    }
    """
    let structTLA = try compile(source: structSource, moduleName: "Counter")
    let topLevelTLA = try compile(source: counterSource, moduleName: "Counter")
    #expect(structTLA == topLevelTLA)

    let result = try check(source: structSource, moduleName: "Counter", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["increment", "increment", "increment"])
}

@Test func structWithComputedAndHelper() throws {
    let source = """
    enum Account { case alice, bob }

    struct Bank {
        var balances: [Account: Int] = [.alice: 2, .bob: 2]
        var total: Int { balances[.alice] + balances[.bob] }

        func fee(for amount: Int) -> Int { amount > 0 ? 1 : 0 }

        mutating func transfer(amount: Int) {
            guard amount > 0 else { return }
            balances[.alice] -= amount + fee(for: amount)
            balances[.bob] += amount
        }

        func noOverdraft() -> Bool { balances[.alice] >= 0 }
    }
    """
    let tla = try compile(source: source, moduleName: "Bank")
    #expect(tla.contains("total == balances[\"alice\"] + balances[\"bob\"]"))
    #expect(tla.contains("fee(amount) =="))
    let result = try check(source: source, moduleName: "Bank", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["transfer(amount: 2)"])
}

@Test func structErrorsAreClear() {
    let twoStructs = """
    struct A { var x = 0 }
    struct B { var y = 0 }
    """
    #expect(throws: TLAError.self) { try compile(source: twoStructs, moduleName: "M") }

    // A nested struct type is supported since the
    // eighty-fifth slice, held as state through a property
    // of the type (Slice85Tests); declaring one without
    // holding it is not an error.
    let nested = """
    struct A {
        struct B { var y = 0 }
        var x = 0
    }
    """
    #expect(throws: Never.self) { try compile(source: nested, moduleName: "M") }

    let mixed = """
    var count = 0
    struct Counter {
        var total = 0
        mutating func bump() { total += 1 }
    }
    """
    #expect(throws: TLAError.self) { try compile(source: mixed, moduleName: "M") }

    let notMutating = """
    struct Counter {
        var count = 0
        func increment() { count += 1 }
    }
    """
    #expect(throws: TLAError.self) { try compile(source: notMutating, moduleName: "M") }
}

@Test func invariantReferencedFromActionIsDefinedBeforeUse() throws {
    let source = """
    var count = 0
    func small() -> Bool { count < 3 }
    func increment() {
        guard small() && count < 2 else { return }
        count += 1
    }
    """
    let tla = try compile(source: source, moduleName: "Counter")
    // small is used by increment, so its definition moves before Init
    // and is not repeated after Spec.
    #expect(tla.components(separatedBy: "small ==").count == 2)
    let smallIndex = tla.range(of: "small ==")!.lowerBound
    let initIndex = tla.range(of: "Init ==")!.lowerBound
    #expect(smallIndex < initIndex)
    let result = try check(source: source, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func helperEnumArgumentAndComputedCallingHelper() throws {
    let source = """
    enum Account { case alice, bob }
    var balances: [Account: Int] = [.alice: 2, .bob: 2]
    func other(_ account: Account) -> Account {
        account == .alice ? .bob : .alice
    }
    var alicePlusOther: Int { balances[.alice] + balances[other(.alice)] }
    func conserved() -> Bool { alicePlusOther == 4 }
    func noop() { balances[.alice] = balances[.alice] }
    """
    let result = try check(source: source, moduleName: "Bank", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 1))
}

@Test func localCollectionMutationAndSetLiteralLoop() throws {
    let source = """
    enum Account { case alice, bob }
    var seen: Set<Account> = []
    var total = 0
    func collect() {
        var local: Set<Account> = []
        for account in [.alice, .bob] {
            local.insert(account)
        }
        seen = local
        var queue = [1, 2]
        queue.append(3)
        total = queue.count
    }
    func done() -> Bool { seen.count < 2 || total == 3 }
    """
    let result = try check(source: source, moduleName: "Collect", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 2))
}

@Test func dynamicSetLoopUsesSnapshot() throws {
    // Inserting during iteration does not extend the iteration: the
    // snapshot is the set as it was when the loop started.
    let source = """
    enum Account { case alice, bob }
    var pending: Set<Account> = [.alice]
    var visits = 0
    func drain() {
        guard visits == 0 else { return }
        for account in pending {
            visits += 1
            pending.insert(.bob)
        }
    }
    func once() -> Bool { visits <= 1 }
    """
    let result = try check(source: source, moduleName: "Drain", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 2))
}
