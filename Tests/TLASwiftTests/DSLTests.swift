import Testing
@testable import TLASwift

// The result-builder DSL frontend lowers to the same IR as the source
// frontend, so the contract is equivalence: the same model written
// both ways generates identical TLA+ and identical check results.

private enum DSLAccount: ModelEnum { case alice, bob }
private enum DSLItem: ModelEnum { case a, b }
private enum DSLStatus: ModelEnum { case queued, running, done }
private enum DSLUser: ModelEnum { case u1, u2, u3 }

private func counterModel() -> TLAModel {
    TLAModel {
        let count = Var("count", initial: 0)
        Action("increment") {
            Assign(count, count + 1)
        }
        Invariant("small", count < 3)
    }
}

@Test func dslCounterMatchesSourceFrontend() throws {
    let source = """
        var count = 0
        func increment() { count += 1 }
        func small() -> Bool { count < 3 }
        """
    #expect(
        try compile(counterModel(), moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(counterModel(), moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

@Test func dslBankTransferMatchesSourceFrontend() throws {
    let model = TLAModel {
        let balances = Var(
            "balances", initial: [DSLAccount.alice: 2, .bob: 2])
        Action(
            "transfer",
            Param<DSLAccount>("from"), Param<DSLAccount>("to"),
            Param<Int>("amount")
        ) { from, to, amount in
            Guard(amount > 0)
            Guard(balances[from] >= amount)
            Assign(balances, from, balances[from] - amount)
            Assign(balances, to, balances[to] + amount)
        }
        Invariant(
            "noOverdraft",
            balances[.alice] >= 0 && balances[.bob] >= 0)
    }
    // The dictionary bank example, with the enum spelled as in the
    // DSL (the enum type name is part of the model either way).
    let source = """
        enum DSLAccount { case alice, bob }
        var balances: [DSLAccount: Int] = [.alice: 2, .bob: 2]
        func transfer(from: DSLAccount, to: DSLAccount, amount: Int) {
            guard amount > 0 else { return }
            guard balances[from] >= amount else { return }
            balances[from] -= amount
            balances[to] += amount
        }
        func noOverdraft() -> Bool {
            balances[.alice] >= 0 && balances[.bob] >= 0
        }
        """
    #expect(
        try compile(model, moduleName: "Bank")
            == compile(source: source, moduleName: "Bank")
    )
    let result = try check(model, moduleName: "Bank", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 5))
    #expect(
        result == (try check(source: source, moduleName: "Bank", maxStates: 100))
    )
}

@Test func dslBoundedQueueMatchesSourceFrontend() throws {
    let model = TLAModel {
        let queue = Var("queue", initial: [DSLItem]())
        let received = Var("received", initial: [DSLItem]())
        Action("produce", Param<DSLItem>("item")) { item in
            Guard(queue.count < 2 && queue.count + received.count < 3)
            Append(queue, item)
        }
        Action("consume") {
            IfLet("head", queue.first) { head in
                Append(received, head)
                RemoveFirst(queue)
            }
        }
        Invariant(
            "receivedIsBounded",
            received.count <= 3 && queue.count <= 2)
    }
    let source = """
        enum DSLItem { case a, b }
        var queue: [DSLItem] = []
        var received: [DSLItem] = []
        func produce(item: DSLItem) {
            guard queue.count < 2 && queue.count + received.count < 3 else { return }
            queue.append(item)
        }
        func consume() {
            guard let head = queue.first else { return }
            received.append(head)
            queue.removeFirst()
        }
        func receivedIsBounded() -> Bool {
            received.count <= 3 && queue.count <= 2
        }
        """
    #expect(
        try compile(model, moduleName: "Queue")
            == compile(source: source, moduleName: "Queue")
    )
    #expect(
        try check(model, moduleName: "Queue", maxStates: 1_000)
            == check(source: source, moduleName: "Queue", maxStates: 1_000)
    )
}

@Test func dslFairJobMatchesSourceFrontend() throws {
    let model = TLAModel {
        let status = Var("status", initial: DSLStatus.queued)
        Action("start", fairness: .weak) {
            Guard(status == .queued)
            Assign(status, .running)
        }
        Action("finish", fairness: .weak) {
            Guard(status == .running)
            Assign(status, .done)
        }
        Eventually("finishes", status == .done)
        LeadsTo("queuedLeadsToDone", status == .queued, to: "finishes")
    }
    let jobSource = """
        enum DSLStatus { case queued, running, done }
        var status: DSLStatus = .queued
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
        /// @leadsTo finishes
        func queuedLeadsToDone() -> Bool { status == .queued }
        """
    #expect(
        try compile(model, moduleName: "Job")
            == compile(source: jobSource, moduleName: "Job")
    )
    #expect(
        try check(model, moduleName: "Job", maxStates: 100)
            == .noViolationExhausted(exploredStates: 3)
    )
}

@Test func dslViewAndSymmetricMatchSourceFrontend() throws {
    let viewModel = TLAModel {
        let count = Var("count", initial: 0)
        let nonce = Var("nonce", initial: false)
        Action("commit", Param<Bool>("flag")) { flag in
            Guard(count < 2)
            Assign(count, count + 1)
            Assign(nonce, flag)
        }
        View("view", count)
        Invariant("bounded", count <= 2)
    }
    let viewSource = """
        var count = 0
        var nonce = false
        func commit(flag: Bool) {
            guard count < 2 else { return }
            count += 1
            nonce = flag
        }
        /// @view
        var view: Int { count }
        func bounded() -> Bool { count <= 2 }
        """
    #expect(
        try compile(viewModel, moduleName: "ViewNonce")
            == compile(source: viewSource, moduleName: "ViewNonce")
    )
    #expect(
        try check(viewModel, moduleName: "ViewNonce", maxStates: 100)
            == .noViolationExhausted(exploredStates: 3)
    )

    let symmetricModel = TLAModel {
        Symmetric(DSLUser.self)
        let active = Var("active", initial: Set<DSLUser>())
        Action("activate", Param<DSLUser>("user")) { user in
            Guard(active.count < 3)
            Insert(active, user)
        }
        Invariant("maxThree", active.count <= 3)
    }
    let symmetricSource = """
        /// @symmetric
        enum DSLUser { case u1, u2, u3 }
        var active: Set<DSLUser> = []
        func activate(user: DSLUser) {
            guard active.count < 3 else { return }
            active.insert(user)
        }
        func maxThree() -> Bool { active.count <= 3 }
        """
    #expect(
        try compile(symmetricModel, moduleName: "SymmetricUsers")
            == compile(source: symmetricSource, moduleName: "SymmetricUsers")
    )
    #expect(
        try check(symmetricModel, moduleName: "SymmetricUsers", maxStates: 100)
            == .noViolationExhausted(exploredStates: 4)
    )
}

/// A parameterised model family: the same declaration, instantiated
/// with different limits. The source frontend reads one file; the
/// DSL model is a value a function can return.
private func boundedCounter(limit: Int) -> TLAModel {
    TLAModel {
        let count = Var("count", initial: 0)
        let cap = Constant("limit", limit)
        Action("increment") {
            Guard(count < cap)
            Assign(count, count + 1)
        }
        Invariant("withinLimit", count <= cap)
    }
}

@Test func dslParameterisedFamilyReusesDeclaration() throws {
    #expect(
        try check(boundedCounter(limit: 2), moduleName: "Bounded", maxStates: 100)
            == .noViolationExhausted(exploredStates: 3)
    )
    #expect(
        try check(boundedCounter(limit: 5), moduleName: "Bounded", maxStates: 100)
            == .noViolationExhausted(exploredStates: 6)
    )
    let tla = try compile(boundedCounter(limit: 2), moduleName: "Bounded")
    #expect(tla.contains("limit == 2"))
}

/// Composition: a fragment is an array of components, spliced into a
/// larger model. Two counters, independent, in one model.
private func counterFragment(_ prefix: String) -> [ModelComponent] {
    let count = Var("\(prefix)Count", initial: 0)
    return [
        Action("\(prefix)Increment") {
            Guard(count < 2)
            Assign(count, count + 1)
        },
        Invariant("\(prefix)Small", count <= 2),
    ]
}

@Test func dslFragmentsCompose() throws {
    let model = TLAModel {
        counterFragment("a")
        counterFragment("b")
    }
    #expect(
        try check(model, moduleName: "TwoCounters", maxStates: 100)
            == .noViolationExhausted(exploredStates: 9)
    )
}

@Test func dslParameterBoundNarrowsDomain() throws {
    // An explicit bound (the source frontend's @bounded tag):
    // amount ranges over 1...2 only, so the deposit can never
    // overdraw. The generated
    // Next quantifies over the narrowed domain.
    let model = TLAModel {
        let balance = Var("balance", initial: 2)
        Action("deposit", Param<Int>("amount", in: 1...2)) { amount in
            Assign(balance, balance + amount)
        }
        Invariant("nonNegative", balance >= 0)
    }
    let tla = try compile(model, moduleName: "Deposit")
    #expect(tla.contains("Next == \\E amount \\in {1, 2} : deposit(amount)"))
    let result = try check(model, moduleName: "Deposit", maxStates: 100)
    #expect(!result.isViolation)
}

@Test func dslExpressionsCoverOperatorsAndIf() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let flag = Var("flag", initial: true)
        Action("step", Param<Int>("delta")) { delta in
            Guard(count > -5 && count < 5)
            If(flag && delta > 0) {
                Assign(count, count + delta * 2 - 1)
            } else: {
                Assign(count, count - 1)
            }
            Assign(flag, !flag)
        }
        Invariant("bounded", count >= -10 && count <= 10 || count == 0)
    }
    let result = try check(model, moduleName: "Step", maxStates: 1_000)
    #expect(!result.isViolation)
}

@Test func dslSemanticErrorsAreThrown() {
    let duplicate = TLAModel {
        let count = Var("count", initial: 0)
        Action("increment") { Assign(count, count + 1) }
        Action("increment") { Assign(count, count + 2) }
        Invariant("small", count < 3)
    }
    #expect(throws: TLAError.self) {
        try check(duplicate, moduleName: "Duplicate", maxStates: 10)
    }
    let badTarget = TLAModel {
        let count = Var("count", initial: 0)
        Action("increment") { Assign(count, count + 1) }
        LeadsTo("leads", count == 0, to: "missing")
    }
    #expect(throws: TLAError.self) {
        try check(badTarget, moduleName: "BadTarget", maxStates: 10)
    }
}
