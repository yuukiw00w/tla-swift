import Testing
@testable import TLASwift

// Thirty-ninth slice: a wider prover fragment (array length,
// set cardinality, dictionary-entry sums, division by a
// constant, a limited square) and automatic strengthening
// suggestions. Length and cardinality become nonnegative
// abstract variables; append/tail shift them exactly, set
// insert/remove bound them between the old cardinality and
// one more/less. Soundness is unchanged: infeasibility of the
// enlarged system is a proof, and a witness still has to
// verify by exact evaluation.

private let boundedQueue = """
    enum Item { case a, b }
    var queue: [Item] = []
    var received: [Item] = []
    func produce(item: Item) {
        guard queue.count < 2 && queue.count + received.count < 3
        else { return }
        queue.append(item)
    }
    func consume() {
        guard let head = queue.first else { return }
        received.append(head)
        queue.removeFirst()
    }
    var totalBounded: Bool { queue.count + received.count <= 3 }
    func bounded() -> Bool {
        received.count <= 3 && queue.count <= 2
    }
    """

@Test func queueLengthInvariantIsProved() throws {
    // The length invariant alone is not inductive (queue 1,
    // received 3 satisfies it and consume breaks it); the
    // total-length lemma strengthens it to a proof, and the
    // suggestion search finds that lemma on its own.
    let alone = try proveWithSuggestions(
        source: boundedQueue, moduleName: "Queue")
    guard case .refuted = alone.result else {
        Issue.record("expected refuted alone, got \(alone.result)")
        return
    }
    #expect(alone.suggestedLemmas == ["totalBounded"])
    let result = try prove(
        source: boundedQueue, moduleName: "Queue",
        lemmas: ["totalBounded"])
    guard case .proved = result else {
        Issue.record("expected proved, got \(result)")
        return
    }
}

@Test func unguardedQueueLengthIsRefutedWithAConcreteQueue() throws {
    let source = """
        enum Item { case a, b }
        var queue: [Item] = []
        func produce(item: Item) {
            queue.append(item)
        }
        func short() -> Bool { queue.count <= 2 }
        """
    let result = try prove(source: source, moduleName: "Queue")
    guard case .refuted(let counterexample) = result else {
        Issue.record("expected refuted, got \(result)")
        return
    }
    let before = Dictionary(
        uniqueKeysWithValues: counterexample.before.map {
            ($0.name, $0.value)
        })
    let after = Dictionary(
        uniqueKeysWithValues: (counterexample.after ?? []).map {
            ($0.name, $0.value)
        })
    guard case .array(let beforeQueue) = before["queue"],
          case .array(let afterQueue) = after["queue"]
    else {
        Issue.record("expected array queues in \(counterexample)")
        return
    }
    #expect(beforeQueue.count == 2)
    #expect(afterQueue.count == 3)
}

@Test func setCardinalityInvariantIsProved() throws {
    let source = """
        enum User { case u1, u2, u3 }
        var active: Set<User> = []
        func activate(user: User) {
            guard active.count < 2 else { return }
            active.insert(user)
        }
        func deactivate(user: User) {
            active.remove(user)
        }
        func atMostTwo() -> Bool { active.count <= 2 }
        """
    let result = try prove(source: source, moduleName: "Users")
    guard case .proved = result else {
        Issue.record("expected proved, got \(result)")
        return
    }
}

@Test func dictionaryEntrySumIsProvedConserved() throws {
    let source = """
        enum Account { case alice, bob }
        var balances: [Account: Int] = [.alice: 2, .bob: 2]
        func transfer(from: Account, to: Account, amount: Int) {
            guard amount > 0 else { return }
            if balances[from] < amount { return }
            balances[from] -= amount
            balances[to] += amount
        }
        var total: Int { balances[.alice] + balances[.bob] }
        func conserved() -> Bool { total == 4 }
        """
    let result = try prove(source: source, moduleName: "Bank")
    guard case .proved = result else {
        Issue.record("expected proved, got \(result)")
        return
    }
}

@Test func divisionByConstantIsInTheFragment() throws {
    let source = """
        var x = 0
        func step() {
            guard x < 10 else { return }
            x += 2
        }
        func halfBounded() -> Bool { x / 2 <= 5 }
        """
    let result = try prove(source: source, moduleName: "Half")
    guard case .proved = result else {
        Issue.record("expected proved, got \(result)")
        return
    }
}

@Test func squareLowerBoundIsProvedButUpperBoundStaysUndecided() throws {
    let lower = """
        var x = 0
        func step() { x += 1 }
        func squareNonnegative() -> Bool { x * x >= 0 }
        """
    let lowerResult = try prove(source: lower, moduleName: "Square")
    guard case .proved = lowerResult else {
        Issue.record("expected proved, got \(lowerResult)")
        return
    }
    // No tangent bundle proves an upper bound on a square;
    // the answer stays undecided, never a guessed proof.
    let upper = """
        var x = 0
        func step() {
            guard x < 3 else { return }
            x += 1
        }
        func squareBounded() -> Bool { x * x <= 9 }
        """
    let upperResult = try prove(source: upper, moduleName: "Square")
    guard case .undecided = upperResult else {
        Issue.record("expected undecided, got \(upperResult)")
        return
    }
}

// MARK: - Strengthening suggestions

@Test func strengtheningSuggestionFindsTheLemma() throws {
    let source = """
        var x = 0
        var y = 0
        func step() {
            guard y < 3 else { return }
            x += 1
            y += 1
        }
        var inSync: Bool { x == y }
        func small() -> Bool { x <= 3 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "Sync")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas == ["inSync"])
    // The suggestion really does prove when conjoined.
    let strengthened = try prove(
        source: source, moduleName: "Sync",
        lemmas: attempt.suggestedLemmas)
    #expect(strengthened.isProved)
}

@Test func strengtheningSuggestionCanNeedAPair() throws {
    let source = """
        var x = 0
        var y = 0
        var z = 0
        func step() {
            guard z < 3 else { return }
            x += 1
            y += 1
            z += 1
        }
        var xEqualsY: Bool { x == y }
        var yEqualsZ: Bool { y == z }
        func small() -> Bool { x <= 3 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "Sync")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas == ["xEqualsY", "yEqualsZ"])
}

@Test func strengtheningSuggestionMissesCleanly() throws {
    let source = """
        var x = 0
        func step() { x += 1 }
        var nonnegative: Bool { x >= 0 }
        func small() -> Bool { x <= 3 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "Counter")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas.isEmpty)
}

@Test func provedAttemptSuggestsNothing() throws {
    let attempt = try proveWithSuggestions(
        source: boundedQueue, moduleName: "Queue",
        lemmas: ["totalBounded"])
    #expect(attempt.result.isProved)
    #expect(attempt.suggestedLemmas.isEmpty)
}

@Test func quantifiedDictionaryInvariantIsProved() throws {
    // \A a \in DOMAIN balances: balances[a] >= 0; the prover
    // enumerates the dictionary's finite key domain into
    // entry constraints.
    let source = """
        ---- MODULE Bank ----
        EXTENDS Integers
        VARIABLES balances
        Accounts == {"alice", "bob"}
        Init == balances = [a \\in Accounts |-> 2]
        Transfer(from, to, amount) ==
            /\\ amount > 0
            /\\ balances[from] >= amount
            /\\ balances' = [balances EXCEPT
                ![from] = balances[from] - amount,
                ![to] = balances[to] + amount]
        Next == \\E from, to \\in Accounts, amount \\in 1..3:
            Transfer(from, to, amount)
        NoOverdraft == \\A a \\in DOMAIN balances: balances[a] >= 0
        ====
        """
    let result = try proveTLA(source: source)
    guard case .proved = result else {
        Issue.record("expected proved, got \(result)")
        return
    }
}

@Test func tlaLengthAndCardinalityAreInTheFragment() throws {
    let source = """
        ---- MODULE Queue ----
        EXTENDS Sequences, FiniteSets
        VARIABLES queue, active
        Init == queue = <<>> /\\ active = {}
        Produce == Len(queue) < 2 /\\ queue' = Append(queue, 1)
                    /\\ UNCHANGED active
        Join(u) == Cardinality(active) < 2
                    /\\ active' = active \\cup {u}
                    /\\ UNCHANGED queue
        Next == Produce \\/ \\E u \\in {1, 2, 3}: Join(u)
        Bounded == Len(queue) <= 2 /\\ Cardinality(active) <= 2
        ====
        """
    let result = try proveTLA(source: source)
    guard case .proved = result else {
        Issue.record("expected proved, got \(result)")
        return
    }
}
