import Testing
@testable import TLASwift
import TLASwiftMacros

// Sixty-first slice: `allSatisfy` source syntax and
// all-elements bound synthesis. `queue.allSatisfy
// { $0 >= 0 }` is ordinary model syntax (parser, type
// checking, evaluation, TLA+ generation as a bounded
// universal, DSL and macro translation), restricted to
// a linear comparison bound on the element -- the shape
// the proof fragment decides. As a hypothesis it bounds
// the elements a step reads (the head a consume moves,
// a dictionary entry a transfer touches) and the
// element sum against the count; as a goal its negation
// is a violating element, which an append or update
// splits into "an old element" or "the new value".
// Lemma synthesis gains all-elements bounds over integer
// arrays and sets, so a missing element bound can be
// suggested; a suggestion is still only reported when
// the conjoined proof succeeds.

@Test func provesAllSatisfyAppendAndTailBounds() throws {
    let source = """
        var queue: [Int] = []
        func produce(amount: Int) {
            guard amount >= 0 && amount <= 5 else { return }
            queue.append(amount)
        }
        func consume() {
            guard !queue.isEmpty else { return }
            queue.removeFirst()
        }
        func nonneg() -> Bool {
            queue.allSatisfy { $0 >= 0 }
        }
        func atMostFive() -> Bool {
            queue.allSatisfy { $0 <= 5 }
        }
        """
    let result = try prove(
        source: source, moduleName: "AllSatisfyQueue")
    #expect(result.isProved)
}

@Test func allSatisfyHypothesisBoundsHead() throws {
    // `received >= 0` alone is not inductive: a queue
    // whose head is negative (a state the guard never
    // produced) steps it below zero. The all-elements
    // bound is the strengthening fact, and the prover
    // reads it onto the head the consume moves.
    let source = """
        var queue: [Int] = []
        var received = 0
        func produce(amount: Int) {
            guard amount >= 0 else { return }
            queue.append(amount)
        }
        func consume() {
            guard let head = queue.first else { return }
            received += head
            queue.removeFirst()
        }
        func nonneg() -> Bool {
            queue.allSatisfy { $0 >= 0 }
        }
        func receivedNonneg() -> Bool { received >= 0 }
        """
    let result = try prove(
        source: source, moduleName: "AllSatisfyHead")
    #expect(result.isProved)
}

@Test func provesSetAllSatisfyInsertRemove() throws {
    let source = """
        var pending: Set<Int> = []
        func insert(amount: Int) {
            guard amount >= 0 && amount <= 3 else { return }
            pending.insert(amount)
        }
        func remove(amount: Int) {
            pending.remove(amount)
        }
        func bounded() -> Bool {
            pending.allSatisfy { $0 >= 0 }
                && pending.allSatisfy { $0 <= 3 }
        }
        """
    let result = try prove(
        source: source, moduleName: "AllSatisfySet")
    #expect(result.isProved)
}

@Test func provesArrayUpdateAllSatisfy() throws {
    // The violating element of the updated queue is an
    // old element or the replacement value; the guard
    // bounds the value and the hypothesis the rest.
    let source = """
        var queue: [Int] = [1, 2]
        func replaceHead(value: Int) {
            guard !queue.isEmpty && value >= 0 else { return }
            queue[0] = value
        }
        func nonneg() -> Bool {
            queue.allSatisfy { $0 >= 0 }
        }
        """
    let result = try prove(
        source: source, moduleName: "AllSatisfyUpdate")
    #expect(result.isProved)
}

@Test func provesDictionaryValuesAllSatisfy() throws {
    // The quantified rendering slice 59 synthesises is
    // model syntax now: with the total, it proves the
    // three-account transfer by induction.
    let source = """
        enum Account { case alice, bob, carol }
        var balances: [Account: Int] = [
            .alice: 3, .bob: 3, .carol: 3]
        func transfer(from: Account, to: Account) {
            guard from != to && balances[from] > 0
            else { return }
            balances[from] -= 1
            balances[to] += 1
        }
        func total() -> Bool {
            balances.values.reduce(0, +) == 9
        }
        func nonneg() -> Bool {
            balances.values.allSatisfy { $0 >= 0 }
        }
        """
    let result = try prove(
        source: source, moduleName: "AllSatisfyValues")
    #expect(result.isProved)
}

@Test func refutesFalseAllSatisfyBound() throws {
    // Appending a negative amount really does break the
    // bound; the refutation verifies exactly.
    let source = """
        var queue: [Int] = []
        func produce(amount: Int) {
            guard amount >= -3 else { return }
            queue.append(amount)
        }
        func nonneg() -> Bool {
            queue.allSatisfy { $0 >= 0 }
        }
        """
    let result = try prove(
        source: source, moduleName: "FalseAllSatisfy")
    guard case .refuted = result else {
        Issue.record("expected refuted, got \(result)")
        return
    }
}

@Test func rejectsUnsupportedAllSatisfyPredicates() {
    // Only a linear comparison bound on the element is
    // supported; other shapes are refused by name rather
    // than silently miscompiled.
    let sources = [
        // A nonlinear predicate.
        """
        var queue: [Int] = []
        func ok() -> Bool {
            queue.allSatisfy { $0 * $0 >= 0 }
        }
        """,
        // The bound reads the element itself.
        """
        var queue: [Int] = []
        func ok() -> Bool {
            queue.allSatisfy { $0 <= $0 + 1 }
        }
        """,
        // A non-integer collection.
        """
        var names: [String] = []
        func ok() -> Bool {
            names.allSatisfy { $0 >= 0 }
        }
        """,
        // Not a comparison at all.
        """
        var queue: [Int] = []
        func ok() -> Bool { queue.allSatisfy { $0 } }
        """,
        // A second closure argument does not exist.
        """
        var queue: [Int] = []
        func ok() -> Bool {
            queue.allSatisfy { $1 >= 0 }
        }
        """,
        // Nested quantification in the predicate.
        """
        var queue: [Int] = []
        var pending: Set<Int> = []
        func ok() -> Bool {
            queue.allSatisfy {
                pending.allSatisfy { $0 >= 0 }
            }
        }
        """,
    ]
    for source in sources {
        #expect(throws: TLAError.self) {
            try compile(
                source: source, moduleName: "BadAllSatisfy")
        }
    }
}

@Test func allSatisfyCompilesChecksAndRoundTrips() throws {
    let source = """
        var queue: [Int] = [1, 2]
        var pending: Set<Int> = []
        func produce(amount: Int) {
            queue.append(amount)
        }
        func insert(amount: Int) {
            pending.insert(amount)
        }
        func nonneg() -> Bool {
            queue.allSatisfy { $0 >= 0 }
        }
        func small() -> Bool {
            pending.allSatisfy { $0 <= 3 }
        }
        """
    let tla = try compile(
        source: source, moduleName: "AllSatisfyTLA")
    #expect(tla.contains(
        "nonneg == \\A index \\in DOMAIN queue : "
            + "queue[index] >= 0"))
    #expect(tla.contains(
        "small == \\A element \\in pending : element <= 3"))
    let result = try check(
        source: source, moduleName: "AllSatisfyTLA",
        maxStates: 1000)
    guard case .violated = result else {
        Issue.record("expected violated, got \(result)")
        return
    }
    // The generated universal parses and evaluates in
    // the TLA+ frontend with the same verdict.
    let roundTripped = try checkTLA(
        source: tla, maxStates: 1000)
    guard case .violated = roundTripped else {
        Issue.record(
            "expected violated, got \(roundTripped)")
        return
    }
}

@Test func allSatisfyNamedClosureAndGuard() throws {
    // A named closure parameter and the parenthesised
    // form spell the same predicate, and the bound can
    // guard an action.
    let source = """
        var queue: [Int] = []
        var pending: Set<Int> = []
        var drained = 0
        func produce(amount: Int) {
            guard amount >= 0 else { return }
            queue.append(amount)
        }
        func drain() {
            guard queue.allSatisfy { amount in
                amount >= 0
            } else { return }
            drained += queue.reduce(0, +)
            queue = []
        }
        func small() -> Bool {
            pending.allSatisfy({ $0 <= 3 })
        }
        func drainedNonneg() -> Bool { drained >= 0 }
        """
    let result = try prove(
        source: source, moduleName: "AllSatisfyGuard")
    #expect(result.isProved)
}

@Test func synthesisesAllSatisfyLemma() throws {
    // `received >= 0` alone is not inductive, and no
    // count or element-sum fact strengthens it: a queue
    // holding [-5, 10] has a nonnegative total and still
    // consumes below zero. The missing fact is the
    // all-elements bound.
    let source = """
        var queue: [Int] = []
        var received = 0
        func produce(amount: Int) {
            guard amount >= 0 else { return }
            queue.append(amount)
        }
        func consume() {
            guard let head = queue.first else { return }
            received += head
            queue.removeFirst()
        }
        func receivedNonneg() -> Bool { received >= 0 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "AllSatisfySynth")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == [
        "queue.allSatisfy { $0 >= 0 }"])
}

@Test func dslAllSatisfyMatchesSourceFrontend() throws {
    let model = TLAModel {
        let queue = Var("queue", initial: [Int]())
        let pending = Var("pending", initial: Set<Int>())
        let received = Var("received", initial: 0)
        Action("produce", Param<Int>("amount")) { amount in
            Guard(amount >= 0)
            Append(queue, amount)
        }
        Action("consume") {
            Guard(!queue.isEmpty)
            Assign(received, received + queue[Term(0)])
            RemoveFirst(queue)
        }
        Invariant(
            "nonneg", queue.allSatisfy { $0 >= 0 })
        Invariant(
            "small", pending.allSatisfy { $0 <= 3 })
        Invariant("receivedNonneg", received >= 0)
    }
    let source = """
        var queue: [Int] = []
        var received = 0
        var pending: Set<Int> = []
        func produce(amount: Int) {
            guard amount >= 0 else { return }
            queue.append(amount)
        }
        func consume() {
            guard !queue.isEmpty else { return }
            received += queue[0]
            queue.removeFirst()
        }
        func nonneg() -> Bool {
            queue.allSatisfy { $0 >= 0 }
        }
        func small() -> Bool {
            pending.allSatisfy { $0 <= 3 }
        }
        func receivedNonneg() -> Bool { received >= 0 }
        """
    #expect(
        try compile(model, moduleName: "AllSatisfyDSL")
            == compile(
                source: source, moduleName: "AllSatisfyDSL"))
}

@Model
private struct MacroAllSatisfyQueue {
    var queue: [Int] = []
    var received = 0

    mutating func produce(amount: Int) {
        guard amount >= 0 else { return }
        queue.append(amount)
    }

    mutating func flush() {
        received += queue.reduce(0, +)
        queue = []
    }

    func nonneg() -> Bool {
        queue.allSatisfy { $0 >= 0 }
    }

    func receivedNonneg() -> Bool {
        received >= 0
    }
}

@Test func macroAllSatisfyAndReduceMatchSource() throws {
    let source = """
        var queue: [Int] = []
        var received = 0
        func produce(amount: Int) {
            guard amount >= 0 else { return }
            queue.append(amount)
        }
        func flush() {
            received += queue.reduce(0, +)
            queue = []
        }
        func nonneg() -> Bool {
            queue.allSatisfy { $0 >= 0 }
        }
        func receivedNonneg() -> Bool { received >= 0 }
        """
    #expect(
        try compile(
            MacroAllSatisfyQueue.tlaModel,
            moduleName: "MacroAllSatisfy")
            == compile(
                source: source, moduleName: "MacroAllSatisfy"))
}
