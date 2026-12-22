import Testing
@testable import TLASwift

// Sixtieth slice: element-sum proof variables. The sum of
// an integer array's or set's elements
// (`queue.reduce(0, +)`, `pending.reduce(0, +)`) is a
// linear proof variable: append adds the element exactly,
// tail subtracts the head (the same fresh variable a
// `queue.first` read linearises to, so a consume step
// cancels), insert/remove split on membership, and an
// array update subtracts the old element (shared with a
// subscript read). Shapes the fragment cannot relate --
// a set literal with a repeated non-literal element --
// stay undecided rather than guessed. Lemma synthesis
// gains element-sum atoms, so a missing total over a
// queue or a set can be suggested; a suggestion is still
// only reported when the conjoined proof succeeds.

@Test func provesAppendElementSumBound() throws {
    let source = """
        var queue: [Int] = []
        func produce(amount: Int) {
            guard amount >= 0
                && queue.reduce(0, +) + amount <= 10
            else { return }
            queue.append(amount)
        }
        func bounded() -> Bool { queue.reduce(0, +) <= 10 }
        """
    let result = try prove(
        source: source, moduleName: "AppendSum")
    #expect(result.isProved)
}

@Test func provesConsumeElementSumCancellation() throws {
    // The head moved into `received` is the head the tail
    // subtracts, so the total is preserved exactly.
    let source = """
        var queue: [Int] = []
        var received = 0
        func produce(amount: Int) {
            guard amount >= 0
                && received + queue.reduce(0, +) + amount <= 10
            else { return }
            queue.append(amount)
        }
        func consume() {
            guard let head = queue.first else { return }
            received += head
            queue.removeFirst()
        }
        func bounded() -> Bool {
            received + queue.reduce(0, +) <= 10
        }
        """
    let result = try prove(
        source: source, moduleName: "ConsumeSum")
    #expect(result.isProved)
}

@Test func provesSetInsertRemoveElementSum() throws {
    // Insert splits: already present keeps the sum, absent
    // adds the element (bounded by the guard). Remove of a
    // nonnegative element never raises the sum.
    let source = """
        var pending: Set<Int> = []
        func insert(amount: Int) {
            guard amount >= 0
                && pending.reduce(0, +) + amount <= 10
            else { return }
            pending.insert(amount)
        }
        func remove(amount: Int) {
            guard amount >= 0 else { return }
            pending.remove(amount)
        }
        func bounded() -> Bool { pending.reduce(0, +) <= 10 }
        """
    let result = try prove(
        source: source, moduleName: "SetSum")
    #expect(result.isProved)
}

@Test func provesArrayUpdateElementSum() throws {
    // Replacing the head by no more than the old head
    // cannot raise the sum; the subscript read and the
    // update share the old-element variable.
    let source = """
        var queue: [Int] = [1, 2]
        func replaceHead(value: Int) {
            guard !queue.isEmpty && value <= queue[0]
            else { return }
            queue[0] = value
        }
        func bounded() -> Bool { queue.reduce(0, +) <= 10 }
        """
    let result = try prove(
        source: source, moduleName: "UpdateSum")
    #expect(result.isProved)
}

@Test func provesDictionaryValuesElementSum() throws {
    // `balances.values.reduce(0, +)` is the entry total
    // the quantified synthesis of slice 59 renders; a
    // transfer preserves it.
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
        func bounded() -> Bool {
            balances.values.reduce(0, +) == 9
        }
        """
    let result = try prove(
        source: source, moduleName: "ValuesSum")
    #expect(result.isProved)
}

@Test func repeatedSetLiteralElementSumStaysUndecided() throws {
    // `{amount, amount}` collapses to one element, so its
    // sum is `amount`, not `2 * amount`; the fragment
    // refuses the shape instead of guessing either way.
    let source = """
        var pending: Set<Int> = []
        func load(amount: Int) {
            guard amount >= 0 && amount <= 10 else { return }
            pending = [amount, amount]
        }
        func bounded() -> Bool { pending.reduce(0, +) <= 10 }
        """
    let result = try prove(
        source: source, moduleName: "RepeatedSetSum")
    guard case .undecided = result else {
        Issue.record("expected undecided, got \(result)")
        return
    }
}

@Test func synthesisesQueueElementSumLemma() throws {
    // `received <= 10` alone is not inductive: flushing
    // a queue holding a large total steps it over. The
    // missing fact is the element total, which no count
    // atom can express.
    let source = """
        var queue: [Int] = []
        var received = 0
        func produce(amount: Int) {
            guard amount >= 0
                && received + queue.reduce(0, +) + amount <= 10
            else { return }
            queue.append(amount)
        }
        func flush() {
            received += queue.reduce(0, +)
            queue = []
        }
        func bounded() -> Bool { received <= 10 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "QueueSumSynth")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == [
        "queue.reduce(0, +) + received <= 10"])
}

@Test func synthesisesSetElementSumLemma() throws {
    // The set analogue: clearing moves the whole element
    // sum into `done`, so `done <= 10` needs the pending
    // total as its strengthening lemma.
    let source = """
        var pending: Set<Int> = []
        var done = 0
        func insert(amount: Int) {
            guard amount >= 0
                && done + pending.reduce(0, +) + amount <= 10
            else { return }
            pending.insert(amount)
        }
        func clear() {
            done += pending.reduce(0, +)
            pending = []
        }
        func bounded() -> Bool { done <= 10 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "SetSumSynth")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == [
        "pending.reduce(0, +) + done <= 10"])
}

@Test func falseElementSumInvariantGetsNoLemma() throws {
    // Appending positive amounts without a total guard
    // really does break the bound; nothing is suggested.
    let source = """
        var queue: [Int] = []
        func produce(amount: Int) {
            guard amount > 0 else { return }
            queue.append(amount)
        }
        func bounded() -> Bool { queue.reduce(0, +) <= 10 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "FalseSum")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas.isEmpty)
}

@Test func elementSumCompilesChecksAndGeneratesTLA() throws {
    let source = """
        var queue: [Int] = [1, 2]
        func produce(amount: Int) {
            guard amount > 0 else { return }
            queue.append(amount)
        }
        func bounded() -> Bool { queue.reduce(0, +) <= 4 }
        """
    let tla = try compile(source: source, moduleName: "SumTLA")
    #expect(tla.contains("RECURSIVE ElementSumSeq(_)"))
    #expect(tla.contains("bounded == ElementSumSeq(queue) <= 4"))
    let result = try check(
        source: source, moduleName: "SumTLA", maxStates: 1000)
    guard case .violated = result else {
        Issue.record("expected violated, got \(result)")
        return
    }
}

@Test func dslElementSumMatchesSourceFrontend() throws {
    let model = TLAModel {
        let received = Var("received", initial: 0)
        let queue = Var("queue", initial: [Int]())
        Action("produce", Param<Int>("amount")) { amount in
            Guard(amount >= 0
                && received + queue.sum + amount <= 10)
            Append(queue, amount)
        }
        Action("flush") {
            Assign(received, received + queue.sum)
            Assign(queue, Term<[Int]>([]))
        }
        Invariant("bounded", received <= 10)
    }
    let source = """
        var received = 0
        var queue: [Int] = []
        func produce(amount: Int) {
            guard amount >= 0
                && received + queue.reduce(0, +) + amount <= 10
            else { return }
            queue.append(amount)
        }
        func flush() {
            received += queue.reduce(0, +)
            queue = []
        }
        func bounded() -> Bool { received <= 10 }
        """
    #expect(
        try compile(model, moduleName: "SumQueue")
            == compile(source: source, moduleName: "SumQueue"))
    let attempt = try proveWithSuggestions(
        model, moduleName: "SumQueue")
    #expect(attempt.synthesizedLemmas == [
        "received + queue.reduce(0, +) <= 10"])
}

@Test func generatedElementSumTLARoundTrips() throws {
    // The recursive helper the generator emits parses and
    // evaluates in the TLA+ frontend, so the generated
    // module checks with the same verdict.
    let source = """
        var queue: [Int] = [1, 2]
        func produce(amount: Int) {
            guard amount > 0 else { return }
            queue.append(amount)
        }
        func bounded() -> Bool { queue.reduce(0, +) <= 4 }
        """
    let tla = try compile(source: source, moduleName: "SumRoundTrip")
    let result = try checkTLA(source: tla, maxStates: 1000)
    guard case .violated = result else {
        Issue.record("expected violated, got \(result)")
        return
    }
}
