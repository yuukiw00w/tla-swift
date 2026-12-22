import Testing
@testable import TLASwift

// Fifty-seventh slice: synthesised lemmas over more than
// plain integer variables. The candidate atoms widen to
// dictionary entries (`balances[.alice]`), array lengths
// and set cardinalities (`queue.count`), Bool variables
// (a fixed value, a pair equivalence, and guarded bounds
// `!open || x <= 2`), and coefficient forms (`a == 2 * b`);
// pair sums and differences also get the weakest bound
// that still excludes the counterexample (`queue.count +
// received.count <= 3`, not just the initial total). The
// contract is unchanged: a candidate is suggested only
// when conjoining it actually proves.

@Test func synthesisesDictionaryEntrySumLemma() throws {
    let source = """
        enum Account { case alice, bob }
        var balances: [Account: Int] = [.alice: 3, .bob: 3]
        func transfer() {
            guard balances[.bob] > 0 else { return }
            balances[.alice] += 1
            balances[.bob] -= 1
        }
        func bounded() -> Bool { balances[.alice] <= 6 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "DictSynth")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == [
        "balances[.alice] + balances[.bob] == 6"])
    let strengthened = try prove(
        source: source + """

            func total() -> Bool {
                balances[.alice] + balances[.bob] == 6
            }
            """,
        moduleName: "DictSynth")
    #expect(strengthened.isProved)
}

@Test func synthesisesQueueLengthSumBound() throws {
    // The prove-queue shape without the named lemma: the
    // initial total is 0, so the useful lemma is the
    // weakest sum bound excluding the counterexample
    // (queue 1, received 3), namely <= 3.
    let source = """
        enum Item { case a, b }
        var queue: [Item] = []
        var received: [Item] = []
        func produce(item: Item) {
            guard queue.count < 2
                && queue.count + received.count < 3
            else { return }
            queue.append(item)
        }
        func consume() {
            guard let head = queue.first else { return }
            received.append(head)
            queue.removeFirst()
        }
        func bounded() -> Bool {
            received.count <= 3 && queue.count <= 2
        }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "QueueSynth")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == [
        "queue.count + received.count <= 3"])
}

@Test func synthesisesSetCardinalitySumBound() throws {
    let source = """
        enum Item { case a, b, c }
        var pending: Set<Item> = []
        var done = 0
        func add(item: Item) {
            guard pending.count < 2
                && pending.count + done < 3
            else { return }
            pending.insert(item)
        }
        func clear() {
            guard pending.count > 0 else { return }
            done += pending.count
            pending = []
        }
        func bounded() -> Bool {
            done <= 3 && pending.count <= 2
        }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "SetSynth")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == [
        "pending.count + done <= 3"])
}

@Test func synthesisesBoolGuardedBound() throws {
    // `open` closes when x reaches 3, so x <= 3 holds
    // reachable but is not inductive alone (x = 3, open
    // steps to 4). The guarded bound excludes that state
    // and is preserved.
    let source = """
        var x = 0
        var open = true
        func step() {
            guard open else { return }
            x += 1
            if x >= 3 { open = false }
        }
        func small() -> Bool { x <= 3 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "BoolSynth")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == ["!open || x <= 2"])
    let strengthened = try prove(
        source: source + """

            func guarded() -> Bool { !open || x <= 2 }
            """,
        moduleName: "BoolSynth")
    #expect(strengthened.isProved)
}

@Test func synthesisesBoolPinnedLemma() throws {
    // `armed` starts false and never changes, so the
    // firing step is unreachable; the invariant alone is
    // refuted by the armed counterexample state, and the
    // pinned flag excludes it.
    let source = """
        var x = 0
        var armed = false
        func fire() {
            guard armed else { return }
            x += 1
        }
        func small() -> Bool { x <= 0 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "BoolPinnedSynth")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == ["armed == false"])
}

@Test func synthesisesCoefficientLemma() throws {
    // a advances twice as fast as b; no unit-coefficient
    // relation is preserved and strong enough.
    let source = """
        var a = 0
        var b = 0
        func step() {
            guard b < 3 else { return }
            a += 2
            b += 1
        }
        func small() -> Bool { a <= 6 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "CoeffSynth")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == ["a == 2 * b"])
}

@Test func synthesisesDictionaryLemmaForTLAModule() throws {
    let source = """
        ---- MODULE DictSynth ----
        EXTENDS Integers
        VARIABLES balances
        Init == balances = [alice |-> 3, bob |-> 3]
        Transfer == balances.bob > 0
            /\\ balances' = [balances EXCEPT
                !.alice = @ + 1, !.bob = @ - 1]
        Next == Transfer
        Bounded == balances.alice <= 6
        Spec == Init /\\ [][Next]_<<balances>>
        ====
        """
    let attempt = try proveTLAWithSuggestions(source: source)
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == [
        "balances[\"alice\"] + balances[\"bob\"] = 6"])
}

@Test func falseInvariantOverDictionaryGetsNoLemma() throws {
    // alice grows without bound; no synthesised lemma may
    // be suggested for a genuinely false invariant.
    let source = """
        enum Account { case alice, bob }
        var balances: [Account: Int] = [.alice: 0, .bob: 0]
        func step() { balances[.alice] += 1 }
        func small() -> Bool { balances[.alice] <= 3 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "DictFalse")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas.isEmpty)
}
