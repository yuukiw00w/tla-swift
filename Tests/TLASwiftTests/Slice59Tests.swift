import Testing
@testable import TLASwift

// Fifty-ninth slice: quantified synthesised lemmas. A
// dictionary with three or more integer entries gets
// aggregate candidates over all of its entries -- the
// total (`balances.values.reduce(0, +) == 9`) and
// all-entries bounds (`balances.values.allSatisfy
// { $0 <= 2 }`) -- which no pair of entries can express.
// Internally they are the expanded sum / conjunction over
// the fixed key domain, which is exactly what the linear
// fragment decides; the contract is unchanged: a
// candidate is suggested only when conjoining it actually
// proves.

@Test func synthesisesThreeAccountTotalLemma() throws {
    // Transferring between three accounts preserves the
    // total 9, but no pair sum is preserved (the third
    // account can pay into either side of the pair), so
    // alice <= 9 needs the quantified total together with
    // every entry nonnegative.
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
        func bounded() -> Bool { balances[.alice] <= 9 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "TotalSynth")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == [
        "balances.values.reduce(0, +) == 9",
        "balances.values.allSatisfy { $0 >= 0 }"])
}

@Test func synthesisesAllEntriesBoundLemma() throws {
    // Each entry increments only below 2, so the total
    // stays <= 6; alone that is not inductive (an entry at
    // 3 beside one at 1 steps the total to 7), and no
    // single entry bound or pair of them proves it either.
    // The all-entries bound does.
    let source = """
        enum Account { case alice, bob, carol }
        var balances: [Account: Int] = [
            .alice: 0, .bob: 0, .carol: 0]
        func increment(account: Account) {
            guard balances[account] < 2 else { return }
            balances[account] += 1
        }
        func bounded() -> Bool {
            balances[.alice] + balances[.bob]
                + balances[.carol] <= 6
        }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "AllEntriesSynth")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == [
        "balances.values.allSatisfy { $0 <= 2 }"])
}

@Test func synthesisesTotalBoundAndNonnegativePair() throws {
    // Transfers and burns keep the total <= 9 and every
    // entry nonnegative, so alice <= 9; the total is not
    // pinned (burns lower it), so the equality candidate
    // cannot prove, and neither quantified fact proves
    // alone.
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
        func burn(account: Account) {
            guard balances[account] > 0 else { return }
            balances[account] -= 1
        }
        func bounded() -> Bool { balances[.alice] <= 9 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "TotalBoundSynth")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == [
        "balances.values.allSatisfy { $0 >= 0 }",
        "balances.values.reduce(0, +) <= 9"])
}

@Test func synthesisesThreeEntryTotalForTLAModule() throws {
    // A TLA+ module has no sum operator to render, so the
    // aggregate total is spelled as the expanded sum over
    // the entries the initial state fixes.
    let source = """
        ---- MODULE TotalSynth ----
        EXTENDS Integers
        VARIABLES balances
        Init == balances = [alice |-> 3, bob |-> 3, carol |-> 3]
        FromBob == balances.bob > 0
            /\\ balances' = [balances EXCEPT
                !.alice = @ + 1, !.bob = @ - 1]
        FromCarol == balances.carol > 0
            /\\ balances' = [balances EXCEPT
                !.alice = @ + 1, !.carol = @ - 1]
        Next == FromBob \\/ FromCarol
        Bounded == balances.alice <= 9
        Spec == Init /\\ [][Next]_<<balances>>
        ====
        """
    let attempt = try proveTLAWithSuggestions(source: source)
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == [
        "balances[\"alice\"] + balances[\"bob\"]"
            + " + balances[\"carol\"] = 9",
        "balances[\"alice\"] >= 0 /\\ balances[\"bob\"] >= 0"
            + " /\\ balances[\"carol\"] >= 0"])
}

@Test func falseInvariantOverThreeEntriesGetsNoLemma() throws {
    // alice grows without bound; no quantified candidate
    // may be suggested for a genuinely false invariant.
    let source = """
        enum Account { case alice, bob, carol }
        var balances: [Account: Int] = [
            .alice: 0, .bob: 0, .carol: 0]
        func step() { balances[.alice] += 1 }
        func small() -> Bool { balances[.alice] <= 3 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "TotalFalse")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas.isEmpty)
}
