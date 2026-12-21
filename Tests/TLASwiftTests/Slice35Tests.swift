import Testing
@testable import TLASwift

// Thirty-fifth slice: inductive invariant proving, the minimal
// TLAPM analogue. `prove` discharges Init => Inv and
// Inv /\ Next => Inv' by searching for a counterexample step over
// *every* state satisfying the invariant -- including states the
// model checker can never reach -- so a refutation here is not
// necessarily a reachable violation, and a proof needs no state
// bound. The step search is exact for the linear integer fragment
// (Fourier-Motzkin elimination); outside it the answer is
// `undecided`, never a guessed proof.

private let guardedScalarBank = """
    enum Account { case alice, bob }
    var alice = 2
    var bob = 2
    func transfer(from: Account, to: Account, amount: Int) {
        guard amount > 0 else { return }
        guard from != to else { return }
        switch from {
        case .alice:
            guard amount <= alice else { return }
            alice -= amount
        case .bob:
            guard amount <= bob else { return }
            bob -= amount
        }
        switch to {
        case .alice: alice += amount
        case .bob: bob += amount
        }
    }
    func noOverdraft() -> Bool { alice >= 0 && bob >= 0 }
    """

@Test func guardedBankIsProvedInductively() throws {
    let result = try prove(source: guardedScalarBank, moduleName: "Bank")
    guard case .proved(let invariants, let obligations) = result else {
        Issue.record("expected proved, got \(result)")
        return
    }
    #expect(invariants == ["noOverdraft"])
    // One initial obligation plus one step obligation per action.
    #expect(obligations == 2)
}

@Test func guardedDictionaryBankIsProvedInductively() throws {
    let source = """
        enum Account { case alice, bob }
        var balances: [Account: Int] = [.alice: 2, .bob: 2]
        func transfer(from: Account, to: Account, amount: Int) {
            guard amount > 0 else { return }
            if balances[from] < amount { return }
            balances[from] -= amount
            balances[to] += amount
        }
        func noOverdraft() -> Bool {
            balances[.alice] >= 0 && balances[.bob] >= 0
        }
        """
    let result = try prove(source: source, moduleName: "Bank")
    guard case .proved = result else {
        Issue.record("expected proved, got \(result)")
        return
    }
}

@Test func unguardedBankIsRefutedWithAStep() throws {
    let source = """
        enum Account { case alice, bob }
        var alice = 2
        var bob = 2
        func transfer(from: Account, to: Account, amount: Int) {
            switch from {
            case .alice: alice -= amount
            case .bob: bob -= amount
            }
            switch to {
            case .alice: alice += amount
            case .bob: bob += amount
            }
        }
        func noOverdraft() -> Bool { alice >= 0 && bob >= 0 }
        """
    let result = try prove(source: source, moduleName: "Bank")
    guard case .refuted(let counterexample) = result else {
        Issue.record("expected refuted, got \(result)")
        return
    }
    #expect(counterexample.invariant == "noOverdraft")
    guard case .step(let action) = counterexample.obligation else {
        Issue.record("expected a step obligation, got \(counterexample)")
        return
    }
    #expect(action.hasPrefix("transfer("))
    // The before state satisfies the invariant; the after state
    // breaks it. (It need not be reachable.)
    let before = Dictionary(
        uniqueKeysWithValues: counterexample.before.map { ($0.name, $0.value) })
    let after = Dictionary(
        uniqueKeysWithValues: (counterexample.after ?? []).map {
            ($0.name, $0.value)
        })
    guard case .int(let aliceBefore) = before["alice"],
          case .int(let bobBefore) = before["bob"],
          case .int(let aliceAfter) = after["alice"],
          case .int(let bobAfter) = after["bob"]
    else {
        Issue.record("expected integer balances in \(counterexample)")
        return
    }
    #expect(aliceBefore >= 0 && bobBefore >= 0)
    #expect(aliceAfter < 0 || bobAfter < 0)
}

// The checker passes this model (x and y move together, so x <= 3
// in every reachable state), but `small` alone is not inductive:
// x = 3, y = 0 satisfies it and steps to x = 4. Strengthening the
// induction hypothesis with the lemma x == y makes it provable.
private let needsStrengthening = """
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

@Test func checkerPassesButInductionNeedsStrengthening() throws {
    let checked = try check(
        source: needsStrengthening, moduleName: "Sync", maxStates: 100)
    guard case .noViolationExhausted = checked else {
        Issue.record("expected the checker to pass, got \(checked)")
        return
    }
    let alone = try prove(source: needsStrengthening, moduleName: "Sync")
    guard case .refuted(let counterexample) = alone else {
        Issue.record("expected refuted without the lemma, got \(alone)")
        return
    }
    #expect(counterexample.invariant == "small")
    let strengthened = try prove(
        source: needsStrengthening, moduleName: "Sync",
        lemmas: ["inSync"])
    guard case .proved(let invariants, _) = strengthened else {
        Issue.record("expected proved with the lemma, got \(strengthened)")
        return
    }
    #expect(invariants == ["small", "inSync"])
}

@Test func initialStateBreakingInvariantIsRefuted() throws {
    let source = """
        var count = 5
        func step() { count += 1 }
        func small() -> Bool { count <= 3 }
        """
    let result = try prove(source: source, moduleName: "Counter")
    guard case .refuted(let counterexample) = result else {
        Issue.record("expected refuted, got \(result)")
        return
    }
    #expect(counterexample.obligation == .initial)
    #expect(counterexample.invariant == "small")
    #expect(counterexample.after == nil)
}

@Test func nonlinearInvariantIsUndecidedNotProved() throws {
    // x * x <= 9 is true in every reachable state, but the linear
    // fragment cannot discharge the step; the prover must say so
    // rather than claim a proof.
    let source = """
        var x = 0
        func step() {
            guard x < 3 else { return }
            x += 1
        }
        func bounded() -> Bool { x * x <= 9 }
        """
    let result = try prove(source: source, moduleName: "Square")
    guard case .undecided = result else {
        Issue.record("expected undecided, got \(result)")
        return
    }
}

@Test func noInvariantIsUndecided() throws {
    let source = """
        var count = 0
        func step() { count += 1 }
        """
    let result = try prove(source: source, moduleName: "Counter")
    guard case .undecided(let reason, _) = result else {
        Issue.record("expected undecided, got \(result)")
        return
    }
    #expect(reason.contains("no invariant"))
}

@Test func unknownLemmaThrows() {
    #expect(throws: TLAError.self) {
        try prove(
            source: needsStrengthening, moduleName: "Sync",
            lemmas: ["missing"])
    }
}

@Test func selectingOneInvariantProvesOnlyThatOne() throws {
    // `small` is inductive given the guard; `alsoSmall` is not
    // (it is false after one step from a state satisfying both...
    // in fact from the initial state the step obligation for the
    // conjunction fails through alsoSmall). Proving `small`
    // alone succeeds.
    let source = """
        var x = 0
        func step() {
            guard x < 3 else { return }
            x += 1
        }
        func small() -> Bool { x <= 3 }
        func alsoSmall() -> Bool { x <= 2 }
        """
    let alone = try prove(
        source: source, moduleName: "Counter", invariants: ["small"])
    guard case .proved(let invariants, _) = alone else {
        Issue.record("expected proved, got \(alone)")
        return
    }
    #expect(invariants == ["small"])
    let both = try prove(source: source, moduleName: "Counter")
    guard case .refuted(let counterexample) = both else {
        Issue.record("expected refuted, got \(both)")
        return
    }
    #expect(counterexample.invariant == "alsoSmall")
}

@Test func tlaModuleInvariantIsProved() throws {
    let source = """
        ---- MODULE Counter ----
        EXTENDS Integers
        VARIABLES count
        Init == count = 0
        Step == count < 3 /\\ count' = count + 1
        Next == Step
        Spec == Init /\\ [][Next]_count
        Small == count <= 3
        ====
        """
    let config = """
        SPECIFICATION Spec
        INVARIANT Small
        """
    let result = try proveTLA(source: source, config: config)
    guard case .proved(let invariants, _) = result else {
        Issue.record("expected proved, got \(result)")
        return
    }
    #expect(invariants == ["Small"])
}

@Test func dslModelIsProved() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        Action("step") {
            Guard(count < 3)
            Assign(count, count + 1)
        }
        Invariant("small", count <= 3)
    }
    let result = try prove(model, moduleName: "Counter")
    guard case .proved = result else {
        Issue.record("expected proved, got \(result)")
        return
    }
}
