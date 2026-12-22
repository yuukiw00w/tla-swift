import Foundation
import Testing
@testable import TLASwift

/// Reads an example model from Examples/, so the shipped examples cannot
/// drift from what the tests claim about them.
private func exampleSource(_ name: String) throws -> String {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Examples")
        .appendingPathComponent(name)
    return try String(contentsOf: examples, encoding: .utf8)
}

@Test func bankTransferExampleViolatesInOneStep() throws {
    // The tla-ts signboard case: amount = -3 is in the Int domain, so one
    // transfer overdraws bob.
    let source = try exampleSource("bank-transfer.swift")
    let tla = try compile(source: source, moduleName: "BankTransfer")
    #expect(tla.contains("transfer(amount) =="))
    #expect(tla.contains("Next == \\E amount \\in -3..3 : transfer(amount)"))

    let result = try check(source: source, moduleName: "BankTransfer", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.invariant == "noOverdraft")
    #expect(violation.actions == ["transfer(amount: -3)"])
    #expect(violation.trace.count == 2)
    #expect(violation.trace.last?.state == [
        VariableValue(name: "alice", value: .int(5)),
        VariableValue(name: "bob", value: .int(-1)),
    ])
}

@Test func guardedBankTransferExampleExhausts() throws {
    let source = try exampleSource("bank-transfer-guarded.swift")
    let result = try check(source: source, moduleName: "BankTransferGuarded", maxStates: 100)
    // alice only decreases from 2 to 0; three reachable states.
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func accountBankTransferExampleViolatesInOneStep() throws {
    // The tla-ts shape: from/to range over the enum cases, amount over
    // -3...3, so transfer(from: .alice, to: .bob, amount: -3) overdraws bob.
    let source = try exampleSource("bank-transfer-accounts.swift")
    let tla = try compile(source: source, moduleName: "BankTransferAccounts")
    #expect(tla.contains(
        "Next == \\E from \\in {\"alice\", \"bob\"}, to \\in {\"alice\", \"bob\"}, "
            + "amount \\in -3..3 : transfer(from, to, amount)"
    ))
    #expect(tla.contains("from = \"alice\""))
    #expect(tla.contains("to = \"bob\""))

    let result = try check(source: source, moduleName: "BankTransferAccounts", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.invariant == "noOverdraft")
    #expect(violation.actions == ["transfer(from: .alice, to: .bob, amount: -3)"])
    #expect(violation.trace.last?.state == [
        VariableValue(name: "alice", value: .int(5)),
        VariableValue(name: "bob", value: .int(-1)),
    ])
}

@Test func guardedAccountBankTransferExampleExhausts() throws {
    let source = try exampleSource("bank-transfer-accounts-guarded.swift")
    let result = try check(
        source: source, moduleName: "BankTransferAccountsGuarded", maxStates: 100
    )
    // The total is conserved at 4 and neither balance goes negative, so
    // alice ranges over 0...4: five reachable states.
    #expect(result == .noViolationExhausted(exploredStates: 5))
}

@Test func dictionaryBankTransferExampleViolatesInOneStep() throws {
    // The full tla-ts shape: balances[from] with a dictionary state
    // variable. amount = -3 overdraws bob in one step.
    let source = try exampleSource("bank-transfer-dict.swift")
    let tla = try compile(source: source, moduleName: "BankTransferDict")
    #expect(tla.contains("Init == balances = [alice |-> 2, bob |-> 2]"))
    #expect(tla.contains("EXCEPT ![from] = balances[from] - amount"))
    #expect(tla.contains("EXCEPT ![to] ="))

    let result = try check(source: source, moduleName: "BankTransferDict", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.invariant == "noOverdraft")
    #expect(violation.actions == ["transfer(from: .alice, to: .bob, amount: -3)"])
    #expect(violation.trace.last?.state.first?.value.description == "[.alice: 5, .bob: -1]")
}

@Test func guardedDictionaryBankTransferExampleExhausts() throws {
    let source = try exampleSource("bank-transfer-dict-guarded.swift")
    let result = try check(
        source: source, moduleName: "BankTransferDictGuarded", maxStates: 100
    )
    #expect(result == .noViolationExhausted(exploredStates: 5))
}

@Test func boundedQueueExampleViolatesAfterThreeItems() throws {
    // The tla-ts queue benchmark in miniature: the queue is bounded,
    // `received` is not, so ReceivedIsShort falls after three items.
    let source = try exampleSource("bounded-queue.swift")
    let tla = try compile(source: source, moduleName: "BoundedQueue")
    #expect(tla.contains("queue' = Append(queue, item)"))
    #expect(tla.contains("queue' = Tail(queue)"))
    #expect(tla.contains("receivedIsShort == Len(received) < 3"))

    let result = try check(source: source, moduleName: "BoundedQueue", maxStates: 1000)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.invariant == "receivedIsShort")
    #expect(violation.actions.count == 6)
    #expect(violation.trace.last?.state.last?.value.description == "[.a, .a, .a]")
}

@Test func guardedBoundedQueueExampleExhausts() throws {
    let source = try exampleSource("bounded-queue-guarded.swift")
    let result = try check(
        source: source, moduleName: "BoundedQueueGuarded", maxStates: 1000
    )
    #expect(result == .noViolationExhausted(exploredStates: 41))
}

@Test func duplicateDeliveryExampleViolates() throws {
    let source = try exampleSource("duplicate-delivery.swift")
    let result = try check(source: source, moduleName: "DuplicateDelivery", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == [
        "deliver(message: .a)", "deliver(message: .a)", "deliver(message: .a)",
    ])
}

@Test func guardedDuplicateDeliveryExampleExhausts() throws {
    let source = try exampleSource("duplicate-delivery-guarded.swift")
    let tla = try compile(source: source, moduleName: "DuplicateDeliveryGuarded")
    #expect(tla.contains("~(message \\in delivered)"))
    #expect(tla.contains("delivered' = delivered \\cup {message}"))
    let result = try check(
        source: source, moduleName: "DuplicateDeliveryGuarded", maxStates: 100
    )
    #expect(result == .noViolationExhausted(exploredStates: 4))
}

@Test func structCounterExampleViolatesAfterThreeIncrements() throws {
    let source = try exampleSource("struct-counter.swift")
    let tla = try compile(source: source, moduleName: "StructCounter")
    #expect(tla.contains("small == count < 3"))
    #expect(tla.contains("staysSmall == small"))
    let result = try check(source: source, moduleName: "StructCounter", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.invariant == "staysSmall")
    #expect(violation.actions == ["increment", "increment", "increment"])
}

@Test func jobExampleStallsWithoutFairness() throws {
    let source = try exampleSource("job.swift")
    let result = try check(source: source, moduleName: "Job", maxStates: 100)
    guard case .temporalViolated(let violation) = result else {
        Issue.record("expected temporal violation, got \(result)")
        return
    }
    #expect(violation.property == "finishes")
    #expect(violation.isStuttering)
}

@Test func fairJobExampleFinishes() throws {
    let source = try exampleSource("job-fair.swift")
    let tla = try compile(source: source, moduleName: "JobFair")
    #expect(tla.contains("/\\ WF_vars(start)"))
    #expect(tla.contains("/\\ WF_vars(finish)"))
    #expect(tla.contains("finishesProperty == <>finishes"))
    let result = try check(source: source, moduleName: "JobFair", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func flapExampleNeedsStrongFairness() throws {
    let weak = try check(
        source: try exampleSource("flap.swift"), moduleName: "Flap", maxStates: 100
    )
    guard case .temporalViolated(let violation) = weak else {
        Issue.record("expected temporal violation, got \(weak)")
        return
    }
    #expect(violation.loopBackToState == 1)
    #expect(violation.loopAction == "flap")

    let strong = try check(
        source: try exampleSource("flap-strong-fair.swift"),
        moduleName: "FlapStrongFair", maxStates: 100
    )
    #expect(strong == .noViolationExhausted(exploredStates: 4))
}

@Test func signalExampleRepeatsButNeverSettles() throws {
    let source = try exampleSource("signal.swift")
    let result = try check(source: source, moduleName: "Signal", maxStates: 100)
    guard case .temporalViolated(let violation) = result else {
        Issue.record("expected temporal violation, got \(result)")
        return
    }
    #expect(violation.property == "staysGreen")
    #expect(violation.loopAction == "toggle")
}

@Test func neverDecreasesExampleViolatesAtReset() throws {
    let source = try exampleSource("never-decreases.swift")
    let tla = try compile(source: source, moduleName: "NeverDecreases")
    #expect(tla.contains("neverDecreases == [][count' >= count]_vars"))
    let result = try check(source: source, moduleName: "NeverDecreases", maxStates: 100)
    guard case .actionViolated(let violation) = result else {
        Issue.record("expected action violation, got \(result)")
        return
    }
    #expect(violation.property == "neverDecreases")
    #expect(violation.actions.last == "reset")
}

@Test func smallStepExampleExhaustsInSixStates() throws {
    let source = try exampleSource("small-step.swift")
    let tla = try compile(source: source, moduleName: "SmallStep")
    #expect(tla.contains("smallStep == count' - count <= 1"))
    #expect(tla.contains("\\* ACTION_CONSTRAINT smallStep"))
    let result = try check(source: source, moduleName: "SmallStep", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 6))
}

@Test func viewNonceExampleCollapsesByView() throws {
    let source = try exampleSource("view-nonce.swift")
    let tla = try compile(source: source, moduleName: "ViewNonce")
    #expect(tla.contains("\\* VIEW view"))
    let result = try check(source: source, moduleName: "ViewNonce", maxStates: 100)
    // One state per commit count; the nonce is projected away.
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func symmetricUsersExampleCollapsesOrbits() throws {
    let source = try exampleSource("symmetric-users.swift")
    let tla = try compile(source: source, moduleName: "SymmetricUsers")
    // Cases are model values, not strings: real TLC rejects a
    // SYMMETRY set over strings (slice 27 verification).
    #expect(tla.contains("CONSTANTS u1, u2, u3"))
    #expect(tla.contains("UserSymmetry == Permutations({u1, u2, u3})"))
    #expect(tla.contains("\\* SYMMETRY UserSymmetry"))
    let result = try check(
        source: source, moduleName: "SymmetricUsers", maxStates: 100
    )
    // One state per cardinality, not one per subset.
    #expect(result == .noViolationExhausted(exploredStates: 4))
}

@Test func refinesBankExampleRefinesAbstractBank() throws {
    let source = try exampleSource("refines-bank.swift")
    let abstract = try exampleSource("AbstractBank.tla")
    let files = ["AbstractBank.tla": abstract]
    let tla = try compile(
        source: source, moduleName: "RefinesBank", files: files)
    #expect(tla.contains("RefinementInstance1 == INSTANCE AbstractBank"))
    let result = try check(
        source: source, moduleName: "RefinesBank", maxStates: 1_000,
        files: files)
    #expect(result == .noViolationExhausted(exploredStates: 156))
}

@Test func proveQueueExampleSuggestsTheTotalLemma() throws {
    let source = try exampleSource("prove-queue.swift")
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "ProveQueue")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted alone, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas == ["totalBounded"])
    let strengthened = try prove(
        source: source, moduleName: "ProveQueue",
        lemmas: attempt.suggestedLemmas)
    #expect(strengthened.isProved)
}

@Test func proveSynthesizedExampleSynthesisesTheSumLemma() throws {
    let source = try exampleSource("prove-synthesized.swift")
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "ProveSynthesized")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted alone, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas.isEmpty)
    #expect(attempt.synthesizedLemmas == ["a + b == 6"])
    let strengthened = try prove(
        source: source + """

            func total() -> Bool { a + b == 6 }
            """,
        moduleName: "ProveSynthesized")
    #expect(strengthened.isProved)
}

@Test func proveSynthesizedDictExampleSynthesisesTheTotal() throws {
    let source = try exampleSource("prove-synthesized-dict.swift")
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "ProveSynthesizedDict")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted alone, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas.isEmpty)
    #expect(attempt.synthesizedLemmas == [
        "balances[.alice] + balances[.bob] == 6"])
}

@Test func proveSynthesizedTotalExampleSynthesisesQuantified() throws {
    let source = try exampleSource("prove-synthesized-total.swift")
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "ProveSynthesizedTotal")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted alone, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas.isEmpty)
    #expect(attempt.synthesizedLemmas == [
        "balances.values.reduce(0, +) == 9",
        "balances.values.allSatisfy { $0 >= 0 }"])
}

@Test func proveElementSumExampleSynthesisesTheTotal() throws {
    let source = try exampleSource("prove-element-sum.swift")
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "ProveElementSum")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted alone, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas.isEmpty)
    #expect(attempt.synthesizedLemmas == [
        "queue.reduce(0, +) + received <= 10"])
    // The synthesised lemma is model syntax: adding it as
    // an invariant proves.
    let strengthened = try prove(
        source: source + """

            func total() -> Bool {
                queue.reduce(0, +) + received <= 10
            }
            """,
        moduleName: "ProveElementSum")
    #expect(strengthened.isProved)
}

@Test func proveAllSatisfyExampleSynthesisesTheBound() throws {
    let source = try exampleSource("prove-all-satisfy.swift")
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "ProveAllSatisfy")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted alone, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas.isEmpty)
    #expect(attempt.synthesizedLemmas == [
        "queue.allSatisfy { $0 >= 0 }"])
    // The synthesised lemma is model syntax: adding it as
    // an invariant proves.
    let strengthened = try prove(
        source: source + """

            func nonneg() -> Bool {
                queue.allSatisfy { $0 >= 0 }
            }
            """,
        moduleName: "ProveAllSatisfy")
    #expect(strengthened.isProved)
}

@Test func proveSynthesizedCegisExampleSynthesisesThreeLemmas() throws {
    let source = try exampleSource("prove-synthesized-cegis.swift")
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "ProveSynthesizedCegis")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted alone, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas.isEmpty)
    #expect(attempt.synthesizedLemmas == ["a == b", "c == d", "e == f"])
    let strengthened = try prove(
        source: source + """

            func lemmas() -> Bool { a == b && c == d && e == f }
            """,
        moduleName: "ProveSynthesizedCegis")
    #expect(strengthened.isProved)
}

@Test func proveStrengtheningExampleNeedsTheLemma() throws {
    let source = try exampleSource("prove-strengthening.swift")
    let checked = try check(
        source: source, moduleName: "ProveStrengthening", maxStates: 100)
    #expect(checked == .noViolationExhausted(exploredStates: 4))
    let alone = try prove(source: source, moduleName: "ProveStrengthening")
    guard case .refuted = alone else {
        Issue.record("expected refuted without the lemma, got \(alone)")
        return
    }
    let strengthened = try prove(
        source: source, moduleName: "ProveStrengthening",
        lemmas: ["inSync"])
    guard case .proved = strengthened else {
        Issue.record("expected proved with the lemma, got \(strengthened)")
        return
    }
}

@Test func proveVariantExampleUsesTheUserVariant() throws {
    let source = try exampleSource("prove-variant.swift")
    let results = try proveTemporal(
        source: source, moduleName: "ProveVariant")
    #expect(results.count == 1)
    guard case .proved(let method) = results.first?.status else {
        Issue.record("expected proved, got \(results)")
        return
    }
    #expect(method.contains("user variant"))
    #expect(method.contains("3 * a + b"))
}

@Test func proveViaExampleUsesTheUserIntermediate() throws {
    let source = try exampleSource("prove-via.swift")
    let results = try proveTemporal(
        source: source, moduleName: "ProveVia")
    #expect(results.count == 1)
    guard case .proved(let method) = results.first?.status else {
        Issue.record("expected proved, got \(results)")
        return
    }
    #expect(method.contains("user intermediate"))
    #expect(method.contains("aliceBalance == 0"))
}

@Test func proveStrongFairExampleUsesSF1() throws {
    let source = try exampleSource("flap-strong-fair.swift")
    let results = try proveTemporal(
        source: source, moduleName: "FlapStrongFair")
    #expect(results.count == 1)
    guard case .proved(let method) = results.first?.status else {
        Issue.record("expected proved, got \(results)")
        return
    }
    #expect(method.contains("SF1"))
}

@Test func deadlockExampleDeadlocksAndFixedTwinExhausts() throws {
    // Opposite lock orders: each task holds one lock and waits for
    // the other. Only reported with deadlock checking on.
    let source = try exampleSource("deadlock.swift")
    let result = try check(
        source: source, moduleName: "Deadlock", maxStates: 100,
        checkDeadlock: true
    )
    guard case .deadlocked(let deadlock) = result else {
        Issue.record("expected deadlock, got \(result)")
        return
    }
    #expect(deadlock.actions == ["oneTakesA", "twoTakesB"])
    let fixed = try exampleSource("deadlock-fixed.swift")
    let fixedResult = try check(
        source: fixed, moduleName: "DeadlockFixed", maxStates: 100,
        checkDeadlock: true
    )
    #expect(fixedResult == .noViolationExhausted(exploredStates: 5))
}

@Test func raceExampleOversellsAndFixedTwinExhausts() throws {
    // Check-then-act: both checks pass before either booking lands.
    let source = try exampleSource("race.swift")
    let result = try check(source: source, moduleName: "Race", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.invariant == "notOversold")
    #expect(violation.actions == [
        "aliceChecks", "bobChecks", "aliceBooks", "bobBooks",
    ])
    let fixed = try exampleSource("race-fixed.swift")
    let fixedResult = try check(
        source: fixed, moduleName: "RaceFixed", maxStates: 100
    )
    #expect(fixedResult == .noViolationExhausted(exploredStates: 3))
}
