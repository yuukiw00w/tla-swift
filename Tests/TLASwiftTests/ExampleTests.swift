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
