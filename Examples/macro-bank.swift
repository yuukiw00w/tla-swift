// The guarded dictionary bank transfer in the Swift Macros
// frontend: the same model as
// Examples/bank-transfer-dict-guarded.swift, written as real
// declarations the Swift compiler parses and type-checks.
// `@Model` generates the DSL construction code as `Bank.tlaModel`;
// this file is library code (it imports TLASwiftMacros, which
// re-exports the TLASwift core), not a `tla` CLI
// input. The equivalence tests in
// Tests/TLASwiftTests/MacroTests.swift pin that all three
// spellings generate identical TLA+ and check results.
import TLASwiftMacros

@ModelEnum
enum Account { case alice, bob }

@Model
struct Bank {
    var balances: [Account: Int] = [.alice: 2, .bob: 2]

    mutating func transfer(from: Account, to: Account, amount: Int) {
        guard amount > 0 else { return }
        guard balances[from, default: 0] >= amount else { return }
        balances[from, default: 0] -= amount
        balances[to, default: 0] += amount
    }

    func noOverdraft() -> Bool {
        balances[.alice, default: 0] >= 0 && balances[.bob, default: 0] >= 0
    }
}

// let result = try check(Bank.tlaModel, moduleName: "Bank")
// // .noViolationExhausted(exploredStates: 5)
// let tla = try compile(Bank.tlaModel, moduleName: "Bank")
