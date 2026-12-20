// The guarded dictionary bank transfer in the result-builder DSL
// frontend: the same model as Examples/bank-transfer-dict-guarded.swift,
// declared as a value instead of parsed from source. This file is
// library code (it imports TLASwift), not a `tla` CLI input; the
// equivalence tests in Tests/TLASwiftTests/DSLTests.swift pin that
// both spellings generate identical TLA+ and check results.
import TLASwift

enum Account: ModelEnum { case alice, bob }

func bankModel() -> TLAModel {
    TLAModel {
        let balances = Var("balances", initial: [Account.alice: 2, .bob: 2])
        Action(
            "transfer",
            Param<Account>("from"), Param<Account>("to"),
            Param<Int>("amount")
        ) { from, to, amount in
            Guard(amount > 0)
            Guard(balances[from] >= amount)
            Assign(balances, from, balances[from] - amount)
            Assign(balances, to, balances[to] + amount)
        }
        Invariant("noOverdraft", balances[.alice] >= 0 && balances[.bob] >= 0)
    }
}

// let result = try check(bankModel(), moduleName: "Bank")
// // .noViolationExhausted(exploredStates: 5)
// let tla = try compile(bankModel(), moduleName: "Bank")
