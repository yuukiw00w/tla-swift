// The bank transfer from the tla-ts documentation in its full original
// shape: balances is a dictionary keyed by the Account enum (the Swift
// analogue of the literal union "alice" | "bob"), and the action reads
// and writes balances[from] / balances[to]. `amount` is an Int, so the
// checker also tries -3: a transfer of -3 from alice to bob takes 3 from
// bob, and `noOverdraft` is violated in one step.
//   swift run tla Examples/bank-transfer-dict.swift   (exit code 1)
// Examples/bank-transfer-dict-guarded.swift shows the fix. The model
// dictionary is total over its key domain, so subscript reads the value
// type, not an Optional (see docs/modeling.md).
enum Account { case alice, bob }

var balances: [Account: Int] = [.alice: 2, .bob: 2]

func transfer(from: Account, to: Account, amount: Int) {
    if balances[from] < amount { return }
    balances[from] -= amount
    balances[to] += amount
}

func noOverdraft() -> Bool {
    balances[.alice] >= 0 && balances[.bob] >= 0
}
