// The bank transfer from the tla-ts documentation in its original shape:
// accounts are an enum (the Swift analogue of the literal union
// "alice" | "bob"), and `from` / `to` range over exactly its cases.
// `amount` is an Int, so the checker also tries -3: a transfer of -3 from
// alice to bob takes 3 from bob, and `noOverdraft` is violated in one step.
//   swift run tla Examples/bank-transfer-accounts.swift   (exit code 1)
// Examples/bank-transfer-accounts-guarded.swift shows the fix.
// (Balances are separate variables with switch dispatch until dictionaries
// are supported; tla-ts writes balances[from].)
enum Account { case alice, bob }

var alice = 2
var bob = 2

func transfer(from: Account, to: Account, amount: Int) {
    switch from {
    case .alice:
        alice -= amount
    case .bob:
        bob -= amount
    }
    switch to {
    case .alice:
        alice += amount
    case .bob:
        bob += amount
    }
}

func noOverdraft() -> Bool {
    alice >= 0 && bob >= 0
}
