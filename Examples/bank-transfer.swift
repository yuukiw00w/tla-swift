// The bank transfer from the tla-ts documentation, in Swift.
// `amount` is an Int, so the checker tries every integer from -3 to 3 --
// including -3. A transfer of -3 from alice takes 3 from bob, and
// `noOverdraft` is violated in a single step:
//   swift run tla Examples/bank-transfer.swift   (exit code 1)
// Examples/bank-transfer-guarded.swift shows the fix.
var alice = 2
var bob = 2

func transfer(amount: Int) {
    alice -= amount
    bob += amount
}

func noOverdraft() -> Bool {
    alice >= 0 && bob >= 0
}
