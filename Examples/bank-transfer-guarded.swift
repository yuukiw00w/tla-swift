// The bank transfer with guards: a transfer only fires for a positive
// amount that alice can cover, so `noOverdraft` holds in every reachable
// state and the state space is exhausted.
//   swift run tla Examples/bank-transfer-guarded.swift   (exit code 0)
var alice = 2
var bob = 2

func transfer(amount: Int) {
    guard amount > 0 else { return }
    guard amount <= alice else { return }
    alice -= amount
    bob += amount
}

func noOverdraft() -> Bool {
    alice >= 0 && bob >= 0
}
