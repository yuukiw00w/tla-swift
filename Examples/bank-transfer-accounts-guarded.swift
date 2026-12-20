// The account bank transfer with guards: a transfer only fires for a
// positive amount the source account can cover, so `noOverdraft` holds in
// every reachable state and the state space is exhausted.
//   swift run tla Examples/bank-transfer-accounts-guarded.swift   (exit 0)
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
    case .alice:
        alice += amount
    case .bob:
        bob += amount
    }
}

func noOverdraft() -> Bool {
    alice >= 0 && bob >= 0
}
