// The dictionary bank transfer with a guard on the amount: a transfer
// only fires for a positive amount the source account can cover, so
// `noOverdraft` holds in every reachable state and the state space is
// exhausted (alice ranges over 0...4, five states).
//   swift run tla Examples/bank-transfer-dict-guarded.swift   (exit code 0)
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
