// Quantified synthesised lemmas over a dictionary's
// entries. Transferring between three accounts preserves
// the total 9, so alice can reach at most 9, but
// `bounded` alone is not inductive -- alice = 9 with a
// positive bob steps to alice = 10 -- and no pair sum is
// preserved either, since the third account can pay into
// either side of the pair. The prover synthesises the
// quantified facts instead:
//   swift run tla prove Examples/prove-synthesized-total.swift
//   (exit 1, with a "Synthesized strengthening lemmas" line
//   naming balances.values.reduce(0, +) == 9 and
//   balances.values.allSatisfy { $0 >= 0 })
// A suggestion is only printed when conjoining it
// actually proves.
enum Account { case alice, bob, carol }

var balances: [Account: Int] = [
    .alice: 3, .bob: 3, .carol: 3]

func transfer(from: Account, to: Account) {
    guard from != to && balances[from] > 0 else { return }
    balances[from] -= 1
    balances[to] += 1
}

func bounded() -> Bool { balances[.alice] <= 9 }
