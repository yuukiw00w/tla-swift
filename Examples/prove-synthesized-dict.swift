// Synthesised lemmas over dictionary entries. Transferring
// from bob to alice can raise alice to at most 6, but
// `bounded` alone is not inductive -- alice = 6, bob = 3
// satisfies it and steps to alice = 7 -- and the model has
// no Bool computed property to suggest. The prover
// synthesises the total from the counterexample instead:
//   swift run tla prove Examples/prove-synthesized-dict.swift
//   (exit 1, with a "Synthesized strengthening lemma" line
//   naming balances[.alice] + balances[.bob] == 6)
// The same synthesis covers array lengths and set
// cardinalities (`queue.count + received.count <= 3`),
// Bool guards (`!open || x <= 2`), and coefficient forms
// (`a == 2 * b`); a suggestion is only printed when
// conjoining it actually proves.
enum Account { case alice, bob }

var balances: [Account: Int] = [.alice: 3, .bob: 3]

func transfer() {
    guard balances[.bob] > 0 else { return }
    balances[.alice] += 1
    balances[.bob] -= 1
}

func bounded() -> Bool { balances[.alice] <= 6 }
