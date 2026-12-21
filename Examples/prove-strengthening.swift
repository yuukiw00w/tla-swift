// Induction proving vs model checking. The checker passes this
// model: x and y move together, so x <= 3 in every reachable
// state. But `small` alone is not inductive -- x = 3, y = 0
// satisfies it and steps to x = 4 -- so the prover refutes it:
//   swift run tla prove Examples/prove-strengthening.swift   (exit 1)
// Strengthening the induction hypothesis with the lemma x == y
// (a Bool computed property, conjoined only for the proof)
// makes it provable, with no state bound:
//   swift run tla prove --lemma inSync Examples/prove-strengthening.swift
//   (exit 0)
var x = 0
var y = 0

func step() {
    guard y < 3 else { return }
    x += 1
    y += 1
}

var inSync: Bool { x == y }

func small() -> Bool { x <= 3 }
