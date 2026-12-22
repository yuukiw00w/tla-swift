// Synthesised strengthening lemmas. The checker passes this
// model: transferring from b to a can raise a to at most 6.
// But `bounded` alone is not inductive -- a = 6, b = 3
// satisfies it and steps to a = 7 -- and the model has no
// Bool computed property to suggest as a lemma. The prover
// synthesises one from the counterexample instead: a + b == 6
// holds initially, excludes the counterexample state, and is
// preserved, so conjoining it proves the invariant:
//   swift run tla prove Examples/prove-synthesized.swift
//   (exit 1, with a "Synthesized strengthening lemma" line)
// Adding the lemma as an invariant (or a Bool computed
// property passed with --lemma) makes the proof go through.
var a = 3
var b = 3

func transfer() {
    guard b > 0 else { return }
    a += 1
    b -= 1
}

func bounded() -> Bool { a <= 6 }
