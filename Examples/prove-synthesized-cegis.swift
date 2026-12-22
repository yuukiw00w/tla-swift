// Counterexample-guided lemma synthesis. Three counter
// pairs move in sync, so each of a, c, e stays at most 3 --
// but `small` alone is not inductive, and no single
// synthesised lemma (nor any pair) proves it: each pair
// needs its own relation. The prover iterates instead:
// conjoin a lemma excluding the current counterexample,
// prove again, and let the new counterexample drive the
// next lemma, until the conjunction proves:
//   swift run tla prove Examples/prove-synthesized-cegis.swift
//   (exit 1, with three "Synthesized strengthening lemma"
//   lines)
// Adding the three lemmas as invariants (or Bool computed
// properties passed with --lemma) makes the proof go
// through.
var a = 0
var b = 0
var c = 0
var d = 0
var e = 0
var f = 0

func stepAB() {
    guard b < 3 else { return }
    a += 1
    b += 1
}

func stepCD() {
    guard d < 3 else { return }
    c += 1
    d += 1
}

func stepEF() {
    guard f < 3 else { return }
    e += 1
    f += 1
}

func small() -> Bool { a <= 3 && c <= 3 && e <= 3 }
