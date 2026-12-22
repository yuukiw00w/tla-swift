// Element-sum proving and synthesis. Amounts are
// produced into a queue under a total guard and flushed
// into `received` whole, so `received <= 10` holds --
// but it is not inductive alone: a queue holding a large
// total flushes straight over it from a state the guard
// never produced. The missing fact is the element total,
// which the prover now synthesises:
//   swift run tla prove Examples/prove-element-sum.swift
//   (exit 1, with a "Synthesized strengthening lemma" line
//   naming queue.reduce(0, +) + received <= 10)
// The lemma is ordinary model syntax: adding it as an
// invariant proves by induction, no state bound. The
// element sum is a proof variable -- append adds the
// element, flushing moves the whole sum -- and the
// generated TLA+ reads it through a recursive
// ElementSumSeq operator.
var queue: [Int] = []
var received = 0

func produce(amount: Int) {
    guard amount >= 0
        && received + queue.reduce(0, +) + amount <= 10
    else { return }
    queue.append(amount)
}

func flush() {
    received += queue.reduce(0, +)
    queue = []
}

func bounded() -> Bool { received <= 10 }
