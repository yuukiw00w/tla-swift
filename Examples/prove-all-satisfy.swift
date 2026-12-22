// All-elements bounds, proving and synthesis. Amounts
// are produced into a queue and consumed into `received`
// one at a time, so `received >= 0` holds -- but it is
// not inductive alone: a queue holding a negative head
// consumes straight below zero from a state `produce`
// never made, and no count or element-total fact rules
// that out (a queue holding [-5, 10] has a nonnegative
// total). The missing fact is the all-elements bound,
// which the prover now synthesises:
//   swift run tla prove Examples/prove-all-satisfy.swift
//   (exit 1, with a "Synthesized strengthening lemma"
//   line naming queue.allSatisfy { $0 >= 0 })
// The lemma is ordinary model syntax: adding it as an
// invariant proves by induction, no state bound. The
// generated TLA+ reads it as a bounded universal,
// \A index \in DOMAIN queue: queue[index] >= 0.
var queue: [Int] = []
var received = 0

func produce(amount: Int) {
    guard amount >= 0 else { return }
    queue.append(amount)
}

func consume() {
    guard let head = queue.first else { return }
    received += head
    queue.removeFirst()
}

func receivedNonneg() -> Bool { received >= 0 }
