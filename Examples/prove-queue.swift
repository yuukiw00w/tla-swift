// Queue-length proving. The checker exhausts this model
// (bounded-queue-guarded.swift), but the length invariant
// alone is not inductive: queue = 1, received = 3 satisfies
// it and consume breaks it, even though that state is
// unreachable. The prover refutes it and suggests the
// strengthening lemma it found by search:
//   swift run tla prove Examples/prove-queue.swift   (exit 1,
//   "Strengthening candidate: --lemma totalBounded")
// Conjoining the total-length lemma proves it, no state bound:
//   swift run tla prove --lemma totalBounded Examples/prove-queue.swift
//   (exit 0)
enum Item { case a, b }

var queue: [Item] = []
var received: [Item] = []

func produce(item: Item) {
    guard queue.count < 2 && queue.count + received.count < 3
    else { return }
    queue.append(item)
}

func consume() {
    guard let head = queue.first else { return }
    received.append(head)
    queue.removeFirst()
}

var totalBounded: Bool { queue.count + received.count <= 3 }

func bounded() -> Bool {
    received.count <= 3 && queue.count <= 2
}
