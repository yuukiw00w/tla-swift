// The bounded queue with the total number of items bounded, so the
// state space is finite and exhausts: at most three items ever exist,
// split between `queue` (capacity 2) and `received`.
//   swift run tla Examples/bounded-queue-guarded.swift   (exit code 0)
enum Item { case a, b }

var queue: [Item] = []
var received: [Item] = []

func produce(item: Item) {
    guard queue.count < 2 && queue.count + received.count < 3 else { return }
    queue.append(item)
}

func consume() {
    guard let head = queue.first else { return }
    received.append(head)
    queue.removeFirst()
}

func receivedIsBounded() -> Bool {
    received.count <= 3 && queue.count <= 2
}
