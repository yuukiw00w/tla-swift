// A bounded queue, the tla-ts queue benchmark in miniature: produce
// appends while there is capacity, consume moves the head to `received`.
// The queue itself is bounded, but `received` is not, so
// `receivedIsShort` (the benchmark's ReceivedIsShort) is violated after
// three items pass through.
//   swift run tla Examples/bounded-queue.swift   (exit code 1)
// Examples/bounded-queue-guarded.swift bounds the total instead.
enum Item { case a, b }

var queue: [Item] = []
var received: [Item] = []

func produce(item: Item) {
    guard queue.count < 2 else { return }
    queue.append(item)
}

func consume() {
    guard let head = queue.first else { return }
    received.append(head)
    queue.removeFirst()
}

func receivedIsShort() -> Bool {
    received.count < 3
}
