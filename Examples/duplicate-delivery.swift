// Duplicate delivery without deduplication: the set remembers what was
// delivered, but nothing checks it, so the same message is processed
// again and again and `atMostTwo` is violated in three deliveries.
//   swift run tla Examples/duplicate-delivery.swift   (exit code 1)
// Examples/duplicate-delivery-guarded.swift adds the contains check.
enum Message { case a, b }

var delivered: Set<Message> = []
var processed = 0

func deliver(message: Message) {
    delivered.insert(message)
    processed += 1
}

func atMostTwo() -> Bool {
    processed <= 2
}
