// Duplicate delivery prevented by the set: a message that was already
// delivered is refused, so each of the two messages is processed at
// most once and the state space exhausts in four states.
//   swift run tla Examples/duplicate-delivery-guarded.swift   (exit code 0)
enum Message { case a, b }

var delivered: Set<Message> = []
var processed = 0

func deliver(message: Message) {
    guard !delivered.contains(message) else { return }
    delivered.insert(message)
    processed += 1
}

func atMostTwo() -> Bool {
    processed <= 2
}
