// Strong fairness on send: an action that can run again and again,
// even with breaks, must eventually run, so the message is sent.
//   swift run tla Examples/flap-strong-fair.swift   (exit code 0)
enum Server { case up, down }

var server: Server = .up
var isSent = false

/// @fair
func flap() {
    server = server == .up ? .down : .up
}

/// @strongFair
func send() {
    guard server == .up && !isSent else { return }
    isSent = true
}

/// @eventually
func delivers() -> Bool { isSent }
