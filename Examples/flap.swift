// Weak fairness is not enough when other steps keep switching the
// action off: send is enabled only while the server is up, so
// flapping forever without sending is a fair run and @eventually
// fails. The tla-ts strong-fairness example.
//   swift run tla Examples/flap.swift   (exit code 1)
enum Server { case up, down }

var server: Server = .up
var isSent = false

/// @fair
func flap() {
    server = server == .up ? .down : .up
}

/// @fair
func send() {
    guard server == .up && !isSent else { return }
    isSent = true
}

/// @eventually
func delivers() -> Bool { isSent }
