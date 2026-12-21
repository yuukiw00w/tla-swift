// Strong fairness on send: an action that can run again and again,
// even with breaks, must eventually run, so the message is sent.
// `tla prove` discharges this by the SF1 rule: send is enabled
// infinitely often (every flap back to .up), which weak fairness
// would not be enough to use -- change @strongFair to @fair and
// the property is refuted, since send can stay disabled at every
// moment fairness looks.
//   swift run tla Examples/flap-strong-fair.swift   (exit code 0)
//   swift run tla prove Examples/flap-strong-fair.swift   (exit code 0)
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
