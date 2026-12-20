// The tla-ts @view example in Swift shape: commits carry a nonce
// that multiplies the state space without affecting correctness.
// The view projects the state down to the commit count, so states
// differing only in the nonce collapse: three explored states
// (count 0, 1, 2) instead of five.
//   swift run tla Examples/view-nonce.swift   (exit code 0)
var count = 0
var nonce = false

func commit(flag: Bool) {
    guard count < 2 else { return }
    count += 1
    nonce = flag
}

/// @view
var view: Int { count }

func bounded() -> Bool {
    count <= 2
}
