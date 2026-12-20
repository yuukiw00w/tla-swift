// A rule about each step: @always takes the state before the step
// as a labelled tuple, and plain names read the state after it.
// Stepping up is fine; the reset from 5 to 0 breaks the rule.
// The tla-ts example.
//   swift run tla Examples/never-decreases.swift   (exit code 1)
var count = 0

func step(by amount: Int) {
    guard amount == 1 || amount == 2 else { return }
    if count < 4 { count += amount }
}

func reset() {
    guard count == 5 else { return }
    count = 0
}

/// @always
func neverDecreases(before: (count: Int)) -> Bool { count >= before.count }
