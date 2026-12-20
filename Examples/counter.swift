// The counter from the tla-ts README, in Swift.
// `small` is violated after three calls to `increment`:
//   swift run tla Examples/counter.swift   (exit code 1)
var count = 0

func increment() {
    count += 1
}

func small() -> Bool {
    count < 3
}
