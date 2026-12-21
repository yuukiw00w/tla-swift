// Fair settle: eventually stays settled, so @eventuallyAlways
// holds (the terminal state stutters with the predicate true).
var settled = false
/// @fair
func settle() {
    guard !settled else { return }
    settled = true
}
/// @eventuallyAlways
func staysSettled() -> Bool { settled }
