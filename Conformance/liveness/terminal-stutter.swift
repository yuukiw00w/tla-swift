// Terminating model whose predicate holds in the terminal state:
// stuttering there satisfies both eventually and eventuallyAlways.
var done = false
/// @fair
func finish() {
    guard !done else { return }
    done = true
}
/// @eventually
func finishes() -> Bool { done }
/// @eventuallyAlways
func staysDone() -> Bool { done }
