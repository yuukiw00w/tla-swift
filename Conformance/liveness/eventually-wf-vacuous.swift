// Fairness is vacuous once the action is permanently disabled:
// close() can switch inc off forever, so @eventually fails even
// though inc is weakly fair.
var count = 0
var open = true
func close() { open = false }
/// @fair
func inc() {
    guard open && count < 2 else { return }
    count += 1
}
/// @eventually
func reachesTwo() -> Bool { count == 2 }
