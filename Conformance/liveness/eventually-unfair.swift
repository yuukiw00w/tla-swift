// Eventually with no fairness: stuttering forever is legal, so
// @eventually fails. Differential model for real-TLC comparison.
var count = 0
func inc() {
    guard count < 2 else { return }
    count += 1
}
/// @eventually
func reachesTwo() -> Bool { count == 2 }
