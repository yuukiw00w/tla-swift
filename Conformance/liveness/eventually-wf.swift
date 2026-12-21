// Weak fairness on the only action rules out stuttering while it
// is enabled, so the counter reaches 2 (then terminates).
var count = 0
/// @fair
func inc() {
    guard count < 2 else { return }
    count += 1
}
/// @eventually
func reachesTwo() -> Bool { count == 2 }
