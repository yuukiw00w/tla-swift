// Safety and liveness both violated: the invariant is reported
// first by both checkers.
var count = 0
func inc() {
    guard count < 3 else { return }
    count += 1
}
func small() -> Bool { count <= 1 }
/// @eventually
func reachesThree() -> Bool { count == 3 }
