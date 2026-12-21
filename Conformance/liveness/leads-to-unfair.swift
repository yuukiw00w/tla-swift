// Without fairness the grant may never come after a request.
var requested = false
var granted = false
func request() {
    guard !requested else { return }
    requested = true
}
func grant() {
    guard requested && !granted else { return }
    granted = true
}
/// @leadsTo grantedNow
var requestedNow: Bool { requested }
var grantedNow: Bool { granted }
