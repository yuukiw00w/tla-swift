// Request leads to grant under weak fairness on grant.
var requested = false
var granted = false
func request() {
    guard !requested else { return }
    requested = true
}
/// @fair
func grant() {
    guard requested && !granted else { return }
    granted = true
}
/// @leadsTo grantedNow
var requestedNow: Bool { requested }
var grantedNow: Bool { granted }
