// Grant is fair but can be revoked before... no: once granted it
// stays granted here; instead the request itself can be dropped,
// so a request need not lead to a grant.
var requested = false
var granted = false
func request() {
    guard !requested && !granted else { return }
    requested = true
}
func drop() {
    guard requested else { return }
    requested = false
}
/// @fair
func grant() {
    guard requested && !granted else { return }
    granted = true
}
/// @leadsTo grantedNow
var requestedNow: Bool { requested }
var grantedNow: Bool { granted }
