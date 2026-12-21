// Fair flapping never stays up: @eventuallyAlways fails while
// @alwaysEventually holds.
var up = false
/// @fair
func toggle() { up = !up }
/// @alwaysEventually
func sometimesUp() -> Bool { up }
/// @eventuallyAlways
func staysUp() -> Bool { up }
