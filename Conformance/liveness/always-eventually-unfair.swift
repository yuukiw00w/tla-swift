// Toggle without fairness: stuttering in red forever breaks
// @alwaysEventually.
var green = false
func toggle() { green = !green }
/// @alwaysEventually
func turnsGreen() -> Bool { green }
