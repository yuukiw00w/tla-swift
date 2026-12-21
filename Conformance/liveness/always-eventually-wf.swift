// Weakly fair toggle visits green infinitely often.
var green = false
/// @fair
func toggle() { green = !green }
/// @alwaysEventually
func turnsGreen() -> Bool { green }
