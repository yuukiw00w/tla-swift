// The antecedent never holds, so leadsTo is vacuously true even
// though the consequent never holds either.
var flag = false
func noop() { flag = flag }
/// @leadsTo flagNow
var neverNow: Bool { flag && !flag }
var flagNow: Bool { flag }
