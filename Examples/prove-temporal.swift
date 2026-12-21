// Temporal proof by obligations: a fair countdown reaches
// zero. `tla prove` discharges the leads-to and eventually
// properties with a variant (count itself: bounded below,
// no step increases it, the fair decrement decreases it),
// with no state bound. Remove @fair and the same command
// reports the properties refuted: stuttering forever is a
// legal run.
//   swift run tla prove Examples/prove-temporal.swift   (exit code 0)
var count = 5

/// @fair
func decrement() {
    guard count > 0 else { return }
    count -= 1
}

var isZero: Bool { count == 0 }

/// @leadsTo isZero
func isPositive() -> Bool { count > 0 }

/// @eventually
func reachesZero() -> Bool { count == 0 }
