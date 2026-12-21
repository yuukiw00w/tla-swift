// A user-supplied variant: draining b leaves a put, and
// refilling b from a raises b, so no single variable is a
// ranking function. The weighted sum 3a + b decreases on
// every step; @variant names it, and `tla prove` uses it
// ahead of its automatic candidates. Delete the @variant
// line and the proof falls back to exhausting the finite
// graph, labelled as such.
//   swift run tla prove Examples/prove-variant.swift   (exit code 0)
var a = 3
var b = 0

/// @fair
func drain() {
    if b > 0 {
        b -= 1
    } else if a > 0 {
        a -= 1
        b += 2
    }
}

func nonNegative() -> Bool { a >= 0 && b >= 0 }

/// @eventually
/// @variant 3 * a + b
func drained() -> Bool { a == 0 && b == 0 }
