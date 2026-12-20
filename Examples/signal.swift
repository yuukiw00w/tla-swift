// Repeating versus settling: the light turns green again and again
// (@alwaysEventually holds) but never stays green
// (@eventuallyAlways fails). The tla-ts example.
//   swift run tla Examples/signal.swift   (exit code 1)
enum Light { case red, green }

var light: Light = .red

/// @fair
func toggle() {
    light = light == .red ? .green : .red
}

/// @alwaysEventually
func turnsGreen() -> Bool { light == .green }

/// @eventuallyAlways
func staysGreen() -> Bool { light == .green }
