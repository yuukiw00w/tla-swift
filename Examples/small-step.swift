// Pruning transitions: @actionConstraint drops jumps of more than
// 1 before exploring further, keeping the search to 6 states.
// The tla-ts example.
//   swift run tla Examples/small-step.swift   (exit code 0)
var count = 0

func jump(delta: Int) {
    guard delta > 0 && count + delta <= 5 else { return }
    count += delta
}

/// @actionConstraint
func smallStep(before: (count: Int)) -> Bool { count - before.count <= 1 }

func maxFive() -> Bool { count <= 5 }
