// `if` / `switch` / `for` statements inside predicates and
// helpers: branches return early, a guard else returns the
// failing path's value, and a loop accumulates into a local.
// Each body desugars to the conditional expression it means.
enum Phase { case idle, running, done }
var phase: Phase = .idle
var count = 0
var pending: Int? = nil

func advance() {
    if count < 2 {
        switch phase {
        case .idle:
            phase = .running
        case .running:
            phase = .done
            count += 1
        case .done:
            phase = .idle
        }
    } else {
        phase = .done
    }
}

func submit(amount: Int) { pending = amount }

func score(_ value: Int) -> Int {
    switch value {
    case 0:
        return 0
    case 1:
        return 10
    default:
        if value < 0 {
            return -1
        }
        return 20
    }
}

var total: Int {
    var sum = 0
    for step in 1...3 {
        sum += step
    }
    if let value = pending {
        sum += value
    }
    return sum
}

func small() -> Bool {
    guard count <= 2 else { return false }
    if phase == .done {
        return total <= 9
    }
    return score(count) >= 0
}

/// @always
func neverDecreases(before: (count: Int)) -> Bool {
    if count < before.count {
        return false
    }
    return true
}
