// A guarded counter: `increment` is only enabled below the limit, so the
// reachable state space is finite and `bounded` holds in every state.
//   swift run tla Examples/bounded-counter.swift   (exit code 0)
var count = 0

func increment() {
    if count < 3 {
        count += 1
    }
}

func decrement() {
    if count > 0 {
        count -= 1
    }
}

func bounded() -> Bool {
    count >= 0 && count <= 3
}
