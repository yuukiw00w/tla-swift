// `while` and `repeat`-`while` loops: each loop unrolls a
// bounded number of iterations at analysis time, one path
// per exit depth. A loop that has not exited at the cap
// crashes the check instead of silently truncating.
var count = 0
var total = 0
var pending: Int? = nil

func fill() {
    if count < 3 && total < 6 { count += 1 }
}

func drain() {
    while count > 0 {
        let step = count
        total += step
        count -= 1
    }
}

func submit() {
    if pending == nil {
        if total < 6 { pending = 2 }
    }
}

func consume() {
    while let value = pending {
        total += value
        pending = nil
    }
}

func reset() {
    if count > 0 {
        repeat {
            count -= 1
        } while count > 0
    }
}

func small() -> Bool {
    var remaining = count
    var sum = total
    while remaining > 0 {
        sum += remaining
        remaining -= 1
    }
    return sum <= 14
}
