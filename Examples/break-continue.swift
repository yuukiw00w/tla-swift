// break / continue, labelled and unlabelled: drain stops
// at count == 2, scan skips zeros, and classify breaks out
// of its labelled loop from a switch (an unlabelled break
// in the switch would only exit the switch).
var count = 0
var total = 0
var hits = 0
var queue: [Int] = []

func fill() {
    if count < 3 && total < 4 { count += 1 }
}

func drain() {
    while count > 0 {
        if count == 2 { break }
        total += count
        count -= 1
    }
}

func enqueue() {
    if queue.count < 2 && total < 4 { queue.append(count) }
}

func scan() {
    if total < 4 {
        var seen = 0
        for value in queue {
            guard value != 0 else { continue }
            seen += value
        }
        total += seen
    }
}

func classify() {
    if hits < 3 {
        search: for i in 1...3 {
            switch count {
            case 0: break
            case 1: continue search
            default:
                hits += i
                break search
            }
            hits += 10
        }
    }
}

func bounded() -> Bool {
    total <= 12 && hits <= 40
}
