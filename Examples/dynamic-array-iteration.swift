// Iterating a dynamic array: the loop unrolls a bounded
// number of iterations at analysis time, each index
// branching on the length condition against the array as
// it stood at loop entry, so mutating the array in the
// body changes neither what is iterated nor how many
// iterations run. An array longer than the cap crashes
// the check instead of silently truncating.
var queue: [Int] = []
var total = 0

func enqueue() {
    if queue.count < 3 && total < 3 { queue.append(1) }
}

func sumAll() {
    var sum = 0
    for value in queue {
        sum += value
    }
    total = sum
}

func drain() {
    for value in queue {
        total += value
        queue = []
    }
}

func small() -> Bool {
    var sum = 0
    for value in queue {
        sum += value
    }
    return sum <= 3 && total <= 6
}
