// Raw-value enums and tuples: an Int raw enum read back
// through `rawValue` and `init?(rawValue:)`, and a labelled
// tuple held as state, read by label and by position, and
// assigned element by element. A tuple is a TLA+ record of
// arg1, arg2, ... fields; labels are access spelling only.
enum Priority: Int, CaseIterable {
    case low = 1
    case normal
    case high = 5
}

var priority: Priority = .low
var pair: (count: Int, ready: Bool) = (count: 0, ready: false)
var seen = 0

func setPriority(raw: Int) {
    if let next = Priority(rawValue: raw) {
        priority = next
    }
}

func setPair(next: (count: Int, ready: Bool)) {
    pair = next
    seen = pair.count + priority.rawValue
}

func bump() {
    if pair.0 < 3 {
        pair.0 += 1
        pair.ready = true
    }
}

var describe: (count: Int, ready: Bool) {
    let current: (count: Int, ready: Bool) =
        (count: pair.count, ready: pair.ready)
    return current
}

func small() -> Bool {
    describe.count == pair.count && seen <= 8
}
