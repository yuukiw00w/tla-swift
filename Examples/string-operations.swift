// String operations: interpolation, count / isEmpty,
// hasPrefix / hasSuffix / contains, and the slice and
// case methods. A string is a TLA+ sequence of
// characters, so the generated module reads these as
// Len / SubSeq forms and recursive case helpers.
var label = "ab"
var ready = false

func extend(suffix: String) {
    if label.count < 3 { label = label + suffix }
}

func shout() {
    if label.hasPrefix("a") { label = label.uppercased() }
}

func trim() {
    if label.hasSuffix("B") { label = String(label.dropLast()) }
}

func head() {
    if label.contains("b") { label = String(label.prefix(2)) }
}

func tag(n: Int) {
    label = "n=\(n)-\(ready)"
}

func toggle() {
    ready = !ready
}

func small() -> Bool { label.count <= 10 && !label.isEmpty }
