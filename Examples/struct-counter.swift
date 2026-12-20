// The counter as a struct model: stored properties are state,
// `mutating` methods are actions, a computed property is a derived
// operator, and a `-> Bool` method is an invariant. This desugars to
// the same IR (and the same TLA+) as the top-level spelling.
struct Counter {
    var count = 0
    var small: Bool { count < 3 }

    mutating func increment() {
        count += 1
    }

    func staysSmall() -> Bool {
        small
    }
}
