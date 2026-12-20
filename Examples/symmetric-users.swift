// The tla-ts @symmetric example in Swift shape: the three users
// are interchangeable, so the checker keeps one representative per
// permutation orbit. Activating users reaches one state per
// cardinality (0...3): four explored states instead of 2^3 subsets.
//   swift run tla Examples/symmetric-users.swift   (exit code 0)
/// @symmetric
enum User { case u1, u2, u3 }

var active: Set<User> = []

func activate(user: User) {
    guard active.count < 3 else { return }
    active.insert(user)
}

func maxThree() -> Bool {
    active.count <= 3
}
