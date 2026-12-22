// The deadlock with one global lock order: both tasks take lockA
// before lockB, so whoever holds lockA can always finish, release,
// and let the other in. With deadlock checking on, the state space
// exhausts with no deadlocked state:
//   swift run tla -checkDeadlock Examples/deadlock-fixed.swift   (exit code 0)
enum Holder { case none, one, two }

var lockA: Holder = .none
var lockB: Holder = .none

func oneTakesA() {
    guard lockA == .none else { return }
    lockA = .one
}

func oneTakesB() {
    guard lockA == .one && lockB == .none else { return }
    lockB = .one
}

func twoTakesA() {
    guard lockA == .none else { return }
    lockA = .two
}

func twoTakesB() {
    guard lockA == .two && lockB == .none else { return }
    lockB = .two
}

func release() {
    guard lockA == lockB && lockA != .none else { return }
    lockA = .none
    lockB = .none
}
