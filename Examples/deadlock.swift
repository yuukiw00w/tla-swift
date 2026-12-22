// Two tasks, two locks, opposite acquisition orders: task one takes
// lockA then lockB, task two takes lockB then lockA. Each can hold
// one lock and wait for the other forever. Deadlock checking is off
// by default (as in tla-ts), so ask for it explicitly:
//   swift run tla -checkDeadlock Examples/deadlock.swift   (exit code 1)
// Examples/deadlock-fixed.swift takes the locks in one global order.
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

func twoTakesB() {
    guard lockB == .none else { return }
    lockB = .two
}

func twoTakesA() {
    guard lockB == .two && lockA == .none else { return }
    lockA = .two
}

func release() {
    guard lockA == lockB && lockA != .none else { return }
    lockA = .none
    lockB = .none
}
