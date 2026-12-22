// Check-then-act on the last seat: alice and bob each check that a
// seat is free, and only later book it. Both checks can pass before
// either booking lands, so the seat is sold twice and `notOversold`
// is violated. The interleaving is the bug; no single action is.
//   swift run tla Examples/race.swift   (exit code 1)
// Examples/race-fixed.swift makes check and book one atomic action.
enum Stage { case idle, checked, booked }

var seats = 1
var aliceStage: Stage = .idle
var bobStage: Stage = .idle
var booked = 0

func aliceChecks() {
    guard aliceStage == .idle && seats > 0 else { return }
    aliceStage = .checked
}

func aliceBooks() {
    guard aliceStage == .checked else { return }
    aliceStage = .booked
    booked += 1
    seats -= 1
}

func bobChecks() {
    guard bobStage == .idle && seats > 0 else { return }
    bobStage = .checked
}

func bobBooks() {
    guard bobStage == .checked else { return }
    bobStage = .booked
    booked += 1
    seats -= 1
}

func notOversold() -> Bool {
    booked <= 1 && seats >= 0
}
