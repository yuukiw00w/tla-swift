// The seat race with check and book fused into one atomic action:
// the second booking sees `seats == 0` and is refused, so
// `notOversold` holds and the state space exhausts.
//   swift run tla Examples/race-fixed.swift   (exit code 0)
enum Stage { case idle, booked }

var seats = 1
var aliceStage: Stage = .idle
var bobStage: Stage = .idle
var booked = 0

func aliceBooks() {
    guard aliceStage == .idle && seats > 0 else { return }
    aliceStage = .booked
    booked += 1
    seats -= 1
}

func bobBooks() {
    guard bobStage == .idle && seats > 0 else { return }
    bobStage = .booked
    booked += 1
    seats -= 1
}

func notOversold() -> Bool {
    booked <= 1 && seats >= 0
}
