// The tla-ts @refines example in Swift shape: a two-phase ledger
// refines the hand-written AbstractBank.tla next to it. Preparing
// a transfer is a stuttering step (the abstract balances do not
// move); committing is an abstract Transfer. The checker projects
// every concrete state through the mapping and checks the
// abstract Init / Next / invariant over the concrete graph.
//   swift run tla Examples/refines-bank.swift   (exit code 0)
enum Account { case alice, bob }
enum Phase { case idle, prepared }

var ledger: [Account: Int] = [.alice: 10, .bob: 10]
var phase: Phase = .idle
var pendingFrom: Account = .alice
var pendingTo: Account = .bob
var pendingAmount: Int = 0

func prepare(from: Account, to: Account, amount: Int) {
    guard phase == .idle, from != to, amount >= 1, amount <= 3,
          ledger[from] >= amount else { return }
    phase = .prepared
    pendingFrom = from
    pendingTo = to
    pendingAmount = amount
}

func commit() {
    guard phase == .prepared else { return }
    ledger[pendingFrom] -= pendingAmount
    ledger[pendingTo] += pendingAmount
    phase = .idle
    pendingAmount = 0
}

func abort() {
    guard phase == .prepared else { return }
    phase = .idle
    pendingAmount = 0
}

func noOverdraft() -> Bool {
    ledger[.alice] >= 0 && ledger[.bob] >= 0
}

/// @refines ./AbstractBank.tla
func refinesBank() -> [String: Any] {
    ["balances": ledger]
}
