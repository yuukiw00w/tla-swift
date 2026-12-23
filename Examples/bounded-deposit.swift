// An explicit parameter domain: `@bounded` narrows what
// callers may pass, as the DSL's `Param(..., in:)` and the
// macros' `@Bounded` do. Without the tag, `amount` would range
// over the Int bounds -3...3 and the first deposit could
// overdraw; with it, deposits are 1 or 2 and the balance
// climbs 0, 1, 2, 3 -- four states, no violation.
//
//   swift run tla Examples/bounded-deposit.swift   (exit code 0)
var balance = 0

/// @bounded amount 1...2
func deposit(amount: Int) {
    guard balance < 2 else { return }
    balance += amount
}

func nonNegative() -> Bool { balance >= 0 }
