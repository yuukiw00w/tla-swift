// A user-supplied intermediate predicate: Alice's balance
// settles into Bob's before Bob's drains, so the proof
// chain stages through "Alice is empty". That predicate
// is over a dictionary subscript, which the automatic
// candidate set (Bool operators and variable/literal
// comparisons) cannot spell, so without @via only finite
// exhaustion proves the property, labelled as such.
//   swift run tla prove Examples/prove-via.swift   (exit code 0)
enum Account { case alice, bob }
var balances: [Account: Int] = [.alice: 2, .bob: 1]
var aliceBalance: Int { balances[.alice] }
var bobBalance: Int { balances[.bob] }

/// @fair
func settle() {
    if balances[.alice] > 0 {
        balances[.alice] -= 1
        balances[.bob] += 1
    } else if balances[.bob] > 0 {
        balances[.bob] -= 1
    }
}

func nonNegative() -> Bool {
    balances[.alice] >= 0 && balances[.bob] >= 0
}

/// @eventually
/// @via aliceBalance == 0
func drained() -> Bool {
    balances[.alice] == 0 && balances[.bob] == 0
}
