// Fairness over an Int parameter: every deposit(amount) instance
// is weakly fair, so some deposit eventually happens.
var balance = 0
/// @fair
func deposit(amount: Int) {
    guard amount > 0 && balance == 0 else { return }
    balance += amount
}
/// @eventually
func positive() -> Bool { balance > 0 }
