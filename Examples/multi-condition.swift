// Several conditions in one `if` / `guard`, applied left to
// right: a later condition may read a binding an earlier one
// introduced, and the nil path never evaluates it.
var pending: Int? = nil
var total = 0

func submit(amount: Int) {
    guard pending == nil, amount > 0 else { return }
    pending = amount
}

func add() {
    if let value = pending, total + value <= 2 {
        total += value
        pending = nil
    } else {
        pending = nil
    }
}

func small() -> Bool { total <= 2 }
