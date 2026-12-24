// An enum with associated values: the payload is part of
// the finite domain, ranging over its type's bounds (an
// Int payload over -3...3), so a parameter of the enum
// type ranges over every case/payload combination and
// `@bounded` narrows it as usual. In the generated TLA+ a
// plain case is its string and a payload case is a record
// carrying the tag and the payload fields
// (`[tag |-> "failed", code |-> 3]`); switch binds the
// payload, as in Swift.
enum Status {
    case idle
    case failed(code: Int)
}

var status: Status = .idle
var lastCode = 0

func fail(code: Int) {
    if status == .idle {
        status = .failed(code: code)
    }
}

func recover() {
    switch status {
    case .idle:
        lastCode = 0
    case .failed(let code):
        lastCode = code
        status = .idle
    }
}

/// @bounded next [.idle, .failed(code: 5)]
func report(next: Status) {
    status = next
}

func small() -> Bool {
    lastCode >= -3 && lastCode <= 5
}
