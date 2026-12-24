// A record view: the projection is a record whose fields
// keep their own types, and other predicates read the fields
// by name -- `view.count` and `view["open"]` are the same
// field read, generating `view.count` / `view.open` in TLA+.
// The projection keeps both fields, so the nonce still
// splits states: five explored states.
//   swift run tla Examples/record-view.swift   (exit code 0)
var count = 0
var nonce = false

func commit(flag: Bool) {
    guard count < 2 else { return }
    count += 1
    nonce = flag
}

/// @view
var view: [String: Any] { ["count": count, "open": !nonce] }

func bounded() -> Bool {
    view.count <= 2
}

func openMatches() -> Bool {
    view["open"] == !nonce
}
