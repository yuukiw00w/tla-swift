// Same shape with only weak fairness on send: flapping forever
// without sending is a fair run.
var up = true
var sent = false
/// @fair
func flap() { up = !up }
/// @fair
func send() {
    guard up && !sent else { return }
    sent = true
}
/// @eventually
func delivers() -> Bool { sent }
