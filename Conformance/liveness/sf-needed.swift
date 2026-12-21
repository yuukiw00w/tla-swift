// send is enabled only while up; flapping breaks weak fairness,
// strong fairness on send delivers.
var up = true
var sent = false
/// @fair
func flap() { up = !up }
/// @strongFair
func send() {
    guard up && !sent else { return }
    sent = true
}
/// @eventually
func delivers() -> Bool { sent }
