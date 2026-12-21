// Per-instance weak fairness: pick(alice) and pick(bob) are each
// fair, so both eventually get picked. Whole-action fairness
// would allow picking alice forever.
enum Worker { case alice, bob }
var doneAlice = false
var doneBob = false
/// @fair
func pick(worker: Worker) {
    switch worker {
    case .alice: doneAlice = true
    case .bob: doneBob = true
    }
}
/// @eventually
func bothDone() -> Bool { doneAlice && doneBob }
