// Two fair steps in sequence: leadsTo across the chain.
enum Phase { case idle, prepared, committed }
var phase: Phase = .idle
/// @fair
func prepare() {
    guard phase == .idle else { return }
    phase = .prepared
}
/// @fair
func commit() {
    guard phase == .prepared else { return }
    phase = .committed
}
/// @leadsTo committedNow
var preparedNow: Bool { phase == .prepared }
var committedNow: Bool { phase == .committed }
/// @eventually
func commits() -> Bool { phase == .committed }
