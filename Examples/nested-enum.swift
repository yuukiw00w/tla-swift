// A nested enum: the phase domain is declared inside the
// struct it belongs to, and spelled plainly (`Phase`) or
// qualified (`Job.Phase`) wherever a top-level enum is. The
// generated module is the top-level spelling's.
//
//   swift run tla Examples/nested-enum.swift   (exit code 0)
struct Job {
    enum Phase { case idle, running, done }

    var phase: Phase = .idle

    /// @fair
    mutating func start() {
        guard phase == .idle else { return }
        phase = Phase.running
    }

    /// @fair
    mutating func finish() {
        guard phase == Job.Phase.running else { return }
        phase = .done
    }

    /// @eventually
    func finishes() -> Bool { phase == .done }

    func known() -> Bool {
        phase == .idle || phase == .running || phase == .done
    }
}
