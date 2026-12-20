// The same job with fairness on both actions: a run that could call
// start (then finish) forever but never does is ruled out, so the
// job finishes on every fair run. It still ends in done, where no
// action can run; deadlock is not reported unless -checkDeadlock
// is passed, as in tla-ts.
//   swift run tla Examples/job-fair.swift   (exit code 0)
enum Status { case queued, running, done }

var status: Status = .queued

/// @fair
func start() {
    guard status == .queued else { return }
    status = .running
}

/// @fair
func finish() {
    guard status == .running else { return }
    status = .done
}

/// @eventually
func finishes() -> Bool { status == .done }
