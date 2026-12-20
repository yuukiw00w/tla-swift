// A job that can stall: every path ends in done, but nothing says
// start or finish is ever called, so stuttering forever is a legal
// run and @eventually fails. The tla-ts temporal-properties example.
//   swift run tla Examples/job.swift   (exit code 1)
enum Status { case queued, running, done }

var status: Status = .queued

func start() {
    guard status == .queued else { return }
    status = .running
}

func finish() {
    guard status == .running else { return }
    status = .done
}

/// @eventually
func finishes() -> Bool { status == .done }
