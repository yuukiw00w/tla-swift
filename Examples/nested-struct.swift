struct Job {
    struct Progress {
        var done = 0
        var total = 2
        var open = true
    }
    var progress = Progress()
    var retries = 0
    mutating func advance() {
        guard progress.open, progress.done < progress.total
        else { return }
        progress.done += 1
        if progress.done == progress.total {
            progress.open = false
        }
    }
    mutating func reset() {
        guard !progress.open, retries < 2 else { return }
        progress = Progress(done: 0, open: true)
        retries += 1
    }
    func bounded() -> Bool {
        progress.done <= progress.total && retries <= 2
    }
}
