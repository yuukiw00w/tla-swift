#if !os(WASI)
import Foundation
#endif

#if canImport(Glibc)
import Glibc
#elseif canImport(Darwin)
import Darwin
#endif

/// An external SMT solver backend for proof obligations the
/// built-in linear fragment cannot decide: nonlinear integer
/// arithmetic and quantification over infinite domains.
///
/// The obligation (assumptions plus the negated goal, or one
/// branch of `Inv /\ guards /\ ~Inv'`) is translated to
/// SMT-LIB and handed to the solver process on stdin.
/// Conjuncts outside the translatable fragment are dropped,
/// which only enlarges the system -- the same stance as the
/// linear fragment -- so the soundness contract is:
///
/// - `unsat` is a proof of the obligation;
/// - `sat` is a refutation only after the solver's model
///   verifies by exact evaluation (a bogus or partial model
///   is never reported as a counterexample);
/// - `unknown`, a timeout, a missing solver, and an
///   obligation with nothing translatable stay unproven,
///   with the reason named.
///
/// Integers are mathematical (SMT `Int`), as in the linear
/// fragment; the TLA+ floor semantics (`\div`, `%`) is
/// SMT `div`/`mod` directly, with any divisor (both leave
/// a zero divisor unspecified), while the Swift truncating
/// semantics (`/`, `%`) translates only with a nonzero
/// literal divisor, where the floor adjustment is exact.
/// An untyped TLA+ variable
/// read arithmetically is declared `Int` (a variable read
/// both arithmetically and as another sort makes the whole
/// attempt untranslatable rather than guessed).
///
/// No solver is bundled. Install one (for example z3:
/// https://github.com/Z3Prover/z3/releases) and either pass
/// its path, set `$TLA_SMT_SOLVER`, or put `z3` / `cvc5` on
/// `PATH` for discovery. A `BY SMTT(...)` proof step
/// requests this backend explicitly and discovers a solver
/// when no option was given; `tla prove --smt` enables it
/// as the fallback for ordinary proving.
public struct SMTBackendOptions: Equatable, Sendable {
    /// The solver executable; nil discovers one from
    /// `$TLA_SMT_SOLVER`, then `z3` / `cvc5` on `PATH`.
    public var executablePath: String?
    /// Per-obligation solver timeout, in seconds.
    public var timeoutSeconds: Double

    public init(
        executablePath: String? = nil,
        timeoutSeconds: Double = 10
    ) {
        self.executablePath = executablePath
        self.timeoutSeconds = timeoutSeconds
    }

    /// Discovers a solver executable: `$TLA_SMT_SOLVER`
    /// first, then `z3`, then `cvc5` on `PATH`. Only
    /// executable paths are returned, so a nil result means
    /// no solver is available (callers report the obligation
    /// unproven rather than failing).
    public static func discoverExecutable(
        environment providedEnvironment: [String: String]? = nil,
        isExecutable providedIsExecutable: ((String) -> Bool)? = nil
    ) -> String? {
        // Nil means the process environment / the real
        // executable test; the defaults cannot spell the
        // internal helpers in a public default argument.
        let environment = providedEnvironment ?? processEnvironment()
        let isExecutable = providedIsExecutable
            ?? isExecutableFile(atPath:)
        if let override = environment["TLA_SMT_SOLVER"],
           !override.isEmpty, isExecutable(override) {
            return override
        }
        let directories = (environment["PATH"] ?? "")
            .split(separator: ":").map(String.init)
        for name in ["z3", "cvc5"] {
            for directory in directories where !directory.isEmpty {
                let candidate = directory + "/" + name
                if isExecutable(candidate) {
                    return candidate
                }
            }
        }
        return nil
    }

    /// The executable to run: the explicit path when given
    /// (even if missing, so the failure names it), else the
    /// discovered one.
    func resolvedExecutable() -> String? {
        executablePath ?? Self.discoverExecutable()
    }
}

/// The outcome of one SMT attempt on one obligation branch.
enum SMTBranchOutcome {
    /// The solver answered `unsat`: the branch has no
    /// counterexample.
    case proved
    /// The solver answered `sat` with this model, as a
    /// linear-style witness plus where each witness variable
    /// lives, for exact verification by the caller.
    case sat(
        witness: [String: Int],
        variables: [String: ProofVariable])
    /// Anything else, with the reason the obligation stays
    /// unproven.
    case unproven(reason: String)
}

/// Attempts one obligation branch (a conjunction that must
/// be unsatisfiable for the obligation to hold) with the
/// SMT backend.
func smtAttempt(
    conjuncts: [Expr],
    model: AnalyzedModel,
    extraIntegerNames: Set<String>,
    options: SMTBackendOptions
) -> SMTBranchOutcome {
    #if os(WASI)
    return .unproven(reason: smtSubprocessUnavailableReason)
    #else
    guard let executable = options.resolvedExecutable() else {
        return .unproven(
            reason: "SMT backend requested but no solver was "
                + "found (set $TLA_SMT_SOLVER or put z3/cvc5 "
                + "on PATH)")
    }
    var translator = SMTTranslator(
        model: model, extraIntegerNames: extraIntegerNames)
    var assertions: [String] = []
    var dropped = 0
    for conjunct in conjuncts {
        if let term = translator.translate(
            conjunct, expected: .bool) {
            assertions.append(term)
        } else {
            dropped += 1
        }
        if let conflict = translator.sortConflict {
            return .unproven(
                reason: "SMT translation gave up: \(conflict)")
        }
    }
    guard !assertions.isEmpty else {
        return .unproven(
            reason: "SMT translation gave up: no conjunct of "
                + "the obligation is in the translatable "
                + "fragment (integer/Bool arithmetic, "
                + "quantification over Int/Nat/ranges)")
    }
    _ = dropped
    var script = "(set-option :produce-models true)\n"
    for declaration in translator.declarations {
        script += "(declare-const \(declaration.name) "
            + "\(declaration.sort.smtName))\n"
    }
    for side in translator.sideAssertions {
        script += "(assert \(side))\n"
    }
    for assertion in assertions {
        script += "(assert \(assertion))\n"
    }
    script += "(check-sat)\n(get-model)\n"

    let run = runSolver(
        executable: executable, script: script,
        timeoutSeconds: options.timeoutSeconds)
    switch run {
    case .failed(let reason):
        return .unproven(reason: reason)
    case .output(let output):
        let firstLine = output
            .split(separator: "\n", omittingEmptySubsequences: true)
            .first.map(String.init) ?? ""
        switch trimmingWhitespace(firstLine) {
        case "unsat":
            return .proved
        case "sat":
            let values = parseSolverModel(output)
            var witness: [String: Int] = [:]
            var variables: [String: ProofVariable] = [:]
            for declaration in translator.declarations {
                guard let origin = declaration.origin,
                      let value = values[declaration.rawName],
                      case .int(let intValue) = value
                else { continue }
                witness[origin.key] = intValue
                variables[origin.key] = origin.proofVariable
            }
            return .sat(witness: witness, variables: variables)
        case "unknown":
            return .unproven(
                reason: "SMT solver answered unknown "
                    + "(the obligation stays unproven)")
        default:
            let excerpt = replacingOccurrences(
                in: output.prefix(200), of: "\n", with: " ")
            return .unproven(
                reason: "SMT solver output was not understood: "
                    + "\(excerpt)")
        }
    }
    #endif
}

enum SolverRun {
    case output(String)
    case failed(String)
}

/// Why an SMT attempt cannot run on WASI: there is no
/// solver process to spawn in a browser (or any WASI
/// host), so the obligation stays unproven -- the same
/// outcome as a missing solver on the host, never a
/// proof or a refutation.
let smtSubprocessUnavailableReason =
    "SMT backend unavailable in the Wasm build: no solver "
    + "process can be spawned, so the obligation stays "
    + "unproven"

/// How to launch the solver process: the executable to
/// spawn, its arguments, and an explicit environment when
/// one is needed (nil inherits the caller's).
struct SolverLaunchPlan: Equatable {
    var executable: String
    var arguments: [String]
    var environment: [String: String]?
}

/// Decides how to launch the solver at `executable`, or
/// nil when it cannot be launched at all.
///
/// A real solver binary launches directly with the
/// inherited environment, exactly as before. A shell
/// script -- a `.sh` file, or a file whose shebang names
/// a shell -- launches through that shell instead, with
/// the standard directories guaranteed on `PATH`.
///
/// The script path exists because direct script launching
/// proved environment-sensitive: on macOS the
/// fake-solver tests (shebang scripts written to a
/// temporary directory, spawned via
/// `Process.executableURL`) failed while the identical
/// scripts passed on Linux. Whether the cause is the
/// execute bit not surviving the temporary directory, a
/// restricted test-runner environment, or `PATH`
/// resolution for the commands the script calls, routing
/// through the interpreter with an explicit `PATH`
/// removes all three dependencies: a readable script
/// runs even without its execute bit, and the commands
/// it calls resolve the same way on every platform. A
/// script whose shebang names a non-shell interpreter
/// (for example a Python wrapper) still launches
/// directly, so its interpreter is honored.
func solverLaunchPlan(
    executable: String,
    arguments: [String],
    environment: [String: String] = processEnvironment()
) -> SolverLaunchPlan? {
    if let shell = shellInterpreter(forScriptAt: executable) {
        return SolverLaunchPlan(
            executable: shell.path,
            arguments: shell.options + [executable] + arguments,
            environment: environmentWithStandardPath(environment))
    }
    guard isExecutableFile(atPath: executable)
    else { return nil }
    return SolverLaunchPlan(
        executable: executable, arguments: arguments,
        environment: nil)
}

/// The shell to run the file at `path` through, when the
/// file is a shell script: a `.sh` file (with or without
/// a shebang), or a file whose shebang names a shell
/// (`#!/bin/sh`, `#!/usr/bin/env bash`, ...). Shebang
/// options (`#!/bin/sh -e`) are carried over. Nil for
/// binaries and non-shell scripts, which launch
/// directly.
private func shellInterpreter(
    forScriptAt path: String
) -> (path: String, options: [String])? {
    let shells: Set<String> = ["sh", "bash", "dash", "ksh", "zsh"]
    guard let head = readFileHead(atPath: path, count: 256)
    else { return nil }
    let text = String(decoding: head, as: UTF8.self)
    if text.hasPrefix("#!") {
        let firstLine = text
            .split(separator: "\n", omittingEmptySubsequences: false)
            .first.map(String.init) ?? ""
        let tokens = firstLine.dropFirst(2)
            .split(whereSeparator: {
                $0 == " " || $0 == "\t" || $0 == "\r"
            })
            .map(String.init)
        guard let interpreter = tokens.first else { return nil }
        let interpreterName =
            lastPathComponent(of: interpreter)
        if shells.contains(interpreterName) {
            // An absolute interpreter path is used as-is;
            // a bare name falls back to /bin/sh, which
            // exists on both macOS and Linux.
            return (
                interpreter.hasPrefix("/")
                    ? interpreter : "/bin/sh",
                Array(tokens.dropFirst()))
        }
        if interpreterName == "env",
           tokens.count > 1,
           shells.contains(
               lastPathComponent(of: tokens[1])) {
            // `#!/usr/bin/env bash`: resolve the shell
            // against the standard directories rather
            // than trusting the caller's PATH.
            let name =
                lastPathComponent(of: tokens[1])
            let options = Array(tokens.dropFirst(2))
            for directory in ["/bin", "/usr/bin"] {
                let candidate = directory + "/" + name
                if isExecutableFile(atPath: candidate) {
                    return (candidate, options)
                }
            }
            return ("/bin/sh", options)
        }
        // A non-shell interpreter (python3, ...): launch
        // directly so the shebang is honored.
        return nil
    }
    if pathExtension(of: path).lowercased() == "sh" {
        return ("/bin/sh", [])
    }
    return nil
}

/// The caller's environment with the standard command
/// directories guaranteed on `PATH`, so a solver script
/// finds `cat` and friends even when the hosting process
/// (a test runner, a GUI app) was started with a minimal
/// or empty `PATH`. Existing entries keep their order
/// and priority.
private func environmentWithStandardPath(
    _ environment: [String: String]
) -> [String: String] {
    var result = environment
    var directories = (environment["PATH"] ?? "")
        .split(separator: ":").map(String.init)
        .filter { !$0.isEmpty }
    for directory in ["/usr/local/bin", "/usr/bin", "/bin",
                      "/usr/sbin", "/sbin"]
    where !directories.contains(directory) {
        directories.append(directory)
    }
    result["PATH"] = directories.joined(separator: ":")
    return result
}

/// Runs the solver with the script on stdin, enforcing the
/// timeout. Arguments follow the solver's own SMT-LIB
/// stdin convention, by executable name; an unknown name
/// gets no arguments (the script alone).
func runSolver(
    executable: String, script: String, timeoutSeconds: Double
) -> SolverRun {
    let name = lastPathComponent(of: executable)
    let arguments: [String]
    switch name {
    case "z3":
        arguments = ["-in", "-smt2"]
    case "cvc5":
        arguments = ["--lang=smt2"]
    default:
        arguments = []
    }
    switch runExternalProcess(
        executable: executable, arguments: arguments,
        input: script, timeoutSeconds: timeoutSeconds,
        label: "SMT solver")
    {
    case .failed(let reason):
        return .failed(reason)
    case .output(let output, _):
        return .output(output)
    }
}

/// The outcome of one external backend process run: its
/// merged stdout/stderr and exit status, or why it could
/// not run to completion. Shared by the SMT, Isabelle,
/// and Zenon backends, which differ only in arguments,
/// input, and how success is read from the output.
enum ExternalProcessRun {
    case output(String, status: Int32)
    case failed(String)
}

/// Runs an external backend process with `input` on its
/// standard input, enforcing the timeout. The pipe
/// servicing (dedicated threads, SIGPIPE blocked in the
/// writer) is the slice-89 arrangement; see below.
func runExternalProcess(
    executable: String, arguments: [String], input: String,
    timeoutSeconds: Double, label: String
) -> ExternalProcessRun {
    #if os(WASI)
    // `Process` does not exist on WASI; report the
    // obligation unproven instead of spawning anything.
    return .failed(smtSubprocessUnavailableReason)
    #else
    guard let plan = solverLaunchPlan(
        executable: executable, arguments: arguments)
    else {
        return .failed(
            "\(label) not found or not executable: "
                + executable)
    }
    let process = Process()
    process.executableURL = URL(fileURLWithPath: plan.executable)
    process.arguments = plan.arguments
    if let environment = plan.environment {
        process.environment = environment
    }
    let stdin = Pipe()
    let stdout = Pipe()
    process.standardInput = stdin
    process.standardOutput = stdout
    process.standardError = stdout
    // Spawn with a cleared signal mask, restoring this
    // thread's mask immediately afterwards: the child
    // inherits the spawning thread's mask, and a host
    // that blocks most signals (the Swift Testing
    // runner does) would otherwise hand the backend a
    // mask under which it never receives the signals
    // it waits on -- real Isabelle2026 hung until the
    // backend timeout when spawned from the test
    // runner, while the same obligation proved in
    // seconds from the CLI (slice 125).
    var emptyMask = sigset_t()
    sigemptyset(&emptyMask)
    var previousMask = sigset_t()
    pthread_sigmask(SIG_SETMASK, &emptyMask, &previousMask)
    let launchError: Error?
    do {
        try process.run()
        launchError = nil
    } catch {
        launchError = error
    }
    pthread_sigmask(SIG_SETMASK, &previousMask, nil)
    if let launchError {
        return .failed(
            "\(label) could not be launched (\(executable)): "
                + launchError.localizedDescription)
    }
    let deadline = Date().addingTimeInterval(
        max(timeoutSeconds, 0.01))
    // Both pipe ends are serviced by dedicated threads,
    // never a dispatch queue: under the parallel test
    // suite the global queue's worker pool saturates with
    // blocked threads, and a queued stdin write starved
    // until the solver timeout terminated the solver --
    // after which the late write into the closed pipe
    // raised SIGPIPE in the host process (slice 89; the
    // macOS full-suite failure). The writer additionally
    // blocks SIGPIPE in its own thread and writes with
    // POSIX `write` in a poll loop bounded by the
    // deadline, so a solver that exits without reading
    // its stdin yields EPIPE inside the backend, never a
    // signal in the host, and no I/O thread outlives the
    // run by more than a poll slice.
    let outputBox = LockedBox(Data())
    let ioStop = LockedBox(false)
    let stdoutHandle = stdout.fileHandleForReading
    let reader = Thread {
        readSolverOutput(
            from: stdoutHandle, deadline: deadline,
            stop: ioStop, box: outputBox)
    }
    reader.name = "tla-swift solver reader"
    reader.qualityOfService = .userInitiated
    reader.start()
    let stdinHandle = stdin.fileHandleForWriting
    let writer = Thread {
        writeSolverScript(
            to: stdinHandle, script: input,
            deadline: deadline, stop: ioStop)
    }
    writer.name = "tla-swift solver writer"
    writer.qualityOfService = .userInitiated
    writer.start()
    while process.isRunning, Date() < deadline {
        Thread.sleep(forTimeInterval: 0.005)
    }
    if process.isRunning {
        process.terminate()
        let grace = Date().addingTimeInterval(1)
        while process.isRunning, Date() < grace {
            Thread.sleep(forTimeInterval: 0.005)
        }
        if process.isRunning {
            kill(process.processIdentifier, SIGKILL)
        }
        ioStop.set(true)
        return .failed(
            "\(label) timed out after "
                + "\(timeoutSeconds) seconds "
                + "(the obligation stays unproven)")
    }
    // Let the reader drain the pipe.
    let drainDeadline = Date().addingTimeInterval(2)
    while !reader.isFinished, Date() < drainDeadline {
        Thread.sleep(forTimeInterval: 0.005)
    }
    ioStop.set(true)
    let output = String(
        decoding: outputBox.get(), as: UTF8.self)
    return .output(output, status: process.terminationStatus)
    #endif
}

#if !os(WASI)
/// Writes the script to the solver's stdin and closes
/// it, so the solver sees end of input. Runs on its own
/// thread (see `runSolver`): SIGPIPE is blocked in this
/// thread, the descriptor is nonblocking, and the poll
/// loop is bounded by the solver deadline and the stop
/// flag, so a solver that exits (or closes stdin)
/// without reading a script larger than the pipe buffer
/// surfaces as EPIPE here instead of killing the host
/// process with SIGPIPE, and a solver that never reads
/// cannot pin the thread past the deadline.
private func writeSolverScript(
    to handle: FileHandle, script: String,
    deadline: Date, stop: LockedBox<Bool>
) {
    var signalSet = sigset_t()
    sigemptyset(&signalSet)
    sigaddset(&signalSet, SIGPIPE)
    pthread_sigmask(SIG_BLOCK, &signalSet, nil)
    let descriptor = handle.fileDescriptor
    #if canImport(Darwin)
    // Belt and braces on macOS: this descriptor never
    // raises SIGPIPE at all.
    _ = fcntl(descriptor, F_SETNOSIGPIPE, 1)
    #endif
    setNonblocking(descriptor)
    let bytes = [UInt8](script.utf8)
    var offset = 0
    while offset < bytes.count, !stop.get() {
        let remaining = deadline.timeIntervalSinceNow
        if remaining <= 0 { break }
        var pollDescriptor = pollfd(
            fd: descriptor, events: Int16(POLLOUT),
            revents: 0)
        let ready = poll(
            &pollDescriptor, 1, pollSliceMilliseconds(remaining))
        if ready < 0 {
            if errno == EINTR { continue }
            break
        }
        if ready == 0 { continue }
        // POLLERR/POLLHUP ride along with POLLOUT when the
        // reader is gone; the write below then reports
        // EPIPE, which ends the loop the same way.
        let written = bytes.withUnsafeBytes { buffer in
            write(
                descriptor,
                buffer.baseAddress!.advanced(by: offset),
                bytes.count - offset)
        }
        if written > 0 {
            offset += written
        } else if written < 0,
                  errno == EINTR || errno == EAGAIN
                    || errno == EWOULDBLOCK {
            continue
        } else {
            break
        }
    }
    try? handle.close()
}

/// Reads the solver's stdout (stderr is merged into it)
/// until end of file, the stop flag, or a grace period
/// past the solver deadline -- whichever comes first --
/// and hands the bytes back through `box`. Poll-based
/// like the writer, so a grandchild process inheriting
/// the pipe cannot pin the reader thread after the run
/// has already returned.
private func readSolverOutput(
    from handle: FileHandle, deadline: Date,
    stop: LockedBox<Bool>, box: LockedBox<Data>
) {
    let descriptor = handle.fileDescriptor
    setNonblocking(descriptor)
    let hardDeadline = deadline.addingTimeInterval(3)
    var data = Data()
    var chunk = [UInt8](repeating: 0, count: 8192)
    while !stop.get() {
        let remaining = hardDeadline.timeIntervalSinceNow
        if remaining <= 0 { break }
        var pollDescriptor = pollfd(
            fd: descriptor, events: Int16(POLLIN),
            revents: 0)
        let ready = poll(
            &pollDescriptor, 1, pollSliceMilliseconds(remaining))
        if ready < 0 {
            if errno == EINTR { continue }
            break
        }
        if ready == 0 { continue }
        let count = chunk.withUnsafeMutableBytes { buffer in
            read(descriptor, buffer.baseAddress, buffer.count)
        }
        if count > 0 {
            data += chunk.prefix(count)
            // Publish incrementally: if the drain wait in
            // `runSolver` expires first (a grandchild
            // holding the pipe open), the caller still
            // sees everything read so far.
            box.set(data)
        } else if count == 0 {
            break
        } else if errno == EINTR || errno == EAGAIN
            || errno == EWOULDBLOCK {
            continue
        } else {
            break
        }
    }
    box.set(data)
    try? handle.close()
}

/// One poll wait: at most 100 ms, so the stop flag and
/// the deadline are honored promptly, and at least 1 ms
/// so a nearly-expired deadline does not busy-spin.
private func pollSliceMilliseconds(
    _ remaining: TimeInterval
) -> Int32 {
    Int32(max(1, min(remaining, 0.1) * 1000))
}

private func setNonblocking(_ descriptor: Int32) {
    let flags = fcntl(descriptor, F_GETFL)
    if flags >= 0 {
        _ = fcntl(descriptor, F_SETFL, flags | O_NONBLOCK)
    }
}
#endif

/// A lock-guarded cell for handing pipe output back from
/// the reader thread.
private final class LockedBox<Value>: @unchecked Sendable {
    private var value: Value
    private let lock = CoreLock()

    init(_ value: Value) { self.value = value }

    func set(_ newValue: Value) {
        lock.lock()
        value = newValue
        lock.unlock()
    }

    func get() -> Value {
        lock.lock()
        defer { lock.unlock() }
        return value
    }
}

/// Parses a solver model: z3's `(define-fun name () Sort
/// value)` entries and the `((name value) ...)` shape.
/// Only Int and Bool values are read; anything else is
/// skipped (the exact verification then decides).
private func parseSolverModel(
    _ output: String
) -> [String: Value] {
    var values: [String: Value] = [:]
    let tokens = smtTokens(output)
    var index = 0
    func peek(_ offset: Int = 0) -> String? {
        index + offset < tokens.count
            ? tokens[index + offset] : nil
    }
    // Skip the leading sat/unsat/unknown line's token.
    if let first = peek(),
       ["sat", "unsat", "unknown"].contains(first) {
        index += 1
    }
    while index < tokens.count {
        if peek() == "(", peek(1) == "define-fun",
           let name = peek(2) {
            // (define-fun name (params) Sort value)
            var cursor = index + 3
            var depth = 0
            // Skip the parameter list.
            while cursor < tokens.count {
                if tokens[cursor] == "(" { depth += 1 }
                if tokens[cursor] == ")" {
                    depth -= 1
                    if depth == 0 { cursor += 1; break }
                }
                cursor += 1
            }
            cursor += 1  // the sort
            if let (value, consumed) = parseSMTValue(
                tokens, at: cursor) {
                values[unquoteSMTSymbol(name)] = value
                index = cursor + consumed
                continue
            }
        }
        if peek() == "(", let name = peek(1),
           name != "define-fun",
           let (value, consumed) = parseSMTValue(
               tokens, at: index + 2),
           peek(2 + consumed) == ")" {
            values[unquoteSMTSymbol(name)] = value
            index += 3 + consumed
            continue
        }
        index += 1
    }
    return values
}

/// An Int or Bool value at a token position: `5`, `(- 5)`,
/// `true`, `false`.
private func parseSMTValue(
    _ tokens: [String], at index: Int
) -> (Value, Int)? {
    guard index < tokens.count else { return nil }
    switch tokens[index] {
    case "true":
        return (.bool(true), 1)
    case "false":
        return (.bool(false), 1)
    case "(":
        guard index + 3 < tokens.count,
              tokens[index + 1] == "-",
              let magnitude = Int(tokens[index + 2]),
              tokens[index + 3] == ")"
        else { return nil }
        return (.int(-magnitude), 4)
    default:
        guard let value = Int(tokens[index]) else {
            return nil
        }
        return (.int(value), 1)
    }
}

/// Splits SMT-LIB output into parentheses, quoted symbols,
/// strings, and atoms.
private func smtTokens(_ text: String) -> [String] {
    var tokens: [String] = []
    var current = ""
    var quoted: Character?
    func flush() {
        if !current.isEmpty {
            tokens.append(current)
            current = ""
        }
    }
    for character in text {
        if let quote = quoted {
            current.append(character)
            if character == quote {
                quoted = nil
                flush()
            }
            continue
        }
        switch character {
        case "(", ")":
            flush()
            tokens.append(String(character))
        case "|", "\"":
            flush()
            quoted = character
            current.append(character)
        case " ", "\n", "\t", "\r":
            flush()
        default:
            current.append(character)
        }
    }
    flush()
    return tokens
}

private func unquoteSMTSymbol(_ name: String) -> String {
    if name.hasPrefix("|"), name.hasSuffix("|"),
       name.count >= 2 {
        return String(name.dropFirst().dropLast())
    }
    return name
}

/// Quotes a name as an SMT-LIB symbol when it is not a
/// plain symbol already.
private func smtSymbol(_ name: String) -> String {
    let plain = name.allSatisfy {
        $0.isLetter || $0.isNumber
            || "_~!@$%^&*_-+=<>.?/".contains($0)
    } && !(name.first?.isNumber ?? false)
    return plain && !name.isEmpty ? name : "|\(name)|"
}

// MARK: - Translation

private enum SMTSort: Equatable {
    case int
    case bool

    var smtName: String {
        switch self {
        case .int: return "Int"
        case .bool: return "Bool"
        }
    }
}

private struct SMTDeclaration {
    /// The SMT-LIB symbol (quoted when needed).
    let name: String
    /// The unquoted spelling, which the model parser keys
    /// values by.
    let rawName: String
    let sort: SMTSort
    /// Where the value lives for witness reconstruction;
    /// nil for abstract variables (lengths are recorded
    /// with their proof variable, bound names never reach
    /// declarations).
    let origin: SMTOrigin?
}

private struct SMTOrigin {
    let key: String
    let proofVariable: ProofVariable
}

/// Translates obligation conjuncts to SMT-LIB terms. A nil
/// term means the conjunct is outside the fragment and is
/// dropped (enlarging the system, never shrinking it);
/// `sortConflict` means a name was read at two sorts and
/// the whole attempt must be abandoned.
private struct SMTTranslator {
    let model: AnalyzedModel
    let extraIntegerNames: Set<String>
    private(set) var declarations: [SMTDeclaration] = []
    private var declaredSorts: [String: SMTSort] = [:]
    private(set) var sideAssertions: [String] = []
    private(set) var sortConflict: String?
    /// Bound names (quantifier binders) to their term and
    /// sort; a finite-domain binder maps to each literal in
    /// turn during expansion.
    var bound: [String: (term: String, sort: SMTSort)] = [:]

    init(model: AnalyzedModel, extraIntegerNames: Set<String>) {
        self.model = model
        self.extraIntegerNames = extraIntegerNames
    }

    /// Declares (once) a free variable and returns its term.
    mutating func declare(
        _ name: String, sort: SMTSort, origin: SMTOrigin?
    ) -> String? {
        if let existing = declaredSorts[name] {
            if existing != sort {
                sortConflict = "'\(name)' is read as both "
                    + "\(existing.smtName) and \(sort.smtName)"
                return nil
            }
            return smtSymbol(name)
        }
        declaredSorts[name] = sort
        declarations.append(SMTDeclaration(
            name: smtSymbol(name), rawName: name, sort: sort,
            origin: origin))
        return smtSymbol(name)
    }

    /// The sort a state variable is declared at, when its
    /// type (or the expected sort, for an untyped TLA+
    /// variable) decides one.
    func variableSort(
        _ name: String, expected: SMTSort?
    ) -> SMTSort? {
        switch model.variableTypes[name] {
        case .int:
            return .int
        case .bool:
            return .bool
        case nil:
            return expected ?? .int
        default:
            return nil
        }
    }

    mutating func stateVariable(
        _ name: String, after: Bool, expected: SMTSort?
    ) -> (term: String, sort: SMTSort)? {
        guard model.variables.contains(where: { $0.name == name }),
              let sort = variableSort(name, expected: expected)
        else { return nil }
        let declaredName = after ? "\(name)'" : name
        let origin = sort == .int
            ? SMTOrigin(
                key: proofKeyForSMT(stateName: name, after: after),
                proofVariable: ProofVariable(
                    stateName: name, dictionaryKey: nil,
                    after: after, kind: .integer))
            : nil
        guard let term = declare(
            declaredName, sort: sort, origin: origin)
        else { return nil }
        return (term, sort)
    }

    /// Translates an expression; `expected` is the sort the
    /// context needs, used to type untyped variables and to
    /// reject sort mismatches as untranslatable.
    mutating func translate(
        _ expression: Expr, expected: SMTSort?
    ) -> String? {
        guard let (term, sort) = translateSorted(
            expression, expected: expected)
        else { return nil }
        if let expected, sort != expected { return nil }
        return term
    }

    mutating func translateSorted(
        _ expression: Expr, expected: SMTSort?
    ) -> (term: String, sort: SMTSort)? {
        switch expression.kind {
        case .literal(.int(let value)):
            return (value < 0 ? "(- \(-value))" : "\(value)", .int)
        case .literal(.bool(let value)):
            return (value ? "true" : "false", .bool)
        case .identifier(let name):
            if let boundEntry = bound[name] {
                return boundEntry
            }
            if let constant = model.constantValues[name] {
                switch constant {
                case .int(let value):
                    return (
                        value < 0 ? "(- \(-value))" : "\(value)",
                        .int)
                case .bool(let value):
                    return (value ? "true" : "false", .bool)
                default:
                    return nil
                }
            }
            if extraIntegerNames.contains(name) {
                let origin = SMTOrigin(
                    key: proofKeyForSMT(
                        stateName: name, after: false),
                    proofVariable: ProofVariable(
                        stateName: name, dictionaryKey: nil,
                        after: false, kind: .integer))
                guard let term = declare(
                    name, sort: .int, origin: origin)
                else { return nil }
                return (term, .int)
            }
            return stateVariable(
                name, after: false, expected: expected)
        case .prime(let inner):
            guard case .identifier(let name) = inner.kind
            else { return nil }
            return stateVariable(
                name, after: true, expected: expected)
        case .unchanged(let inner):
            guard case .identifier(let name) = inner.kind,
                  let before = stateVariable(
                      name, after: false, expected: nil),
                  let after = stateVariable(
                      name, after: true, expected: before.sort)
            else { return nil }
            return ("(= \(after.term) \(before.term))", .bool)
        case .label(_, let body):
            return translateSorted(body, expected: expected)
        case .unary(.not, let inner):
            guard let term = translate(inner, expected: .bool)
            else { return nil }
            return ("(not \(term))", .bool)
        case .unary(.negate, let inner):
            guard let term = translate(inner, expected: .int)
            else { return nil }
            return ("(- \(term))", .int)
        case .binary(let op, let left, let right):
            return translateBinary(op, left, right)
        case .conditional(let condition, let thenExpr, let elseExpr):
            guard let conditionTerm = translate(
                condition, expected: .bool),
                  let thenSorted = translateSorted(
                      thenExpr, expected: expected),
                  let elseTerm = translate(
                      elseExpr, expected: thenSorted.sort)
            else { return nil }
            return (
                "(ite \(conditionTerm) \(thenSorted.term) "
                    + "\(elseTerm))",
                thenSorted.sort)
        case .index(let base, let key), .tlaIndex(let base, let key):
            return dictionaryEntry(base: base, key: key)
        case .member(let base, let name):
            return memberTerm(base: base, name: name)
        case .functionCall(let name, let arguments):
            return functionCallTerm(name: name, arguments: arguments)
        case .quantified(let isUniversal, let binders, let body):
            return quantifiedTerm(
                isUniversal: isUniversal, binders: binders,
                body: body)
        case .letIn(let bindings, let body):
            // Parameterless LET definitions substitute away.
            var definitions: [String: Expr] = [:]
            for binding in bindings
            where binding.parameters.isEmpty
                && binding.operatorParameters.isEmpty {
                definitions[binding.name] = binding.value
            }
            guard definitions.count == bindings.count,
                  let substituted = substituting(
                      body,
                      replacementFreeNames: Set(
                          definitions.values.flatMap {
                              freeIdentifiers($0)
                          }),
                      replace: { definitions[$0] })
            else { return nil }
            return translateSorted(
                substituted, expected: expected)
        default:
            return nil
        }
    }

    mutating func translateBinary(
        _ op: BinaryOperator, _ left: Expr, _ right: Expr
    ) -> (term: String, sort: SMTSort)? {
        switch op {
        case .and, .or, .implies, .iff:
            guard let leftTerm = translate(left, expected: .bool),
                  let rightTerm = translate(right, expected: .bool)
            else { return nil }
            let symbol = switch op {
            case .and: "and"
            case .or: "or"
            case .implies: "=>"
            default: "="
            }
            return ("(\(symbol) \(leftTerm) \(rightTerm))", .bool)
        case .less, .lessOrEqual, .greater, .greaterOrEqual:
            guard let leftTerm = translate(left, expected: .int),
                  let rightTerm = translate(right, expected: .int)
            else { return nil }
            let symbol = switch op {
            case .less: "<"
            case .lessOrEqual: "<="
            case .greater: ">"
            default: ">="
            }
            return ("(\(symbol) \(leftTerm) \(rightTerm))", .bool)
        case .equal, .notEqual:
            guard let leftSorted = translateSorted(
                left, expected: nil),
                  let rightTerm = translate(
                      right, expected: leftSorted.sort)
            else { return nil }
            let equality = "(= \(leftSorted.term) \(rightTerm))"
            return (
                op == .equal ? equality : "(not \(equality))",
                .bool)
        case .add, .subtract, .multiply:
            guard let leftTerm = translate(left, expected: .int),
                  let rightTerm = translate(right, expected: .int)
            else { return nil }
            let symbol = switch op {
            case .add: "+"
            case .subtract: "-"
            default: "*"
            }
            return ("(\(symbol) \(leftTerm) \(rightTerm))", .int)
        case .divide, .remainder, .tlaDivide, .tlaRemainder:
            return divisionTerm(
                op: op, left: left, right: right)
        case .power:
            guard case .literal(.int(let exponent)) = right.kind,
                  (1...8).contains(exponent),
                  let base = translate(left, expected: .int)
            else { return nil }
            var term = base
            for _ in 1..<exponent {
                term = "(* \(term) \(base))"
            }
            return (term, .int)
        case .membership, .notMembership:
            guard let predicate = membershipTerm(
                element: left, domain: right)
            else { return nil }
            return (
                op == .membership
                    ? predicate : "(not \(predicate))",
                .bool)
        default:
            return nil
        }
    }

    /// Division/remainder. TLA+ floors, which is SMT
    /// `div`/`mod` directly for any divisor term (both
    /// leave a zero divisor unspecified, so an `unsat`
    /// holds for every value it could take). Swift
    /// truncates and translates only with a nonzero
    /// literal divisor: the floor quotient adjusted when
    /// the signs differ and the remainder is nonzero.
    mutating func divisionTerm(
        op: BinaryOperator, left: Expr, right: Expr
    ) -> (term: String, sort: SMTSort)? {
        if op == .tlaDivide || op == .tlaRemainder {
            guard let dividend = translate(
                    left, expected: .int),
                  let divisor = translate(
                    right, expected: .int)
            else { return nil }
            let symbol = op == .tlaDivide ? "div" : "mod"
            return (
                "(\(symbol) \(dividend) \(divisor))", .int)
        }
        guard case .literal(.int(let divisor)) = right.kind,
              divisor != 0,
              let dividend = translate(left, expected: .int)
        else { return nil }
        let divisorTerm = divisor < 0
            ? "(- \(-divisor))" : "\(divisor)"
        let floorQuotient = "(div \(dividend) \(divisorTerm))"
        let floorRemainder = "(mod \(dividend) \(divisorTerm))"
        switch op {
        case .tlaDivide:
            return (floorQuotient, .int)
        case .tlaRemainder:
            return (floorRemainder, .int)
        case .divide, .remainder:
            let adjust = "(ite (and (not (= \(floorRemainder) 0)) "
                + "(not (= (>= \(dividend) 0) "
                + "\(divisor >= 0 ? "true" : "false")))) 1 0)"
            let truncQuotient = "(+ \(floorQuotient) \(adjust))"
            if op == .divide {
                return (truncQuotient, .int)
            }
            return (
                "(- \(dividend) (* \(truncQuotient) "
                    + "\(divisorTerm)))",
                .int)
        default:
            return nil
        }
    }

    /// `element \in domain` for the domains with an exact
    /// SMT reading: Int, Nat, BOOLEAN, ranges, and finite
    /// literal sets of integers/Bools.
    mutating func membershipTerm(
        element: Expr, domain: Expr
    ) -> String? {
        switch domain.kind {
        case .identifier("Int"):
            return translate(element, expected: .int)
                .map { _ in "true" }
        case .identifier("Nat"):
            guard let term = translate(element, expected: .int)
            else { return nil }
            return "(>= \(term) 0)"
        case .identifier("BOOLEAN"):
            return translate(element, expected: .bool)
                .map { _ in "true" }
        case .binary(.range, let low, let high):
            guard let elementTerm = translate(
                element, expected: .int),
                  let lowTerm = translate(low, expected: .int),
                  let highTerm = translate(high, expected: .int)
            else { return nil }
            return "(and (>= \(elementTerm) \(lowTerm)) "
                + "(<= \(elementTerm) \(highTerm)))"
        case .setLiteral(let elements):
            guard let elementSorted = translateSorted(
                element, expected: nil)
            else { return nil }
            var equalities: [String] = []
            for candidate in elements {
                guard let term = translate(
                    candidate, expected: elementSorted.sort)
                else { return nil }
                equalities.append(
                    "(= \(elementSorted.term) \(term))")
            }
            if equalities.isEmpty { return "false" }
            if equalities.count == 1 { return equalities[0] }
            return "(or \(equalities.joined(separator: " ")))"
        default:
            // A named finite set of integers/Bools (a
            // constant) expands like a literal.
            if case .identifier(let name) = domain.kind,
               let constant = model.constantValues[name],
               case .set(let elements) = constant,
               elements.allSatisfy({
                   if case .int = $0 { return true }
                   if case .bool = $0 { return true }
                   return false
               }) {
                let literal = Expr(
                    .setLiteral(elements.map {
                        Expr(.literal($0), line: domain.line)
                    }),
                    line: domain.line)
                return membershipTerm(
                    element: element, domain: literal)
            }
            return nil
        }
    }

    /// `balances[.alice]`: an integer dictionary entry as
    /// its own variable, keyed for witness reconstruction.
    mutating func dictionaryEntry(
        base: Expr, key: Expr
    ) -> (term: String, sort: SMTSort)? {
        let after: Bool
        let baseName: String
        switch base.kind {
        case .identifier(let name):
            baseName = name
            after = false
        case .prime(let inner):
            guard case .identifier(let name) = inner.kind
            else { return nil }
            baseName = name
            after = true
        case .dictionaryLiteral(let entries):
            // A literal dictionary read at a literal key.
            guard case .literal(let keyValue) = key.kind,
                  let entry = entries.first(where: {
                      if case .literal(let entryKey) = $0.key.kind {
                          return entryKey == keyValue
                      }
                      if case .memberAccess(_, let caseName)
                          = $0.key.kind,
                         case .enumeration(_, let keyCase, _) = keyValue {
                          return caseName == keyCase
                      }
                      return false
                  })
            else { return nil }
            return translateSorted(entry.value, expected: .int)
        default:
            return nil
        }
        guard case .dictionary(_, .int, _) =
            model.variableTypes[baseName]
        else { return nil }
        let keyValue: Value
        switch key.kind {
        case .literal(let value):
            keyValue = value
        case .memberAccess(let typeName, let caseName):
            // The enum type comes from the dictionary's key
            // type when the access is unqualified.
            if let typeName {
                keyValue = .enumeration(
                    typeName: typeName, caseName: caseName)
            } else if case .dictionary(
                .enumeration(let enumName, _), _, _) =
                model.variableTypes[baseName] {
                keyValue = .enumeration(
                    typeName: enumName, caseName: caseName)
            } else {
                return nil
            }
        default:
            return nil
        }
        let declaredName = "\(baseName)[\(keyValue)]"
            + (after ? "'" : "")
        let origin = SMTOrigin(
            key: proofKeyForSMT(
                stateName: baseName, dictionaryKey: keyValue,
                after: after),
            proofVariable: ProofVariable(
                stateName: baseName, dictionaryKey: keyValue,
                after: after, kind: .integer))
        guard let term = declare(
            declaredName, sort: .int, origin: origin)
        else { return nil }
        return (term, .int)
    }

    /// `queue.count` / `seen.isEmpty`: a nonnegative length
    /// variable (append shifts it exactly).
    mutating func memberTerm(
        base: Expr, name: String
    ) -> (term: String, sort: SMTSort)? {
        guard name == "count" || name == "isEmpty" else {
            return nil
        }
        guard let length = lengthTerm(base) else { return nil }
        if name == "count" {
            return (length, .int)
        }
        return ("(= \(length) 0)", .bool)
    }

    mutating func lengthTerm(_ expression: Expr) -> String? {
        switch expression.kind {
        case .identifier(let name):
            guard model.variables.contains(
                where: { $0.name == name })
            else {
                if let constant = model.constantValues[name] {
                    switch constant {
                    case .array(let elements):
                        return "\(elements.count)"
                    case .set(let elements):
                        return "\(elements.count)"
                    default:
                        return nil
                    }
                }
                return nil
            }
            let kind: ProofVariable.Kind
            switch model.variableTypes[name] {
            case .array, .int, nil:
                kind = .length
            case .set:
                kind = .cardinality
            default:
                return nil
            }
            let declaredName = "len@\(name)"
            let isNew = declaredSorts[declaredName] == nil
            let origin = SMTOrigin(
                key: proofKeyForSMT(
                    stateName: name, after: false, kind: kind),
                proofVariable: ProofVariable(
                    stateName: name, dictionaryKey: nil,
                    after: false, kind: kind))
            guard let term = declare(
                declaredName, sort: .int, origin: origin)
            else { return nil }
            if isNew {
                sideAssertions.append("(>= \(term) 0)")
            }
            return term
        case .prime(let inner):
            guard case .identifier(let name) = inner.kind,
                  model.variables.contains(
                      where: { $0.name == name })
            else { return nil }
            let declaredName = "len@\(name)'"
            let isNew = declaredSorts[declaredName] == nil
            let origin = SMTOrigin(
                key: proofKeyForSMT(
                    stateName: name, after: true, kind: .length),
                proofVariable: ProofVariable(
                    stateName: name, dictionaryKey: nil,
                    after: true, kind: .length))
            guard let term = declare(
                declaredName, sort: .int, origin: origin)
            else { return nil }
            if isNew {
                sideAssertions.append("(>= \(term) 0)")
            }
            return term
        case .append(let base, _):
            guard let length = lengthTerm(base) else {
                return nil
            }
            return "(+ \(length) 1)"
        case .arrayLiteral(let elements),
             .setLiteral(let elements):
            return "\(elements.count)"
        default:
            return nil
        }
    }

    mutating func functionCallTerm(
        name: String, arguments: [CallArgument]
    ) -> (term: String, sort: SMTSort)? {
        guard arguments.count == 1,
              name == "Len" || name == "Cardinality",
              let length = lengthTerm(arguments[0].value)
        else { return nil }
        return (length, .int)
    }

    /// Quantification over Int/Nat/BOOLEAN/ranges (native
    /// SMT quantifiers with the domain as a restriction)
    /// and over finite literal sets (expanded).
    mutating func quantifiedTerm(
        isUniversal: Bool, binders: [TLABinder], body: Expr
    ) -> (term: String, sort: SMTSort)? {
        guard !binders.isEmpty,
              binders.allSatisfy({ $0.tupleNames == nil })
        else { return nil }
        return quantifiedBinders(
            isUniversal: isUniversal,
            binders: ArraySlice(binders), body: body)
    }

    mutating func quantifiedBinders(
        isUniversal: Bool, binders: ArraySlice<TLABinder>,
        body: Expr
    ) -> (term: String, sort: SMTSort)? {
        guard let binder = binders.first else {
            guard let term = translate(body, expected: .bool)
            else { return nil }
            return (term, .bool)
        }
        let rest = binders.dropFirst()
        // Finite literal domain: expand per element.
        if let elements = finiteDomainElements(binder.domain) {
            guard elements.count <= 64 else { return nil }
            var terms: [String] = []
            for element in elements {
                let saved = bound[binder.name]
                bound[binder.name] = element
                let translated = quantifiedBinders(
                    isUniversal: isUniversal, binders: rest,
                    body: body)
                bound[binder.name] = saved
                guard let translated else { return nil }
                terms.append(translated.term)
            }
            if terms.isEmpty {
                return (isUniversal ? "true" : "false", .bool)
            }
            if terms.count == 1 {
                return (terms[0], .bool)
            }
            let symbol = isUniversal ? "and" : "or"
            return (
                "(\(symbol) \(terms.joined(separator: " ")))",
                .bool)
        }
        // Infinite domain: a native quantifier. The binder
        // name must not collide with a declaration.
        let sort: SMTSort
        var restriction: String?
        switch binder.domain.kind {
        case .identifier("Int"):
            sort = .int
        case .identifier("Nat"):
            sort = .int
            restriction = "(>= \(smtSymbol(binder.name)) 0)"
        case .identifier("BOOLEAN"):
            sort = .bool
        case .binary(.range, let low, let high):
            sort = .int
            guard let lowTerm = translate(low, expected: .int),
                  let highTerm = translate(high, expected: .int)
            else { return nil }
            restriction = "(and (>= \(smtSymbol(binder.name)) "
                + "\(lowTerm)) (<= \(smtSymbol(binder.name)) "
                + "\(highTerm)))"
        default:
            return nil
        }
        guard declaredSorts[binder.name] == nil else {
            return nil
        }
        let saved = bound[binder.name]
        bound[binder.name] = (smtSymbol(binder.name), sort)
        let inner = quantifiedBinders(
            isUniversal: isUniversal, binders: rest, body: body)
        bound[binder.name] = saved
        guard let inner else { return nil }
        let quantifiedBody: String
        if let restriction {
            quantifiedBody = isUniversal
                ? "(=> \(restriction) \(inner.term))"
                : "(and \(restriction) \(inner.term))"
        } else {
            quantifiedBody = inner.term
        }
        let quantifier = isUniversal ? "forall" : "exists"
        return (
            "(\(quantifier) ((\(smtSymbol(binder.name)) "
                + "\(sort.smtName))) \(quantifiedBody))",
            .bool)
    }

    /// The elements of a finite literal domain, as terms.
    func finiteDomainElements(
        _ domain: Expr
    ) -> [(term: String, sort: SMTSort)]? {
        let values: [Value]
        switch domain.kind {
        case .setLiteral(let elements):
            var collected: [Value] = []
            for element in elements {
                guard case .literal(let value) = element.kind
                else { return nil }
                collected.append(value)
            }
            values = collected
        case .identifier(let name):
            guard let constant = model.constantValues[name],
                  case .set(let elements) = constant
            else { return nil }
            values = elements
        default:
            return nil
        }
        var terms: [(String, SMTSort)] = []
        for value in values {
            switch value {
            case .int(let intValue):
                terms.append((
                    intValue < 0
                        ? "(- \(-intValue))" : "\(intValue)",
                    .int))
            case .bool(let boolValue):
                terms.append((boolValue ? "true" : "false", .bool))
            default:
                return nil
            }
        }
        return terms
    }
}

/// The proof-variable key spelling shared with the linear
/// fragment (see `Prover.proofKey`).
func proofKeyForSMT(
    stateName: String, dictionaryKey: Value? = nil,
    after: Bool = false, kind: ProofVariable.Kind = .integer,
    elementIndex: Int? = nil
) -> String {
    var key = stateName
    if let dictionaryKey {
        key += "\u{1}\(dictionaryKey)"
    }
    switch kind {
    case .integer: break
    case .length: key += "\u{3}len"
    case .cardinality: key += "\u{3}card"
    case .elementSum: key += "\u{3}sum"
    case .element:
        key += "\u{3}elem\(elementIndex ?? 0)"
    case .abstract: key += "\u{3}abs"
    }
    if after { key += "\u{2}" }
    return key
}
