import Foundation
import TLASwift

#if canImport(Glibc)
import Glibc
#elseif canImport(Darwin)
import Darwin
#endif

let usage = """
usage: tla [--format human|json] [--max-states N] [-checkDeadlock]
           [--watch] [TLC flags] <file.swift...|file.tla|file.cfg>
       tla lint [--format human|json] [-config FILE] [--watch]
                <file.swift...|file.tla|file.cfg>
       tla prove [--format human|json] [-config FILE] [--watch]
                 [--invariant NAME] [--lemma NAME] [--variant EXPR]
                 [--via EXPR] [--smt[=PATH]] [--smt-timeout SECONDS]
                 [--isabelle[=PATH]] [--zenon[=PATH]]
                 <file.swift...|file.tla|file.cfg>
       tla tlapm [--format human|json] [-config FILE] [--watch]
                 [--variant EXPR] [--via EXPR]
                 [--smt[=PATH]] [--smt-timeout SECONDS]
                 [--isabelle[=PATH]] [--zenon[=PATH]]
                 <file.tla|file.cfg>

Transpiles a Swift model to TLA+ and model checks its invariants and
temporal properties (doc-comment tags such as /// @eventually).
Several .swift files merge into one model, as swiftc merges them:
types, helpers, and constants resolve across files in any order,
and the module name comes from the first file. An import of a
known system module (Foundation, SwiftUI, ...) is accepted and
ignored; any other import is an error, since tla-swift does not
load modules -- pass the model's files together instead.
A .tla file is checked directly, reading the .cfg beside it
(Counter.tla reads Counter.cfg) when one exists, and loading
sibling .tla modules named by EXTENDS or INSTANCE. Config
discovery, as in TLC / tla-ts: -config wins over the sibling
.cfg, the run prints which config it read (the JSON output
carries it as the config field), and a .cfg or extensionless
input names its model (Counter.cfg checks Counter.tla, or
Counter.swift when no .tla sibling exists; Counter checks
Counter.tla / Counter.swift). A .cfg beside (or given for) a
Swift model applies to the generated module: the cfg's
SPECIFICATION / INVARIANT / PROPERTY / CONSTANTS govern the
check, lint, or proof of the generated TLA+ instead of the
doc-comment tags, so a liveness PROPERTY there sees the
generated Spec, which carries no fairness.

options:
  --format FORMAT  human (default) or json: one JSON object on
                   stdout and nothing else, carrying the
                   command, status, exitCode, and the
                   structured detail (verdict, explored
                   states, counterexample trace, lint
                   diagnostics, proof obligations, or the
                   diagnostic error). --json is the same as
                   --format json
  --max-states N   explore at most N distinct states (default 10000)
  -checkDeadlock   also report a state where no action can run
                   (off by default, as in tla-ts: a model that is
                   meant to terminate relies on that)
  -deadlock        do not check deadlock (TLC's flag, overriding
                   the .cfg)
  -config FILE     read this .cfg instead of the sibling one
  --watch          rerun on change: poll the model, its
                   .cfg, and sibling .tla/.cfg/.swift
                   modules, and rerun the command when
                   one changes (Ctrl-C stops; the exit
                   code is the watcher's, each run prints
                   its own outcome; with --format json
                   each run is one JSON object per line
                   and watch banners go to stderr)
  --watch-interval SECONDS
                   watch poll interval (default 0.5)
  -continue        keep searching after a violation (the first is
                   still the reported outcome)
  -dfid N          depth-first iterative deepening to level N
  -simulate [num=N,stats=basic|full,sched=rl]
  -generate [num=N,...]
                   random traces instead of exhaustive search
  -depth N         simulation trace depth (-1 is unbounded)
  -seed N          simulation seed (deterministic)
  -Dkey=value      system property, read as TLCGet("-Dkey")
  -workers N       expand each BFS level on up to N threads
                   (default 1; the verdict and trace are
                   identical for any N, and models that read
                   TLC registers or Trace stay serial)
  -coverage N, -invlevel N, -view, -difftrace, -terse,
  -nowarning, -tool, -fp N, -lncheck MODE, -metadir DIR,
  -noGenerateSpecTE
                   accepted for TLC compatibility; display
                   choices do not change the verdict
  -h, --help       show this help

exit codes (every command; --format json carries the same
code in its exitCode field):
  0  check: no violation (state space exhausted, or none
     within the bound; a temporal property left undecided
     by the bound also exits 0 and says so).
     lint: no warnings. prove/tlapm: proved (every
     obligation discharged)
  1  check: an invariant or temporal property is violated,
     a deadlock is reached (with -checkDeadlock), the
     model crashes (a trap such as an out-of-bounds
     subscript), or a postcondition fails; a trace is
     printed. lint: at least one warning was printed.
     prove/tlapm: refuted by a counterexample
  2  usage, file, parse, or semantic error (every command)
  3  prove: undecided (outside the fragment, or a temporal
     property unproven). tlapm: some obligation unproven,
     including a module with no theorems

prove --smt enables an external SMT solver (z3/cvc5, discovered
from $TLA_SMT_SOLVER or PATH, or --smt=PATH) as the fallback for
obligations the linear fragment cannot decide (nonlinear
arithmetic, quantification over infinite domains); unsat proves,
a sat model refutes only after exact verification, and
unknown/timeout/no solver stays undecided. A BY SMTT step in a
.tla proof requests the backend even without --smt. Likewise
BY Isabelle / BY Isa("blast") / BY Zenon steps request those
external backends (discovered from $TLA_ISABELLE / $TLA_ZENON
or PATH, or --isabelle=PATH / --zenon=PATH): the obligation is
translated to an Isabelle/HOL theory or a TPTP problem, only
the backend's success response proves, and failure, absence,
timeout, or an untranslatable goal stays unproven. Likewise
BY LS4 / BY PTL steps request the LS4 propositional temporal
logic backend (discovered from $TLA_LS4 or PATH, or
--ls4=PATH): the negated temporal obligation is translated
to LS4's TRP clause form over atoms for the state
predicates, and only its UNSAT response proves; SAT,
absence, timeout, or an untranslatable goal stays
unproven. A bare BY LS4 asks that backend alone; beside
cited facts, and for BY PTL, the built-in prover remains
the fallback.

prove discharges the induction obligations Init => Inv and
Inv /\\ Next => Inv' for the invariants (their conjunction is
the induction hypothesis; --invariant selects a subset and
--lemma conjoins a Bool computed property as strengthening),
searching for a counterexample step over every state satisfying
the invariant, reachable or not. It is exact for the linear
integer fragment and reports undecided (exit 3) outside it,
never a guessed proof. On a .tla module with THEOREM/PROOF
declarations, prove instead decomposes each proof into
obligations (Spec => []Inv by induction, state-predicate
steps by the linear fragment, Spec => P ~> Q and kin by
temporal proof obligations) and reports each as proved,
refuted (exit 1), or unproven (exit 3; OMITTED included).
Temporal properties (@leadsTo / @eventually /
@alwaysEventually / @eventuallyAlways, or .cfg PROPERTYs)
are proved by WF1/SF1/variant obligations under the
fairness tags, chained through intermediate predicates;
--variant EXPR (or an @variant tag beside the temporal
tag) supplies the ranking tried before the automatic
candidates, and --via EXPR (repeatable, or @via tags)
names intermediate predicates for the chain, in order,
tried before the automatic candidates. Both flags also
apply to THEOREM temporal obligations, overriding any
\\* @variant / \\* @via annotations above the theorem or
a proof step; a structured proof may instead stage
through intermediate Spec => P ~> R steps closed by QED.
What the obligations cannot discharge is
unproven unless the finite checker refutes it or
exhausts the graph.

tlapm is the TLAPM entry point: it decomposes the
THEOREM/PROOF declarations of one .tla module into
obligations and discharges what the built-in prover
can (induction, the linear fragment, WF1/SF1/variant
temporal rules, the SMT backend when requested by
--smt or a BY SMTT step, and the Isabelle/Zenon/LS4
backends when a BY step names them; BY PTL names the
LS4 backend, as in TLAPM, and keeps the built-in
temporal rules as a fallback). BY ONLY / USE
ONLY restrict an obligation to the cited facts and
definitions, as in TLAPM. Exit 0 when every obligation
is proved, 1 when one is refuted, 3 when some stay
unproven (including a module with no theorems: nothing
was discharged), 2 on a usage or parse error.

lint statically reports model smells decidable without exploring
the state space: nothing checked (no invariant or property),
liveness without fairness, unused variables / constants /
helpers / parameters, a variable no action assigns, an action
that only stutters or can never be enabled, very wide parameter
bounds, duplicate action paths, a literally true invariant.
"""

/// Whether `--format json` (or `--json`) was given, and
/// the command it belongs to. Detected by an early scan
/// so that even a usage error after the flag is reported
/// as one JSON object; the flag itself is validated
/// again during each command's own parsing.
let jsonOutput: Bool = {
    let arguments = CommandLine.arguments
    var json = false
    for (index, argument) in arguments.enumerated() {
        if argument == "--json" {
            json = true
        } else if argument.hasPrefix("--format=") {
            json = argument == "--format=json"
        } else if argument == "--format",
                  index + 1 < arguments.count {
            json = arguments[index + 1] == "json"
        }
    }
    return json
}()

let currentCommand: String = {
    switch CommandLine.arguments.dropFirst().first {
    case "lint": return "lint"
    case "prove": return "prove"
    case "tlapm": return "tlapm"
    default: return "check"
    }
}()

func fail(_ message: String, code: String = "usage") -> Never {
    if jsonOutput {
        print(renderMessageErrorJSON(
            message, command: currentCommand, code: code).text)
        exit(2)
    }
    FileHandle.standardError.write(Data("error: \(message)\n".utf8))
    exit(2)
}

/// Validates a `--format` value; json mode itself was
/// detected by the early scan above.
func validateFormat(_ value: String) {
    guard value == "human" || value == "json" else {
        fail("--format requires human or json, got '\(value)'")
    }
}

/// Sibling `.tla` / `.cfg` / `.swift` files beside a model,
/// keyed by file name (and, for `.tla`, also by module name):
/// the `@refines` contracts and EXTENDS / INSTANCE modules a
/// check or lint may need to load.
func siblingFiles(beside path: String) -> [String: String] {
    let name = (path as NSString).lastPathComponent
    let directory = (path as NSString).deletingLastPathComponent
    let siblings = (try? FileManager.default.contentsOfDirectory(
        atPath: directory.isEmpty ? "." : directory)) ?? []
    var files: [String: String] = [:]
    for sibling in siblings
    where sibling != name
        && (sibling.hasSuffix(".tla") || sibling.hasSuffix(".cfg")
            || sibling.hasSuffix(".swift")) {
        let siblingPath = directory.isEmpty
            ? sibling : "\(directory)/\(sibling)"
        if let text = try? String(
            contentsOfFile: siblingPath, encoding: .utf8) {
            if sibling.hasSuffix(".tla") {
                files[String(sibling.dropLast(".tla".count))] = text
            }
            files[sibling] = text
        }
    }
    return files
}

/// Prints an error with its source snippet and caret
/// (see `TLAError.rendered(sources:)`), then exits.
/// The files are re-read for the snippet; an error that
/// names no file and cannot be placed in one keeps the
/// first path as its prefix, as before.
func failDiagnostic(_ error: TLAError, paths: [String]) -> Never {
    // A config error's line is the .cfg's own; rendering
    // it against the model files would point the snippet
    // at the wrong file, so it keeps its plain form.
    if error.code == "config" {
        if jsonOutput {
            print(renderErrorJSON(
                error, command: currentCommand,
                rendered: error.description).text)
            exit(2)
        }
        fail(error.description)
    }
    let rendered = error.rendered(sources: swiftSources(paths))
    if jsonOutput {
        print(renderErrorJSON(
            error, command: currentCommand,
            rendered: rendered).text)
        exit(2)
    }
    if rendered == error.description,
       !rendered.hasPrefix(paths[0]) {
        fail("\(paths[0]): \(rendered)")
    }
    fail(rendered)
}

/// The Swift files of a multi-file model as `SourceFile`s,
/// named by the path as given so errors name that path.
func swiftSources(_ paths: [String]) -> [SourceFile] {
    paths.map { path in
        do {
            return SourceFile(
                name: path,
                source: try String(
                    contentsOfFile: path, encoding: .utf8))
        } catch {
            fail(
                "cannot read \(path): "
                    + "\(error.localizedDescription)",
                code: "file")
        }
    }
}

/// Sibling files beside any of the model's files (the
/// `@refines` contracts), first file winning a name clash.
func siblingFiles(besideAny paths: [String]) -> [String: String] {
    var files: [String: String] = [:]
    for path in paths {
        for (name, text) in siblingFiles(beside: path)
        where files[name] == nil {
            files[name] = text
        }
    }
    return files
}


/// Whether a path exists, for config discovery.
func pathExists(_ path: String) -> Bool {
    FileManager.default.fileExists(atPath: path)
}

/// The config a run reads: `-config` wins, then a
/// `.cfg` given as the input, then the sibling `.cfg`
/// beside the model. Printed in human output and
/// carried in JSON, so discovery is never silent.
func configDiscovery(
    modelPath: String,
    explicitPath: String?,
    impliedPath: String?
) -> ConfigDiscovery {
    discoverConfig(
        modelPath: modelPath,
        explicitPath: explicitPath ?? impliedPath,
        fileExists: pathExists)
}

/// Reads the discovered config, if any.
func readConfig(_ discovery: ConfigDiscovery) throws -> String? {
    guard let path = discovery.path else { return nil }
    return try String(contentsOfFile: path, encoding: .utf8)
}

/// The human line naming the config a run read.
func configLine(
    command: String, modelPath: String,
    discovery: ConfigDiscovery
) -> String {
    let model = (modelPath as NSString).lastPathComponent
    guard let path = discovery.path else {
        return "\(command) \(model) (no .cfg; invariants "
            + "and properties inferred)"
    }
    let name = (path as NSString).lastPathComponent
    let origin = discovery.source == .explicit
        ? "explicit" : "discovered beside the model"
    return "\(command) \(model) with \(name) (\(origin))"
}

// Watch mode: poll the model, its config, and sibling
// modules, rerunning the command as a child process
// (the same arguments minus the watch flags) whenever
// a snapshot changes. The child prints its own
// outcome and exit code; the watcher runs until
// Ctrl-C. Banners go to stderr in JSON mode so stdout
// stays one JSON object per run (JSON Lines).
if CommandLine.arguments.contains("--watch"),
   !CommandLine.arguments.contains("-h"),
   !CommandLine.arguments.contains("--help") {
    let rawArguments = Array(CommandLine.arguments.dropFirst())
    var watchInterval = 0.5
    for (index, argument) in rawArguments.enumerated() {
        let value: String?
        if argument == "--watch-interval",
           index + 1 < rawArguments.count {
            value = rawArguments[index + 1]
        } else if argument.hasPrefix("--watch-interval=") {
            value = String(
                argument.dropFirst("--watch-interval=".count))
        } else {
            value = nil
        }
        if let value {
            guard let seconds = Double(value), seconds > 0 else {
                fail("--watch-interval requires a positive "
                    + "number, got '\(value)'")
            }
            watchInterval = seconds
        }
    }
    if rawArguments.last == "--watch-interval" {
        fail("--watch-interval requires a value")
    }
    // Watched paths: the inputs and -config value named
    // on the command line, plus sibling modules beside
    // each input (recomputed per poll, so a sibling
    // appearing is itself a change).
    func watchedPaths() -> [String] {
        var paths: [String] = []
        var previous: String?
        for argument in rawArguments {
            if previous == "-config" {
                paths.append(argument)
            } else if argument.hasSuffix(".tla")
                || argument.hasSuffix(".swift")
                || argument.hasSuffix(".cfg")
                || resolveModelPath(
                    argument, fileExists: pathExists) != nil
                    && !argument.hasPrefix("-")
                    && argument != currentCommand {
                paths.append(argument)
                if let resolved = resolveModelPath(
                    argument, fileExists: pathExists) {
                    paths.append(resolved)
                    let directory = (resolved as NSString)
                        .deletingLastPathComponent
                    let siblings = (try? FileManager.default
                        .contentsOfDirectory(
                            atPath: directory.isEmpty
                                ? "." : directory)) ?? []
                    for sibling in siblings
                    where sibling.hasSuffix(".tla")
                        || sibling.hasSuffix(".cfg")
                        || sibling.hasSuffix(".swift") {
                        paths.append(directory.isEmpty
                            ? sibling
                            : "\(directory)/\(sibling)")
                    }
                }
            }
            previous = argument
        }
        return Array(Set(paths)).sorted()
    }
    func snapshot() -> WatchSnapshot {
        watchSnapshot(paths: watchedPaths()) { path in
            try? String(contentsOfFile: path, encoding: .utf8)
        }
    }
    func banner(_ message: String) {
        if jsonOutput {
            FileHandle.standardError.write(
                Data("[watch] \(message)\n".utf8))
        } else {
            print("[watch] \(message)")
        }
    }
    let childArguments = watchChildArguments(rawArguments)
    let executable = Bundle.main.executableURL
        ?? URL(fileURLWithPath: CommandLine.arguments[0])
    banner("watching \(watchedPaths().count) files; "
        + "press Ctrl-C to stop")
    var lastSnapshot = snapshot()
    while true {
        let process = Process()
        process.executableURL = executable
        process.arguments = childArguments
        do {
            try process.run()
        } catch {
            fail(
                "cannot rerun for watch: "
                    + "\(error.localizedDescription)",
                code: "file")
        }
        process.waitUntilExit()
        banner("exit \(process.terminationStatus); "
            + "waiting for changes")
        while true {
            Thread.sleep(forTimeInterval: watchInterval)
            let current = snapshot()
            let changed = current.changedPaths(
                comparedTo: lastSnapshot)
            if !changed.isEmpty {
                banner("changed: "
                    + changed.map {
                        ($0 as NSString).lastPathComponent
                    }.joined(separator: ", ")
                    + "; rerunning")
                lastSnapshot = current
                break
            }
        }
    }
}

/// Validates a file list: several .swift files, or one
/// .tla file, never a mix. A `.cfg` or extensionless
/// input names its model (see `resolveModelPath`); the
/// `.cfg` it came from is returned as the implied
/// config, which `-config` still overrides.
func validateFileList(
    _ paths: [String], command: String
) -> (paths: [String], impliedConfig: String?) {
    guard !paths.isEmpty else {
        if jsonOutput {
            fail("no input file")
        }
        FileHandle.standardError.write(Data("\(usage)\n".utf8))
        exit(2)
    }
    var resolved: [String] = []
    var impliedConfig: String?
    for path in paths {
        guard let model = resolveModelPath(
            path, fileExists: pathExists) else {
            if path.hasSuffix(".cfg") {
                fail(
                    "no model beside "
                        + "\((path as NSString).lastPathComponent): "
                        + "expected a sibling .tla or .swift file",
                    code: "file")
            }
            fail("expected a .swift model, a .tla module, "
                + "or a .cfg naming one, got "
                + "\((path as NSString).lastPathComponent)")
        }
        if path.hasSuffix(".cfg") {
            impliedConfig = path
        }
        resolved.append(model)
    }
    let tlaFiles = resolved.filter { $0.hasSuffix(".tla") }
    if !tlaFiles.isEmpty, resolved.count > 1 {
        fail("\(command) takes several .swift files as one "
            + "model, or one .tla file; do not mix them")
    }
    return (resolved, impliedConfig)
}

// `tla lint [-config FILE] <file>`: static model smells,
// exit 1 when any warning is printed, 0 when clean, 2 on error.
if CommandLine.arguments.dropFirst().first == "lint" {
    var lintArguments = Array(CommandLine.arguments.dropFirst(2))
    var lintConfigPath: String?
    var lintFilePaths: [String] = []
    while !lintArguments.isEmpty {
        let argument = lintArguments.removeFirst()
        switch argument {
        case "-h", "--help":
            print(usage)
            exit(0)
        case "-config":
            guard let value = lintArguments.first else {
                fail("-config requires a value")
            }
            lintArguments.removeFirst()
            lintConfigPath = value
        case "--format":
            guard let value = lintArguments.first else {
                fail("--format requires a value")
            }
            lintArguments.removeFirst()
            validateFormat(value)
        case "--json":
            break
        default:
            if argument.hasPrefix("--format=") {
                validateFormat(
                    String(argument.dropFirst("--format=".count)))
            } else if argument.hasPrefix("-") {
                if !jsonOutput {
                    FileHandle.standardError.write(
                        Data("\(usage)\n".utf8))
                }
                fail("unknown lint option '\(argument)'")
            } else {
                lintFilePaths.append(argument)
            }
        }
    }
    let lintValidated = validateFileList(
        lintFilePaths, command: "lint")
    lintFilePaths = lintValidated.paths
    let lintFilePath = lintFilePaths[0]
    let lintDiscovery = configDiscovery(
        modelPath: lintFilePath,
        explicitPath: lintConfigPath,
        impliedPath: lintValidated.impliedConfig)
    let lintSource = swiftSources([lintFilePath])[0].source
    let diagnostics: [LintDiagnostic]
    do {
        let config = try readConfig(lintDiscovery)
        if lintFilePath.hasSuffix(".tla") {
            diagnostics = try lintTLA(
                source: lintSource, config: config,
                modules: siblingFiles(beside: lintFilePath))
        } else if config != nil {
            // A .cfg for a Swift model governs the
            // generated module (see the usage text).
            let generated = try compile(
                sources: swiftSources(lintFilePaths),
                moduleName: moduleName(
                    fromFileName:
                        (lintFilePath as NSString).lastPathComponent),
                files: siblingFiles(besideAny: lintFilePaths))
            diagnostics = try lintTLA(
                source: generated, config: config,
                modules: siblingFiles(besideAny: lintFilePaths))
        } else {
            diagnostics = try lint(
                sources: swiftSources(lintFilePaths),
                moduleName: moduleName(
                    fromFileName:
                        (lintFilePath as NSString).lastPathComponent),
                files: siblingFiles(besideAny: lintFilePaths))
        }
    } catch let error as TLAError {
        failDiagnostic(error, paths: lintFilePaths)
    } catch {
        fail("\(lintFilePath): \(error)")
    }
    if jsonOutput {
        let rendered = renderLintDiagnosticsJSON(
            diagnostics, defaultFile: lintFilePath,
            config: lintDiscovery)
        print(rendered.text)
        exit(rendered.exitCode)
    }
    if lintDiscovery.path != nil {
        print(configLine(
            command: "Linting", modelPath: lintFilePath,
            discovery: lintDiscovery))
    }
    if diagnostics.isEmpty {
        print("\(lintFilePaths.joined(separator: " ")): "
            + "no lint warnings")
        exit(0)
    }
    for diagnostic in diagnostics {
        let file = diagnostic.file ?? lintFilePath
        let location = diagnostic.line.map {
            "\(file):\($0)"
        } ?? file
        print("\(location): warning: [\(diagnostic.rule)] "
            + diagnostic.message)
    }
    exit(1)
}


// `tla prove [-config FILE] [--invariant NAME] [--lemma NAME]
// <file>`: inductive invariant proving. Exit 0 proved, 1
// refuted with a counterexample step, 3 undecided, 2 error.
// `tla tlapm <file.tla>` is the same obligation engine
// restricted to a module's THEOREM/PROOF declarations.
let proveCommand = CommandLine.arguments.dropFirst().first
if proveCommand == "prove" || proveCommand == "tlapm" {
    let isTLAPM = proveCommand == "tlapm"
    var proveArguments = Array(CommandLine.arguments.dropFirst(2))
    var proveConfigPath: String?
    var proveFilePaths: [String] = []
    var proveInvariants: [String] = []
    var proveLemmas: [String] = []
    var proveVariant: String?
    var proveVia: [String] = []
    var proveSMT: SMTBackendOptions?
    var proveIsabelle: IsabelleBackendOptions?
    var proveZenon: ZenonBackendOptions?
    var proveLS4: LS4BackendOptions?
    while !proveArguments.isEmpty {
        let argument = proveArguments.removeFirst()
        func nextProveValue(_ flag: String) -> String {
            guard let value = proveArguments.first else {
                fail("\(flag) requires a value")
            }
            proveArguments.removeFirst()
            return value
        }
        switch argument {
        case "-h", "--help":
            print(usage)
            exit(0)
        case "-config":
            proveConfigPath = nextProveValue("-config")
        case "--invariant":
            proveInvariants.append(nextProveValue("--invariant"))
        case "--lemma":
            proveLemmas.append(nextProveValue("--lemma"))
        case "--format":
            validateFormat(nextProveValue("--format"))
        case "--json":
            break
        case "--variant":
            proveVariant = nextProveValue("--variant")
        case "--via":
            proveVia.append(nextProveValue("--via"))
        case "--smt":
            proveSMT = proveSMT ?? SMTBackendOptions()
        case "--isabelle":
            proveIsabelle = proveIsabelle
                ?? IsabelleBackendOptions()
        case "--zenon":
            proveZenon = proveZenon ?? ZenonBackendOptions()
        case "--ls4":
            proveLS4 = proveLS4 ?? LS4BackendOptions()
        case "--ls4-timeout":
            let value = nextProveValue("--ls4-timeout")
            guard let seconds = Double(value), seconds > 0 else {
                fail("--ls4-timeout requires a positive number, "
                    + "got '\(value)'")
            }
            proveLS4 = LS4BackendOptions(
                executablePath: proveLS4?.executablePath,
                timeoutSeconds: seconds)
        case "--smt-timeout":
            let value = nextProveValue("--smt-timeout")
            guard let seconds = Double(value), seconds > 0 else {
                fail("--smt-timeout requires a positive number, "
                    + "got '\(value)'")
            }
            proveSMT = SMTBackendOptions(
                executablePath: proveSMT?.executablePath,
                timeoutSeconds: seconds)
        default:
            if argument.hasPrefix("--format=") {
                validateFormat(
                    String(argument.dropFirst("--format=".count)))
            } else if argument.hasPrefix("--invariant=") {
                proveInvariants.append(
                    String(argument.dropFirst("--invariant=".count)))
            } else if argument.hasPrefix("--lemma=") {
                proveLemmas.append(
                    String(argument.dropFirst("--lemma=".count)))
            } else if argument.hasPrefix("--variant=") {
                proveVariant = String(
                    argument.dropFirst("--variant=".count))
            } else if argument.hasPrefix("--via=") {
                proveVia.append(
                    String(argument.dropFirst("--via=".count)))
            } else if argument.hasPrefix("--smt=") {
                proveSMT = SMTBackendOptions(
                    executablePath: String(
                        argument.dropFirst("--smt=".count)),
                    timeoutSeconds:
                        proveSMT?.timeoutSeconds ?? 10)
            } else if argument.hasPrefix("--isabelle=") {
                proveIsabelle = IsabelleBackendOptions(
                    executablePath: String(
                        argument.dropFirst(
                            "--isabelle=".count)),
                    timeoutSeconds:
                        proveIsabelle?.timeoutSeconds ?? 60)
            } else if argument.hasPrefix("--zenon=") {
                proveZenon = ZenonBackendOptions(
                    executablePath: String(
                        argument.dropFirst("--zenon=".count)),
                    timeoutSeconds:
                        proveZenon?.timeoutSeconds ?? 10)
            } else if argument.hasPrefix("--ls4=") {
                proveLS4 = LS4BackendOptions(
                    executablePath: String(
                        argument.dropFirst("--ls4=".count)),
                    timeoutSeconds:
                        proveLS4?.timeoutSeconds ?? 10)
            } else if argument.hasPrefix("-") {
                if !jsonOutput {
                    FileHandle.standardError.write(
                        Data("\(usage)\n".utf8))
                }
                fail("unknown \(proveCommand ?? "prove") "
                    + "option '\(argument)'")
            } else {
                proveFilePaths.append(argument)
            }
        }
    }
    let proveValidated = validateFileList(
        proveFilePaths, command: proveCommand ?? "prove")
    proveFilePaths = proveValidated.paths
    let proveFilePath = proveFilePaths[0]
    let proveDiscovery = configDiscovery(
        modelPath: proveFilePath,
        explicitPath: proveConfigPath,
        impliedPath: proveValidated.impliedConfig)
    if !jsonOutput, proveDiscovery.path != nil {
        print(configLine(
            command: "Proving", modelPath: proveFilePath,
            discovery: proveDiscovery))
    }
    if isTLAPM {
        guard proveFilePath.hasSuffix(".tla") else {
            fail("tlapm takes one .tla module, got "
                + "\((proveFilePath as NSString).lastPathComponent)")
        }
        guard proveInvariants.isEmpty,
              proveLemmas.isEmpty else {
            fail("tlapm does not take --invariant/--lemma; "
                + "it discharges the module's "
                + "THEOREM/PROOF obligations")
        }
    }
    let proveSource = swiftSources([proveFilePath])[0].source
    let attempt: ProofAttempt
    var temporalResults: [TemporalProofResult] = []
    do {
        if proveFilePath.hasSuffix(".tla") {
            let config = try readConfig(proveDiscovery)
            // A module with THEOREM/PROOF declarations:
            // decompose each proof into obligations and
            // discharge what the prover can. Exit 0 when
            // every obligation is proved, 1 when one is
            // refuted, 3 when some stay unproven (OMITTED
            // included -- never counted as proved).
            if proveInvariants.isEmpty, proveLemmas.isEmpty {
                let theorems = try proveTheoremsTLA(
                    source: proveSource, config: config,
                    modules: siblingFiles(beside: proveFilePath),
                    variant: proveVariant,
                    via: proveVia,
                    smt: proveSMT,
                    isabelle: proveIsabelle,
                    zenon: proveZenon,
                    ls4: proveLS4)
                if !theorems.isEmpty {
                    if jsonOutput {
                        let rendered = renderTheoremProofsJSON(
                            theorems,
                            command: isTLAPM ? "tlapm" : "prove",
                            config: proveDiscovery)
                        print(rendered.text)
                        exit(rendered.exitCode)
                    }
                    var exitCode: Int32 = 0
                    for theorem in theorems {
                        print("Prove: \(theorem.kind) "
                            + "\(theorem.name) (line "
                            + "\(theorem.line)): "
                            + "\(theorem.obligations.count) "
                            + "obligations")
                        for obligation in theorem.obligations {
                            switch obligation.status {
                            case .proved:
                                print("  \(obligation.name): proved")
                            case .unproven(let reason):
                                print("  \(obligation.name): "
                                    + "unproven: \(reason)")
                                if exitCode == 0 { exitCode = 3 }
                            case .refuted(let counterexample):
                                print("  \(obligation.name): "
                                    + "refuted: invariant "
                                    + "\"\(counterexample.invariant)\" "
                                    + "breaks")
                                exitCode = 1
                            case .refutedState(let state):
                                let rendered = state.map {
                                    "\($0.name) = \($0.value)"
                                }.joined(separator: ", ")
                                print("  \(obligation.name): "
                                    + "refuted by state "
                                    + "\(rendered)")
                                exitCode = 1
                            }
                        }
                    }
                    exit(exitCode)
                }
            }
            if isTLAPM {
                if jsonOutput {
                    let rendered = renderTheoremProofsJSON(
                        [], command: "tlapm",
                        config: proveDiscovery)
                    print(rendered.text)
                    exit(rendered.exitCode)
                }
                // Reaching here means the module declared
                // no theorems (a non-empty list exits
                // above): nothing was discharged, so this
                // is unproven, not a vacuous success.
                print("Prove: no THEOREM/PROOF "
                    + "obligations in "
                    + "\((proveFilePath as NSString).lastPathComponent); "
                    + "nothing was discharged")
                exit(3)
            }
            attempt = try proveTLAWithSuggestions(
                source: proveSource, config: config,
                invariants: proveInvariants.isEmpty
                    ? nil : proveInvariants,
                lemmas: proveLemmas,
                modules: siblingFiles(beside: proveFilePath),
                smt: proveSMT)
            if proveInvariants.isEmpty {
                temporalResults = try proveTemporalTLA(
                    source: proveSource, config: config,
                    variant: proveVariant,
                    via: proveVia,
                    modules: siblingFiles(beside: proveFilePath),
                    smt: proveSMT)
            }
        } else if let config = try readConfig(proveDiscovery) {
            // A .cfg for a Swift model governs the
            // generated module (see the usage text).
            let generated = try compile(
                sources: swiftSources(proveFilePaths),
                moduleName: moduleName(
                    fromFileName:
                        (proveFilePath as NSString).lastPathComponent),
                files: siblingFiles(besideAny: proveFilePaths))
            attempt = try proveTLAWithSuggestions(
                source: generated, config: config,
                invariants: proveInvariants.isEmpty
                    ? nil : proveInvariants,
                lemmas: proveLemmas,
                modules: siblingFiles(besideAny: proveFilePaths),
                smt: proveSMT)
            if proveInvariants.isEmpty {
                temporalResults = try proveTemporalTLA(
                    source: generated, config: config,
                    variant: proveVariant,
                    via: proveVia,
                    modules: siblingFiles(
                        besideAny: proveFilePaths),
                    smt: proveSMT)
            }
        } else {
            attempt = try proveWithSuggestions(
                sources: swiftSources(proveFilePaths),
                moduleName: moduleName(
                    fromFileName:
                        (proveFilePath as NSString).lastPathComponent),
                invariants: proveInvariants.isEmpty
                    ? nil : proveInvariants,
                lemmas: proveLemmas,
                files: siblingFiles(besideAny: proveFilePaths),
                smt: proveSMT)
            if proveInvariants.isEmpty {
                temporalResults = try proveTemporal(
                    sources: swiftSources(proveFilePaths),
                    moduleName: moduleName(
                        fromFileName: (proveFilePath as NSString)
                            .lastPathComponent),
                    variant: proveVariant,
                    via: proveVia,
                    files: siblingFiles(besideAny: proveFilePaths),
                    smt: proveSMT)
            }
        }
    } catch let error as TLAError {
        failDiagnostic(error, paths: proveFilePaths)
    } catch {
        fail("\(proveFilePath): \(error)")
    }
    if jsonOutput {
        let rendered = renderProofAttemptJSON(
            attempt, temporal: temporalResults,
            config: proveDiscovery)
        print(rendered.text)
        exit(rendered.exitCode)
    }
    func printState(_ state: [VariableValue]) -> String {
        state.isEmpty
            ? "(no state)"
            : state.map { "\($0.name) = \($0.value)" }
                .joined(separator: ", ")
    }
    var proveExitCode: Int32 = 0
    // A model with temporal properties but no invariant:
    // the invariant attempt is vacuous, not undecided.
    let invariantAttemptIsVacuous = !temporalResults.isEmpty
        && proveInvariants.isEmpty
        && attempt.result == .undecided(
            reason: "the model has no invariant to prove",
            obligation: nil)
    switch attempt.result {
    case .proved(let invariants, let obligations):
        print("Prove: \(invariants.joined(separator: ", ")) proved "
            + "by induction (\(obligations) obligations: Init => Inv "
            + "and Inv /\\ Next => Inv' for each action; no state bound)")
    case .refuted(let counterexample):
        switch counterexample.obligation {
        case .initial:
            print("Prove: invariant \"\(counterexample.invariant)\" "
                + "fails in an initial state")
            print("  Init: \(printState(counterexample.before))")
        case .step(let action):
            print("Prove: invariant \"\(counterexample.invariant)\" "
                + "is not inductive; a step breaks it")
            print("  Before: \(printState(counterexample.before))")
            print("  \(action): "
                + printState(counterexample.after ?? []))
            print("  (the before state satisfies the invariant but "
                + "need not be reachable; strengthen the induction "
                + "hypothesis with --lemma, or fix the model)")
            if !attempt.suggestedLemmas.isEmpty {
                let flags = attempt.suggestedLemmas
                    .map { "--lemma \($0)" }
                    .joined(separator: " ")
                print("  Strengthening candidate: \(flags) "
                    + "(conjoining "
                    + (attempt.suggestedLemmas.count == 1
                        ? "it" : "them")
                    + " proves the invariant; rerun with \(flags))")
            }
            if !attempt.synthesizedLemmas.isEmpty {
                let lemmas = attempt.synthesizedLemmas
                    .joined(separator: ", ")
                print("  Synthesized strengthening lemma"
                    + (attempt.synthesizedLemmas.count == 1
                        ? "" : "s")
                    + ": \(lemmas) (not in the model; conjoining "
                    + (attempt.synthesizedLemmas.count == 1
                        ? "it" : "them")
                    + " proves the invariant -- add "
                    + (attempt.synthesizedLemmas.count == 1
                        ? "it" : "them")
                    + " as an invariant or Bool computed "
                    + "property and rerun)")
            }
        }
        proveExitCode = 1
    case .undecided(let reason, let obligation):
        if !invariantAttemptIsVacuous {
            let whereabouts = obligation.map {
                " (obligation: \($0))"
            } ?? ""
            print("Prove: undecided\(whereabouts): \(reason)")
            proveExitCode = 3
        }
    }
    for result in temporalResults {
        switch result.status {
        case .proved(let method):
            print("Prove temporal: \(result.property) proved "
                + "by \(method)")
        case .unproven(let reason):
            print("Prove temporal: \(result.property) "
                + "unproven: \(reason)")
            if proveExitCode == 0 { proveExitCode = 3 }
        case .refuted(let violation):
            print("Prove temporal: \(result.property) "
                + "refuted by a checker lasso "
                + "(\(violation.actions.joined(separator: ", ")))")
            proveExitCode = 1
        }
    }
    exit(proveExitCode)
}

var filePaths: [String] = []
var maxStates = 10_000
var checkDeadlock = false
var configPath: String?
var options = CheckOptions()
var simulationDepth: Int?
var arguments = Array(CommandLine.arguments.dropFirst())

@MainActor func nextValue(_ flag: String) -> String {
    guard let value = arguments.first else {
        fail("\(flag) requires a value")
    }
    arguments.removeFirst()
    return value
}

@MainActor func nextInteger(_ flag: String) -> Int {
    let value = nextValue(flag)
    guard let parsed = Int(value) else {
        fail("\(flag) requires an integer, got '\(value)'")
    }
    return parsed
}

@MainActor func parseSimulation(_ flag: String, generate: Bool) {
    var simulation = CheckOptions.Simulation(
        traces: 1, depth: simulationDepth ?? 100)
    simulation.generate = generate
    // The optional argument is a comma list (num=1,stats=full,...);
    // unknown keys are ignored, as TLC ignores them.
    var sawNum = false
    if let next = arguments.first, !next.hasPrefix("-"),
       next.contains("=") {
        arguments.removeFirst()
        for pair in next.split(separator: ",") {
            let parts = pair.split(separator: "=", maxSplits: 1)
            guard parts.count == 2 else { continue }
            switch parts[0] {
            case "num":
                guard let traces = Int(parts[1]), traces >= 0 else {
                    fail("\(flag) num requires a nonnegative integer")
                }
                simulation.traces = traces
                sawNum = true
            case "file":
                simulation.traceFilePrefix = String(parts[1])
            case "stats":
                simulation.statistics = parts[1] != "off"
            case "sched":
                simulation.reinforcementLearning = parts[1] == "rl"
            default:
                break
            }
        }
    }
    if simulation.traceFilePrefix != nil, !sawNum {
        fail("You need to specify a 'num' argument when using the "
            + "'file' argument, for example: '\"num=5,file=test.txt\"'")
    }
    options.simulation = simulation
}

while !arguments.isEmpty {
    let argument = arguments.removeFirst()
    switch argument {
    case "-h", "--help":
        print(usage)
        exit(0)
    case "-checkDeadlock", "--check-deadlock":
        checkDeadlock = true
        options.deadlockChecking = true
    case "-deadlock":
        checkDeadlock = false
        options.deadlockChecking = false
    case "-continue":
        options.continueAfterViolation = true
    case "-dfid":
        let depth = nextInteger("-dfid")
        guard depth >= 1 else {
            fail("-dfid requires a positive integer, got \(depth)")
        }
        options.depthFirstDepth = depth
    case "-simulate":
        parseSimulation("-simulate", generate: false)
    case "-generate":
        parseSimulation("-generate", generate: true)
    case "-depth":
        simulationDepth = nextInteger("-depth")
        options.simulation?.depth = simulationDepth!
    case "-seed":
        options.seed = nextInteger("-seed")
    case "-config":
        configPath = nextValue("-config")
    case "-coverage":
        options.coverage = nextInteger("-coverage") > 0
    case "-workers":
        let workers = nextInteger("-workers")
        guard workers >= 1 else {
            fail("-workers requires a positive integer, got \(workers)")
        }
        options.workers = workers
    case "-fp", "-aril":
        _ = nextInteger(argument)
    case "-inv":
        options.runtimeInvariants.append(nextValue("-inv"))
    case "-invlevel":
        options.invariantLevel = nextInteger("-invlevel")
    case "-lncheck", "-metadir":
        _ = nextValue(argument)
    case "-tool":
        options.toolMode = true
    case "-view", "-difftrace", "-terse", "-nowarning",
         "-noGenerateSpecTE", "-generateSpecTE":
        break
    case "--format":
        validateFormat(nextValue("--format"))
    case "--json":
        break
    case "--max-states":
        let parsed = nextInteger("--max-states")
        guard parsed > 0 else {
            fail("--max-states requires a positive integer")
        }
        maxStates = parsed
    default:
        if argument.hasPrefix("--format=") {
            validateFormat(
                String(argument.dropFirst("--format=".count)))
        } else if argument.hasPrefix("--max-states=") {
            let value = String(argument.dropFirst("--max-states=".count))
            guard let parsed = Int(value), parsed > 0 else {
                fail("--max-states requires a positive integer")
            }
            maxStates = parsed
        } else if argument.hasPrefix("-D"), argument.count > 2 {
            let body = String(argument.dropFirst(2))
            if let equals = body.firstIndex(of: "=") {
                options.defines[String(body[..<equals])] =
                    String(body[body.index(after: equals)...])
            } else {
                options.defines[body] = ""
            }
        } else if argument.hasPrefix("-") {
            if !jsonOutput {
                FileHandle.standardError.write(
                    Data("\(usage)\n".utf8))
            }
            fail("unknown option '\(argument)'")
        } else {
            filePaths.append(argument)
        }
    }
}

let validated = validateFileList(filePaths, command: "tla")
filePaths = validated.paths
let filePath = filePaths[0]
let discovery = configDiscovery(
    modelPath: filePath,
    explicitPath: configPath,
    impliedPath: validated.impliedConfig)
let source = swiftSources([filePath])[0].source

let fileName = (filePath as NSString).lastPathComponent
let module = moduleName(fromFileName: fileName)

let result: CheckResult
do {
    if filePath.hasSuffix(".tla") {
        let config = try readConfig(discovery)
        if !jsonOutput {
            print(configLine(
                command: "Checking", modelPath: filePath,
                discovery: discovery))
        }
        // Sibling .tla modules, loaded on demand by EXTENDS /
        // INSTANCE name; a generated module's REFINES hint loads
        // its abstract contract (and .cfg) by file name.
        let modules = siblingFiles(beside: filePath)
        result = try checkTLA(
            source: source, config: config,
            maxStates: maxStates, checkDeadlock: checkDeadlock,
            options: options, modules: modules
        )
    } else {
        // Sibling files, for `@refines` abstract contracts (and
        // their .cfg / .tla siblings), keyed by file name.
        let files = siblingFiles(besideAny: filePaths)
        let sources = swiftSources(filePaths)
        let tla = try compile(
            sources: sources, moduleName: module, files: files)
        if !jsonOutput {
            print(tla, terminator: "")
        }
        if let config = try readConfig(discovery) {
            // A .cfg for a Swift model governs the
            // generated module (see the usage text).
            if !jsonOutput {
                print(configLine(
                    command: "Checking", modelPath: filePath,
                    discovery: discovery))
            }
            result = try checkTLA(
                source: tla, config: config,
                maxStates: maxStates,
                checkDeadlock: checkDeadlock,
                options: options, modules: files)
        } else {
            result = try check(
                sources: sources, moduleName: module,
                maxStates: maxStates,
                checkDeadlock: checkDeadlock,
                options: options, files: files
            )
        }
    }
} catch let error as TLAError {
    failDiagnostic(error, paths: filePaths)
} catch {
    fail("\(filePath): \(error)")
}

// `-simulate stats=...` writes the action-statistics graph beside
// the working directory, as TLC does.
if let prefix = options.simulation?.traceFilePrefix {
    for (index, trace) in lastSimulatedTraces().enumerated() {
        let name = "\(prefix)_0_\(index)"
        var text = "---------------- MODULE \(name) -----------------\n"
        for (stateIndex, step) in trace.enumerated() {
            text += "STATE_\(stateIndex + 1) ==\n"
            text += step.state.map { "\($0.name) = \($0.value)" }
                .joined(separator: " /\\ ")
            text += "\n\n"
        }
        text += "==================================================\n"
        try? text.write(toFile: name, atomically: true, encoding: .utf8)
    }
}
if options.simulation?.statistics == true {
    let base = String(fileName.dropLast(
        fileName.hasSuffix(".tla") ? ".tla".count : ".swift".count))
    let dotPath = "\(base)_actions.dot"
    let dot = "digraph \(base) {\n}\n"
    try? dot.write(toFile: dotPath, atomically: true, encoding: .utf8)
}

// The verdict block and its exit code are the library's
// rendering, shared with the Wasm playground executable.
let rendered = jsonOutput
    ? renderCheckResultJSON(result, config: discovery)
    : renderCheckResult(result)
print(rendered.text)
exit(rendered.exitCode)
