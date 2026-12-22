import Foundation
import TLASwift

#if canImport(Glibc)
import Glibc
#elseif canImport(Darwin)
import Darwin
#endif

let usage = """
usage: tla [--max-states N] [-checkDeadlock] [TLC flags] <file.swift|file.tla>
       tla lint [-config FILE] <file.swift|file.tla>
       tla prove [-config FILE] [--invariant NAME] [--lemma NAME] [--variant EXPR]
                 [--via EXPR] [--smt[=PATH]] [--smt-timeout SECONDS]
                 <file.swift|file.tla>

Transpiles a Swift model to TLA+ and model checks its invariants and
temporal properties (doc-comment tags such as /// @eventually).
A .tla file is checked directly, reading the .cfg beside it
(Counter.tla reads Counter.cfg) when one exists, and loading
sibling .tla modules named by EXTENDS or INSTANCE.

options:
  --max-states N   explore at most N distinct states (default 10000)
  -checkDeadlock   also report a state where no action can run
                   (off by default, as in tla-ts: a model that is
                   meant to terminate relies on that)
  -deadlock        do not check deadlock (TLC's flag, overriding
                   the .cfg)
  -config FILE     read this .cfg instead of the sibling one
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

exit codes:
  0  no violation (state space exhausted, or none within the bound;
     a temporal property left undecided by the bound also exits 0
     and says so); for lint, no warnings
  1  an invariant or temporal property is violated, a deadlock is
     reached (with -checkDeadlock), or the model crashes (a trap
     such as an out-of-bounds subscript); a trace is printed.
     For lint, at least one warning was printed
  2  usage, file, parse, or semantic error

prove --smt enables an external SMT solver (z3/cvc5, discovered
from $TLA_SMT_SOLVER or PATH, or --smt=PATH) as the fallback for
obligations the linear fragment cannot decide (nonlinear
arithmetic, quantification over infinite domains); unsat proves,
a sat model refutes only after exact verification, and
unknown/timeout/no solver stays undecided. A BY SMTT step in a
.tla proof requests the backend even without --smt.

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

lint statically reports model smells decidable without exploring
the state space: nothing checked (no invariant or property),
liveness without fairness, unused variables / constants /
helpers / parameters, a variable no action assigns, an action
that only stutters or can never be enabled, very wide parameter
bounds, duplicate action paths, a literally true invariant.
"""

func fail(_ message: String) -> Never {
    FileHandle.standardError.write(Data("error: \(message)\n".utf8))
    exit(2)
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

// `tla lint [-config FILE] <file>`: static model smells,
// exit 1 when any warning is printed, 0 when clean, 2 on error.
if CommandLine.arguments.dropFirst().first == "lint" {
    var lintArguments = Array(CommandLine.arguments.dropFirst(2))
    var lintConfigPath: String?
    var lintFilePath: String?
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
        default:
            if argument.hasPrefix("-") {
                FileHandle.standardError.write(Data("\(usage)\n".utf8))
                fail("unknown lint option '\(argument)'")
            } else if lintFilePath == nil {
                lintFilePath = argument
            } else {
                FileHandle.standardError.write(Data("\(usage)\n".utf8))
                fail("lint expects exactly one file")
            }
        }
    }
    guard let lintFilePath else {
        FileHandle.standardError.write(Data("\(usage)\n".utf8))
        exit(2)
    }
    let lintSource: String
    do {
        lintSource = try String(
            contentsOfFile: lintFilePath, encoding: .utf8)
    } catch {
        fail("cannot read \(lintFilePath): \(error.localizedDescription)")
    }
    let diagnostics: [LintDiagnostic]
    do {
        if lintFilePath.hasSuffix(".tla") {
            let siblingConfig =
                String(lintFilePath.dropLast(".tla".count)) + ".cfg"
            let effectiveConfig = lintConfigPath
                ?? (FileManager.default.fileExists(atPath: siblingConfig)
                    ? siblingConfig : nil)
            var config: String?
            if let effectiveConfig {
                config = try String(
                    contentsOfFile: effectiveConfig, encoding: .utf8)
            }
            diagnostics = try lintTLA(
                source: lintSource, config: config,
                modules: siblingFiles(beside: lintFilePath))
        } else if lintFilePath.hasSuffix(".swift") {
            diagnostics = try lint(
                source: lintSource,
                moduleName: moduleName(
                    fromFileName:
                        (lintFilePath as NSString).lastPathComponent),
                files: siblingFiles(beside: lintFilePath))
        } else {
            fail("expected a .swift model or a .tla module, "
                + "got \((lintFilePath as NSString).lastPathComponent)")
        }
    } catch {
        fail("\(lintFilePath): \(error)")
    }
    if diagnostics.isEmpty {
        print("\(lintFilePath): no lint warnings")
        exit(0)
    }
    for diagnostic in diagnostics {
        let location = diagnostic.line.map {
            "\(lintFilePath):\($0)"
        } ?? lintFilePath
        print("\(location): warning: [\(diagnostic.rule)] "
            + diagnostic.message)
    }
    exit(1)
}


// `tla prove [-config FILE] [--invariant NAME] [--lemma NAME]
// <file>`: inductive invariant proving. Exit 0 proved, 1
// refuted with a counterexample step, 3 undecided, 2 error.
if CommandLine.arguments.dropFirst().first == "prove" {
    var proveArguments = Array(CommandLine.arguments.dropFirst(2))
    var proveConfigPath: String?
    var proveFilePath: String?
    var proveInvariants: [String] = []
    var proveLemmas: [String] = []
    var proveVariant: String?
    var proveVia: [String] = []
    var proveSMT: SMTBackendOptions?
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
        case "--variant":
            proveVariant = nextProveValue("--variant")
        case "--via":
            proveVia.append(nextProveValue("--via"))
        case "--smt":
            proveSMT = proveSMT ?? SMTBackendOptions()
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
            if argument.hasPrefix("--invariant=") {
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
            } else if argument.hasPrefix("-") {
                FileHandle.standardError.write(Data("\(usage)\n".utf8))
                fail("unknown prove option '\(argument)'")
            } else if proveFilePath == nil {
                proveFilePath = argument
            } else {
                FileHandle.standardError.write(Data("\(usage)\n".utf8))
                fail("prove expects exactly one file")
            }
        }
    }
    guard let proveFilePath else {
        FileHandle.standardError.write(Data("\(usage)\n".utf8))
        exit(2)
    }
    let proveSource: String
    do {
        proveSource = try String(
            contentsOfFile: proveFilePath, encoding: .utf8)
    } catch {
        fail("cannot read \(proveFilePath): \(error.localizedDescription)")
    }
    let attempt: ProofAttempt
    var temporalResults: [TemporalProofResult] = []
    do {
        if proveFilePath.hasSuffix(".tla") {
            let siblingConfig =
                String(proveFilePath.dropLast(".tla".count)) + ".cfg"
            let effectiveConfig = proveConfigPath
                ?? (FileManager.default.fileExists(atPath: siblingConfig)
                    ? siblingConfig : nil)
            var config: String?
            if let effectiveConfig {
                config = try String(
                    contentsOfFile: effectiveConfig, encoding: .utf8)
            }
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
                    smt: proveSMT)
                if !theorems.isEmpty {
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
        } else if proveFilePath.hasSuffix(".swift") {
            attempt = try proveWithSuggestions(
                source: proveSource,
                moduleName: moduleName(
                    fromFileName:
                        (proveFilePath as NSString).lastPathComponent),
                invariants: proveInvariants.isEmpty
                    ? nil : proveInvariants,
                lemmas: proveLemmas,
                files: siblingFiles(beside: proveFilePath),
                smt: proveSMT)
            if proveInvariants.isEmpty {
                temporalResults = try proveTemporal(
                    source: proveSource,
                    moduleName: moduleName(
                        fromFileName: (proveFilePath as NSString)
                            .lastPathComponent),
                    variant: proveVariant,
                    via: proveVia,
                    files: siblingFiles(beside: proveFilePath),
                    smt: proveSMT)
            }
        } else {
            fail("expected a .swift model or a .tla module, "
                + "got \((proveFilePath as NSString).lastPathComponent)")
        }
    } catch {
        fail("\(proveFilePath): \(error)")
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

var filePath: String?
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
    case "--max-states":
        let parsed = nextInteger("--max-states")
        guard parsed > 0 else {
            fail("--max-states requires a positive integer")
        }
        maxStates = parsed
    default:
        if argument.hasPrefix("--max-states=") {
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
            FileHandle.standardError.write(Data("\(usage)\n".utf8))
            fail("unknown option '\(argument)'")
        } else if filePath == nil {
            filePath = argument
        } else {
            FileHandle.standardError.write(Data("\(usage)\n".utf8))
            fail("expected exactly one file")
        }
    }
}

guard let filePath else {
    FileHandle.standardError.write(Data("\(usage)\n".utf8))
    exit(2)
}

let source: String
do {
    source = try String(contentsOfFile: filePath, encoding: .utf8)
} catch {
    fail("cannot read \(filePath): \(error.localizedDescription)")
}

let fileName = (filePath as NSString).lastPathComponent
let module = moduleName(fromFileName: fileName)

let result: CheckResult
do {
    if filePath.hasSuffix(".tla") {
        let siblingConfig = String(filePath.dropLast(".tla".count)) + ".cfg"
        let effectiveConfig = configPath
            ?? (FileManager.default.fileExists(atPath: siblingConfig)
                ? siblingConfig : nil)
        var config: String?
        if let effectiveConfig {
            config = try String(
                contentsOfFile: effectiveConfig, encoding: .utf8)
            print("Checking \(fileName) with "
                + "\((effectiveConfig as NSString).lastPathComponent)")
        } else {
            print("Checking \(fileName) (no .cfg; invariants and properties inferred)")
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
    } else if filePath.hasSuffix(".swift") {
        // Sibling files, for `@refines` abstract contracts (and
        // their .cfg / .tla siblings), keyed by file name.
        let files = siblingFiles(beside: filePath)
        let tla = try compile(
            source: source, moduleName: module, files: files)
        print(tla, terminator: "")
        result = try check(
            source: source, moduleName: module,
            maxStates: maxStates, checkDeadlock: checkDeadlock,
            options: options, files: files
        )
    } else {
        fail("expected a .swift model or a .tla module, got \(fileName)")
    }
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

func printTrace(_ trace: [TraceStep]) {
    for step in trace {
        let state = step.state.isEmpty
            ? "(no state)"
            : step.state.map { "\($0.name) = \($0.value)" }.joined(separator: ", ")
        print("  \(step.action ?? "Init"): \(state)")
    }
}

switch result {
case .violated(let violation):
    if violation.isProperty {
        print("Check: temporal property \"\(violation.invariant)\" violated "
            + "(explored \(violation.exploredStates) states)")
    } else {
        print("Check: invariant \"\(violation.invariant)\" violated "
            + "(explored \(violation.exploredStates) states)")
    }
    print("Counterexample trace:")
    printTrace(violation.trace)
    exit(1)
case .actionViolated(let violation):
    print("Check: action property \"\(violation.property)\" violated "
        + "(explored \(violation.exploredStates) states)")
    print("Counterexample trace:")
    printTrace(violation.trace)
    exit(1)
case .crashed(let crash):
    print("Check: model crashed: \(crash.message) "
        + "(explored \(crash.exploredStates) states)")
    print("Trace to the crash:")
    printTrace(crash.trace)
    exit(1)
case .temporalViolated(let violation):
    print("Check: temporal property \"\(violation.property)\" violated "
        + "(explored \(violation.exploredStates) states)")
    print("Counterexample trace:")
    printTrace(violation.trace)
    if let loopBackToState = violation.loopBackToState {
        print("  Back to state \(loopBackToState): \(violation.loopAction ?? "")")
    }
    exit(1)
case .postconditionViolated(let violation):
    print("Check: postcondition \"\(violation.name)\" violated "
        + "(explored \(violation.exploredStates) states)")
    exit(1)
case .deadlocked(let deadlock):
    print("Check: deadlock reached (explored \(deadlock.exploredStates) states)")
    print("Trace to the deadlock:")
    printTrace(deadlock.trace)
    exit(1)
case .temporalUndecidedWithinBound(let exploredStates, let bound, let properties):
    print("Check: no violation within bound of \(bound) states "
        + "(explored \(exploredStates) states; search was cut off, this is not a proof; "
        + "temporal properties undecided: \(properties.joined(separator: ", ")))")
    exit(0)
case .noViolationWithinBound(let exploredStates, let bound):
    print("Check: no violation within bound of \(bound) states "
        + "(explored \(exploredStates) states; search was cut off, this is not a proof)")
    exit(0)
case .noViolationExhausted(let exploredStates):
    print("Check: no violation; state space exhausted (explored \(exploredStates) states)")
    exit(0)
}
