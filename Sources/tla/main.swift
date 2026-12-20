import Foundation
import TLASwift

#if canImport(Glibc)
import Glibc
#elseif canImport(Darwin)
import Darwin
#endif

let usage = """
usage: tla [--max-states N] [-checkDeadlock] [TLC flags] <file.swift|file.tla>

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
     and says so)
  1  an invariant or temporal property is violated, a deadlock is
     reached (with -checkDeadlock), or the model crashes (a trap
     such as an out-of-bounds subscript); a trace is printed
  2  usage, file, parse, or semantic error
"""

func fail(_ message: String) -> Never {
    FileHandle.standardError.write(Data("error: \(message)\n".utf8))
    exit(2)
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
        // INSTANCE name.
        var modules: [String: String] = [:]
        let directory = (filePath as NSString).deletingLastPathComponent
        let siblings = (try? FileManager.default.contentsOfDirectory(
            atPath: directory.isEmpty ? "." : directory)) ?? []
        for sibling in siblings
        where sibling != fileName
            && (sibling.hasSuffix(".tla") || sibling.hasSuffix(".cfg")
                || sibling.hasSuffix(".swift")) {
            let path = directory.isEmpty
                ? sibling : "\(directory)/\(sibling)"
            if let text = try? String(
                contentsOfFile: path, encoding: .utf8) {
                // EXTENDS / INSTANCE load by module name; a
                // generated module's REFINES hint loads its
                // abstract contract (and .cfg) by file name.
                if sibling.hasSuffix(".tla") {
                    modules[String(sibling.dropLast(".tla".count))] = text
                }
                modules[sibling] = text
            }
        }
        result = try checkTLA(
            source: source, config: config,
            maxStates: maxStates, checkDeadlock: checkDeadlock,
            options: options, modules: modules
        )
    } else if filePath.hasSuffix(".swift") {
        // Sibling files, for `@refines` abstract contracts (and
        // their .cfg / .tla siblings), keyed by file name.
        var files: [String: String] = [:]
        let directory = (filePath as NSString).deletingLastPathComponent
        let siblings = (try? FileManager.default.contentsOfDirectory(
            atPath: directory.isEmpty ? "." : directory)) ?? []
        for sibling in siblings
        where sibling != fileName
            && (sibling.hasSuffix(".tla") || sibling.hasSuffix(".cfg")
                || sibling.hasSuffix(".swift")) {
            let path = directory.isEmpty
                ? sibling : "\(directory)/\(sibling)"
            if let text = try? String(
                contentsOfFile: path, encoding: .utf8) {
                files[sibling] = text
            }
        }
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
