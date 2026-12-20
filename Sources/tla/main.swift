import Foundation
import TLASwift

#if canImport(Glibc)
import Glibc
#elseif canImport(Darwin)
import Darwin
#endif

let usage = """
usage: tla [--max-states N] [-checkDeadlock] <file.swift|file.tla>

Transpiles a Swift model to TLA+ and model checks its invariants and
temporal properties (doc-comment tags such as /// @eventually).
A .tla file is checked directly, reading the .cfg beside it
(Counter.tla reads Counter.cfg) when one exists.

options:
  --max-states N   explore at most N distinct states (default 10000)
  -checkDeadlock   also report a state where no action can run
                   (off by default, as in tla-ts: a model that is
                   meant to terminate relies on that)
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
var arguments = Array(CommandLine.arguments.dropFirst())
while !arguments.isEmpty {
    let argument = arguments.removeFirst()
    switch argument {
    case "-h", "--help":
        print(usage)
        exit(0)
    case "-checkDeadlock", "--check-deadlock":
        checkDeadlock = true
    case "--max-states":
        guard let value = arguments.first, let parsed = Int(value), parsed > 0 else {
            fail("--max-states requires a positive integer")
        }
        arguments.removeFirst()
        maxStates = parsed
    default:
        if argument.hasPrefix("--max-states=") {
            let value = String(argument.dropFirst("--max-states=".count))
            guard let parsed = Int(value), parsed > 0 else {
                fail("--max-states requires a positive integer")
            }
            maxStates = parsed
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
        let configPath = String(filePath.dropLast(".tla".count)) + ".cfg"
        var config: String?
        if FileManager.default.fileExists(atPath: configPath) {
            config = try String(contentsOfFile: configPath, encoding: .utf8)
            print("Checking \(fileName) with \((configPath as NSString).lastPathComponent)")
        } else {
            print("Checking \(fileName) (no .cfg; invariants and properties inferred)")
        }
        result = try checkTLA(
            source: source, config: config,
            maxStates: maxStates, checkDeadlock: checkDeadlock
        )
    } else if filePath.hasSuffix(".swift") {
        let tla = try compile(source: source, moduleName: module)
        print(tla, terminator: "")
        result = try check(
            source: source, moduleName: module,
            maxStates: maxStates, checkDeadlock: checkDeadlock
        )
    } else {
        fail("expected a .swift model or a .tla module, got \(fileName)")
    }
} catch {
    fail("\(filePath): \(error)")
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
    print("Check: invariant \"\(violation.invariant)\" violated "
        + "(explored \(violation.exploredStates) states)")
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
