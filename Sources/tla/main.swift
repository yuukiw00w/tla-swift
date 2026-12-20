import Foundation
import TLASwift

#if canImport(Glibc)
import Glibc
#elseif canImport(Darwin)
import Darwin
#endif

let usage = """
usage: tla [--max-states N] [-checkDeadlock] <file.swift>

Transpiles a Swift model to TLA+ and model checks its invariants and
temporal properties (doc-comment tags such as /// @eventually).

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

let tla: String
let result: CheckResult
do {
    tla = try compile(source: source, moduleName: module)
    result = try check(
        source: source, moduleName: module,
        maxStates: maxStates, checkDeadlock: checkDeadlock
    )
} catch {
    fail("\(filePath): \(error)")
}

print(tla, terminator: "")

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
