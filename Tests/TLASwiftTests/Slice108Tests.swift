import Foundation
import Testing
@testable import TLASwift

// Slice 108: JSON output for every CLI command, and the
// exit-code table pinned end to end. The renderers live
// in the library (Foundation-free, like the rest of the
// core) so the CLI and any embedding agree on the shape;
// the CLI's --format json prints exactly one JSON object
// and nothing else, and the exit code inside the object
// is the process exit code.

private func jsonObject(_ text: String) throws -> [String: Any] {
    let data = Data(text.utf8)
    let object = try JSONSerialization.jsonObject(with: data)
    return try #require(object as? [String: Any])
}

@Test func checkJSONCarriesVerdictTraceAndExitCode() throws {
    let result = try check(
        source: """
            var count = 0
            func increment() { count += 1 }
            func small() -> Bool { count < 3 }
            """,
        moduleName: "Counter")
    let rendered = renderCheckResultJSON(result)
    #expect(rendered.exitCode == 1)
    let object = try jsonObject(rendered.text)
    #expect(object["command"] as? String == "check")
    #expect(object["status"] as? String == "violated")
    #expect(object["exitCode"] as? Int == 1)
    #expect(object["exploredStates"] as? Int == 4)
    let violation = try #require(
        object["violation"] as? [String: Any])
    #expect(violation["invariant"] as? String == "small")
    let trace = try #require(
        violation["trace"] as? [[String: Any]])
    #expect(trace.count == 4)
    #expect(trace[0]["action"] is NSNull)
    #expect(trace[3]["action"] as? String == "increment")
    let state = try #require(trace[3]["state"] as? [String: Any])
    #expect(state["count"] as? Int == 3)
}

@Test func checkJSONExhaustedAndBounded() throws {
    let exhausted = renderCheckResultJSON(
        .noViolationExhausted(exploredStates: 5))
    #expect(exhausted.exitCode == 0)
    var object = try jsonObject(exhausted.text)
    #expect(object["status"] as? String == "noViolationExhausted")
    #expect(object["exploredStates"] as? Int == 5)

    let bounded = renderCheckResultJSON(
        .temporalUndecidedWithinBound(
            exploredStates: 10, bound: 10, properties: ["done"]))
    #expect(bounded.exitCode == 0)
    object = try jsonObject(bounded.text)
    #expect(
        object["status"] as? String
            == "temporalUndecidedWithinBound")
    #expect(object["bound"] as? Int == 10)
    #expect(object["properties"] as? [String] == ["done"])
}

@Test func checkJSONValuesKeepTheirTypes() throws {
    // Enum, dictionary, optional, set, and model values
    // are tagged objects, so a consumer can tell `.alice`
    // from "alice" and a set from an array.
    let trace = [TraceStep(action: nil, state: [
        VariableValue(
            name: "who",
            value: .enumeration(
                typeName: "Account", caseName: "alice")),
        VariableValue(
            name: "balances",
            value: .dictionary([DictionaryEntry(
                key: .string("a"), value: .int(2))])),
        VariableValue(name: "pending", value: .optional(nil)),
        VariableValue(
            name: "seen", value: .set([.int(1), .int(2)])),
        VariableValue(name: "rm", value: .modelValue("rm1")),
        VariableValue(name: "label", value: .string("a\"b\\c")),
    ])]
    let rendered = renderCheckResultJSON(.deadlocked(
        Deadlock(trace: trace, exploredStates: 1)))
    #expect(rendered.exitCode == 1)
    let object = try jsonObject(rendered.text)
    #expect(object["status"] as? String == "deadlocked")
    let deadlock = try #require(
        object["deadlock"] as? [String: Any])
    let steps = try #require(
        deadlock["trace"] as? [[String: Any]])
    let state = try #require(steps[0]["state"] as? [String: Any])
    let who = try #require(state["who"] as? [String: Any])
    #expect(who["type"] as? String == "enum")
    #expect(who["case"] as? String == "alice")
    let balances = try #require(
        state["balances"] as? [String: Any])
    #expect(balances["type"] as? String == "dictionary")
    let pending = try #require(
        state["pending"] as? [String: Any])
    #expect(pending["type"] as? String == "optional")
    #expect(pending["value"] is NSNull)
    let seen = try #require(state["seen"] as? [String: Any])
    #expect(seen["type"] as? String == "set")
    #expect(seen["elements"] as? [Int] == [1, 2])
    let rm = try #require(state["rm"] as? [String: Any])
    #expect(rm["type"] as? String == "modelValue")
    #expect(state["label"] as? String == "a\"b\\c")
}

@Test func lintJSONCarriesDiagnosticsAndExitCode() throws {
    let clean = renderLintDiagnosticsJSON(
        [], defaultFile: "Model.swift")
    #expect(clean.exitCode == 0)
    var object = try jsonObject(clean.text)
    #expect(object["command"] as? String == "lint")
    #expect(object["status"] as? String == "clean")
    #expect((object["diagnostics"] as? [Any])?.isEmpty == true)

    let warnings = renderLintDiagnosticsJSON(
        [LintDiagnostic(
            rule: "unused-variable",
            message: "'nonce' is never read",
            line: 3)],
        defaultFile: "Model.swift")
    #expect(warnings.exitCode == 1)
    object = try jsonObject(warnings.text)
    #expect(object["status"] as? String == "warnings")
    let diagnostics = try #require(
        object["diagnostics"] as? [[String: Any]])
    #expect(diagnostics[0]["rule"] as? String == "unused-variable")
    #expect(diagnostics[0]["file"] as? String == "Model.swift")
    #expect(diagnostics[0]["line"] as? Int == 3)
}

@Test func proveJSONCarriesStatusAndExitCode() throws {
    let proved = renderProofAttemptJSON(
        ProofAttempt(
            result: .proved(invariants: ["bounded"], obligations: 3),
            suggestedLemmas: []),
        temporal: [])
    #expect(proved.exitCode == 0)
    var object = try jsonObject(proved.text)
    #expect(object["command"] as? String == "prove")
    #expect(object["status"] as? String == "proved")

    let counterexample = ProofCounterexample(
        obligation: .step(action: "increment"),
        invariant: "small",
        before: [VariableValue(name: "count", value: .int(2))],
        after: [VariableValue(name: "count", value: .int(3))])
    let refuted = renderProofAttemptJSON(
        ProofAttempt(
            result: .refuted(counterexample),
            suggestedLemmas: ["cap"]),
        temporal: [])
    #expect(refuted.exitCode == 1)
    object = try jsonObject(refuted.text)
    #expect(object["status"] as? String == "refuted")
    let invariant = try #require(
        object["invariant"] as? [String: Any])
    let refutation = try #require(
        invariant["counterexample"] as? [String: Any])
    #expect(refutation["obligation"] as? String == "step")
    #expect(refutation["action"] as? String == "increment")
    #expect(invariant["suggestedLemmas"] as? [String] == ["cap"])

    let undecided = renderProofAttemptJSON(
        ProofAttempt(
            result: .undecided(
                reason: "outside the fragment", obligation: "grow"),
            suggestedLemmas: []),
        temporal: [TemporalProofResult(
            property: "done", kind: .eventually,
            status: .unproven(reason: "no fairness"))])
    #expect(undecided.exitCode == 3)
    object = try jsonObject(undecided.text)
    #expect(object["status"] as? String == "undecided")
    let temporal = try #require(
        object["temporal"] as? [[String: Any]])
    #expect(temporal[0]["property"] as? String == "done")
    #expect(temporal[0]["status"] as? String == "unproven")
}

@Test func theoremJSONCarriesObligationsAndExitCode() throws {
    let proved = renderTheoremProofsJSON(
        [TheoremProofResult(
            kind: "THEOREM", name: "Safe", line: 5,
            obligations: [TheoremObligation(
                name: "Safe", line: 5, status: .proved)])],
        command: "tlapm")
    #expect(proved.exitCode == 0)
    var object = try jsonObject(proved.text)
    #expect(object["command"] as? String == "tlapm")
    #expect(object["status"] as? String == "proved")

    // No theorems: nothing was discharged, so unproven
    // (exit 3), never a vacuous success.
    let empty = renderTheoremProofsJSON([], command: "tlapm")
    #expect(empty.exitCode == 3)
    object = try jsonObject(empty.text)
    #expect(object["status"] as? String == "unproven")
    #expect((object["theorems"] as? [Any])?.isEmpty == true)

    let unproven = renderTheoremProofsJSON(
        [TheoremProofResult(
            kind: "LEMMA", name: "Step", line: 9,
            obligations: [
                TheoremObligation(
                    name: "Step <1>1", line: 10,
                    status: .unproven(reason: "OMITTED")),
                TheoremObligation(
                    name: "Step <1>2", line: 11,
                    status: .refutedState([
                        VariableValue(
                            name: "x", value: .int(-1))])),
            ])],
        command: "prove")
    #expect(unproven.exitCode == 1)
    object = try jsonObject(unproven.text)
    #expect(object["status"] as? String == "refuted")
    let theorems = try #require(
        object["theorems"] as? [[String: Any]])
    let obligations = try #require(
        theorems[0]["obligations"] as? [[String: Any]])
    #expect(obligations[0]["reason"] as? String == "OMITTED")
    #expect(obligations[1]["status"] as? String == "refuted")
}

@Test func errorJSONCarriesDiagnosticAndExitCode() throws {
    let error = TLAError.inFile(
        name: "Model.swift",
        error: .semantic(
            line: 4, column: 5,
            message: "unknown name 'cuont'; "
                + "did you mean 'count'?"))
    let rendered = renderErrorJSON(error, command: "check")
    #expect(rendered.exitCode == 2)
    let object = try jsonObject(rendered.text)
    #expect(object["command"] as? String == "check")
    #expect(object["status"] as? String == "error")
    #expect(object["exitCode"] as? Int == 2)
    let diagnostic = try #require(
        object["error"] as? [String: Any])
    #expect(diagnostic["file"] as? String == "Model.swift")
    #expect(diagnostic["line"] as? Int == 4)
    #expect(diagnostic["column"] as? Int == 5)
    #expect(
        (diagnostic["message"] as? String)?
            .contains("cuont") == true)
}
