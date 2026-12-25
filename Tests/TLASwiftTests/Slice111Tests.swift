import Foundation
import Testing
@testable import TLASwift

// Slice 111: error taxonomy parity with tla-ts
// `errors.ts`, documented per class (docs/modeling.md,
// "Error taxonomy"). Every diagnostic carries a stable
// classification code -- on `TLAError.code` in the
// library and as `error.code` in JSON output -- so a
// consumer can branch on the class without matching
// message text. The classes mirror tla-ts's named
// errors where tla-swift has the same boundary (syntax,
// semantic/SANY, config, missing module, evaluation,
// usage, file); tla-ts classes with no counterpart here
// (its TypeScript frontend, PlusCal, the Isabelle/Zenon
// backends, V8 resource limits) are documented as such
// rather than faked.

private func taxonomyJSON(
    _ text: String
) throws -> [String: Any] {
    let data = Data(text.utf8)
    let object = try JSONSerialization.jsonObject(with: data)
    return try #require(object as? [String: Any])
}

private func errorCode(
    _ rendered: RenderedCheckResult
) throws -> String? {
    let object = try taxonomyJSON(rendered.text)
    let error = try #require(object["error"] as? [String: Any])
    return error["code"] as? String
}

@Test func errorCodesNameTheDiagnosticClass() {
    #expect(
        TLAError.parse(line: 1, message: "x").code == "parse")
    #expect(
        TLAError.semantic(line: 1, message: "x").code
            == "semantic")
    #expect(
        TLAError.evaluation(message: "x").code == "evaluation")
    #expect(TLAError.invalidModuleName("1Bad").code == "usage")
    #expect(TLAError.invalidBound(0).code == "usage")
    // The file wrapper is transparent: the class is the
    // inner error's.
    #expect(
        TLAError.inFile(
            name: "Model.swift",
            error: .parse(line: 2, message: "x")).code
            == "parse")
}

@Test func errorJSONCarriesTheCode() throws {
    let semantic = renderErrorJSON(
        .inFile(
            name: "Model.swift",
            error: .semantic(
                line: 4, column: 5,
                message: "unknown name 'cuont'")),
        command: "check")
    #expect(try errorCode(semantic) == "semantic")

    let parse = renderErrorJSON(
        .parse(line: 1, column: 1, message: "expected a name"),
        command: "lint")
    #expect(try errorCode(parse) == "parse")

    // A bare CLI message is a usage error unless the
    // caller names another class (file errors do).
    #expect(
        try errorCode(renderMessageErrorJSON(
            "unknown flag --bogus", command: "check"))
            == "usage")
    #expect(
        try errorCode(renderMessageErrorJSON(
            "cannot read Nope.swift", command: "check",
            code: "file"))
            == "file")
}

@Test func configSyntaxErrorIsConfigClass() throws {
    // tla-ts throws TlaConfigError for a malformed .cfg,
    // distinct from a spec parse error; ours now does
    // the same instead of reporting a plain parse error.
    let module = """
        ---- MODULE Counter ----
        VARIABLE count
        Init == count = 0
        Next == count' = count + 1
        ====
        """
    do {
        _ = try checkTLA(
            source: module, config: "BOGUS count\n")
        Issue.record("a malformed .cfg must throw")
    } catch let error {
        #expect(error.code == "config")
        #expect(error.description.contains(".cfg"))
        let rendered = renderErrorJSON(error, command: "check")
        #expect(try errorCode(rendered) == "config")
        let object = try taxonomyJSON(rendered.text)
        let diagnostic = try #require(
            object["error"] as? [String: Any])
        #expect(diagnostic["line"] as? Int == 1)
    }
}

@Test func missingModuleIsItsOwnClass() throws {
    // tla-ts's TlaMissingModuleError: an EXTENDS /
    // INSTANCE / import naming a module that is not
    // there, distinct from other semantic errors.
    let extends = """
        ---- MODULE Counter ----
        EXTENDS NoSuchModule
        VARIABLE count
        Init == count = 0
        Next == count' = count + 1
        ====
        """
    do {
        _ = try checkTLA(source: extends)
        Issue.record("a missing EXTENDS module must throw")
    } catch let error {
        #expect(error.code == "missingModule")
        #expect(error.description.contains("NoSuchModule"))
    }

    do {
        _ = try compile(
            source: "import NoSuchModule\nvar count = 0\n",
            moduleName: "Counter")
        Issue.record("an unknown import must throw")
    } catch let error {
        #expect(error.code == "missingModule")
        #expect(error.description.contains("NoSuchModule"))
    }
}

@Test func crashAndUndecidedJSONCarryCodes() throws {
    // A crash is an evaluation failure with a trace
    // (tla-ts's TlaEvaluationError family), and an
    // undecided proof is its own class, not an error:
    // both say so in JSON instead of leaving the
    // consumer to infer it from the status word.
    let crashed = renderCheckResultJSON(.crashed(Crash(
        message: "division by zero", trace: [],
        exploredStates: 1)))
    var object = try taxonomyJSON(crashed.text)
    let crash = try #require(object["crash"] as? [String: Any])
    #expect(crash["code"] as? String == "evaluation")

    let attempt = ProofAttempt(
        result: .undecided(
            reason: "outside the linear fragment",
            obligation: "increment"),
        suggestedLemmas: [])
    let proof = renderProofAttemptJSON(attempt, temporal: [])
    object = try taxonomyJSON(proof.text)
    let invariant = try #require(
        object["invariant"] as? [String: Any])
    #expect(invariant["code"] as? String == "undecided")
}
