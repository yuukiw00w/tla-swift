import Testing
import TLASwiftMacros

// Eighty-seventh slice: the macro declarations live in
// their own target (`TLASwiftMacros`), separate from the
// core library (`TLASwift`). Depending on the core alone --
// the source frontend, the DSL, the CLI, a Wasm playground
// -- must not build the SwiftSyntax macro plugin; only a
// target that imports the declarations pulls the plugin in.
// The declarations module re-exports the core, so macro
// users keep a single import: this file imports nothing
// but `TLASwiftMacros` and still spells a model, checks
// it, and reads the generated TLA+.

@Model
private struct DeclarationOnlyCounter {
    var count = 0

    mutating func increment() {
        count += 1
    }

    func small() -> Bool {
        count <= 2
    }
}

@Suite struct Slice87Tests {
    @Test func declarationsModuleAloneSpellsAndChecksAModel() throws {
        // `check` / `compile` / `TLAModel` come from the
        // re-exported core; `@Model` from the declarations.
        let result = try check(
            DeclarationOnlyCounter.tlaModel,
            moduleName: "DeclarationOnlyCounter")
        guard case .violated(let violation) = result else {
            Issue.record("expected a violation, got \(result)")
            return
        }
        #expect(violation.invariant == "small")
        let tla = try compile(
            DeclarationOnlyCounter.tlaModel,
            moduleName: "DeclarationOnlyCounter")
        #expect(tla.contains("---- MODULE DeclarationOnlyCounter ----"))
    }
}
