import Testing
@testable import TLASwift

// Eighty-sixth slice: Wasm playground feasibility. The
// library core (the source frontend's `compile` / `check`)
// builds for wasm32-unknown-wasip1 with the Swift Wasm SDK
// once the two host-only facilities are gated: threads
// (the dedicated large-stack worker and the parallel
// search pool -- a browser page cannot assume
// SharedArrayBuffer, so the pipeline runs inline and the
// search stays serial) and subprocesses (the SMT backend
// has no solver process to spawn, so it reports the
// obligation unproven, exactly as a missing solver does).
// The macro plugin is a host tool and is not part of the
// Wasm module; the playground surface is the source
// frontend. These tests pin the platform gates on the
// host; the Wasm build itself is verified by the build
// procedure recorded in website/README.md.

@Suite struct Slice86Tests {
    @Test func hostPlatformHasThreading() {
        // The VM / macOS build keeps the large-stack worker
        // thread and the parallel search pool.
        #expect(threadingAvailable)
    }

    @Test func smtSubprocessGateNamesTheUnprovenReason() {
        // On WASI this is the reason every SMT attempt
        // returns; it must keep the soundness contract's
        // wording: unproven, never proved or refuted.
        #expect(
            smtSubprocessUnavailableReason.contains("unproven"))
        #expect(
            smtSubprocessUnavailableReason.contains("Wasm"))
    }

    @Test func playgroundSurfaceCompilesAndChecks() throws {
        // The minimal live-playground surface: one source
        // string in, generated TLA+ and a verdict out, no
        // files, no subprocess, one worker.
        let source = """
            var count = 0
            func increment() {
                if count < 2 { count += 1 }
            }
            func small() -> Bool { count <= 2 }
            """
        let tla = try compile(
            source: source, moduleName: "Counter")
        #expect(tla.contains("MODULE Counter"))
        let result = try check(
            source: source, moduleName: "Counter")
        #expect(
            result == .noViolationExhausted(exploredStates: 3))
    }
}
