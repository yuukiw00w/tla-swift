#if !os(WASI)
import Foundation
#endif

/// Whether this platform can spawn the worker threads the
/// large-stack pipeline and the parallel search pool use.
///
/// False on WASI: the wasm32-unknown-wasip1 target the
/// Swift Wasm SDK builds for is single-threaded, and a
/// browser page cannot assume the SharedArrayBuffer a
/// threaded build would need (GitHub Pages cannot send
/// the COOP/COEP headers it requires). The pipeline
/// therefore runs inline there -- the playground host
/// controls the stack through the linker's stack size --
/// and the search stays serial, which is the
/// deterministic order the parallel search replicates
/// anyway.
let threadingAvailable: Bool = {
    #if os(WASI)
    false
    #else
    true
    #endif
}()

/// Runs `work` on a dedicated thread with a large stack.
///
/// Parsing, lowering, and evaluating models is inherently recursive
/// over expression depth, and the frames are large in debug builds:
/// on macOS a few dozen nested `evaluate`/`validate` frames overflow
/// the small cooperative-thread stack Swift Testing (and Swift
/// concurrency generally) runs on, crashing with SIGBUS. Making
/// every recursive walk iterative would be a rewrite of the parser,
/// the lowering, and the evaluator, and the next recursive path
/// would reintroduce the crash. Instead the public entry points
/// (`compile`, `check`, `checkTLA`) run their whole pipeline on a
/// thread with a 512 MiB stack — virtual memory, committed only as
/// touched — which puts the overflow depth orders of magnitude past
/// any model a person writes, on every platform and regardless of
/// the caller's thread. The API stays synchronous and errors
/// propagate unchanged; the run-global TLC runtime lock is taken
/// inside `work`, so concurrent calls still serialise exactly as
/// before, just on worker threads.
func runWithLargeStack<T: Sendable>(
    _ work: @escaping @Sendable () throws(TLAError) -> T
) throws(TLAError) -> T {
    #if os(WASI)
    // No worker thread to hop to (and no DispatchSemaphore
    // to wait on); see `threadingAvailable`.
    return try work()
    #else
    // Already on the large-stack thread (a public entry point
    // reached from inside another): run inline rather than nesting
    // threads — and, for checks, rather than deadlocking on the
    // run lock the outer call holds.
    if Thread.current.threadDictionary[largeStackThreadKey] != nil {
        return try work()
    }
    let box = ResultBox<T>()
    let done = DispatchSemaphore(value: 0)
    let thread = Thread {
        Thread.current.threadDictionary[largeStackThreadKey] = true
        do {
            box.result = .success(try work())
        } catch {
            // `work` throws only TLAError (typed throws); the
            // compiler cannot see that through the closure type.
            guard let tlaError = error as? TLAError else {
                preconditionFailure("unexpected error type: \(error)")
            }
            box.result = .failure(tlaError)
        }
        done.signal()
    }
    thread.stackSize = 512 << 20
    thread.name = "tla-swift worker"
    thread.start()
    done.wait()
    // The semaphore orders the worker's write before this read.
    return try box.result!.get()
    #endif
}

private let largeStackThreadKey = "tla-swift.largeStack"

private final class ResultBox<T>: @unchecked Sendable {
    var result: Result<T, TLAError>?
}
