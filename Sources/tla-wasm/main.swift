// The playground checker as a stdin/stdout filter: the
// same binary the website builds for wasm32-unknown-wasip1
// (website/build-playground-wasm.sh) and runs in a Web
// Worker behind website/wasi-shim.js. It also builds and
// runs on the host, which is how its protocol is exercised
// without a browser.
//
// Protocol: argv[1] is the model file name (the module
// name derives from it, as in the CLI; default
// "model.tla.swift"), the Swift model source arrives on
// stdin, and stdout carries exactly what
// `tla <file>.swift` prints for that source -- the
// generated TLA+ module, then the `Check: ...` verdict
// block -- with the CLI's exit code (0 no violation, 1
// violation/deadlock/crash, 2 parse or semantic error,
// reported on stderr). No Foundation: linking it is what
// made the Wasm module too large to ship (slice 88), and
// stdin/stdout need only POSIX.

import TLASwift

#if canImport(Glibc)
import Glibc
#elseif canImport(Darwin)
import Darwin
#elseif canImport(WASILibc)
import WASILibc
#endif

func writeAll(_ fd: Int32, _ text: String) {
    var bytes = Array(text.utf8)
    bytes.withUnsafeMutableBufferPointer { buffer in
        var offset = 0
        while offset < buffer.count {
            let written = write(
                fd, buffer.baseAddress! + offset,
                buffer.count - offset)
            if written <= 0 { return }
            offset += written
        }
    }
}

func readStdin() -> String {
    var bytes: [UInt8] = []
    var chunk = [UInt8](repeating: 0, count: 16384)
    while true {
        let count = chunk.withUnsafeMutableBufferPointer {
            read(0, $0.baseAddress, $0.count)
        }
        if count <= 0 { break }
        bytes.append(contentsOf: chunk[..<count])
    }
    return String(decoding: bytes, as: UTF8.self)
}

let fileName = CommandLine.arguments.dropFirst().first
    ?? "model.tla.swift"
let source = readStdin()
let module = moduleName(fromFileName: fileName)

do {
    let tla = try compile(source: source, moduleName: module)
    writeAll(1, tla)
    let result = try check(source: source, moduleName: module)
    let rendered = renderCheckResult(result)
    writeAll(1, rendered.text + "\n")
    exit(rendered.exitCode)
} catch {
    writeAll(2, "error: \(fileName): \(error)\n")
    exit(2)
}
