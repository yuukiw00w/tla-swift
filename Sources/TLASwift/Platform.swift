// Platform primitives the core needs, without Foundation.
//
// Eighty-eighth slice: the core's Foundation dependency is
// what made the Wasm module link Foundation's ICU data
// segment (most of its ~56 MB stripped size). The uses
// were small -- locks, path trimming, string trimming and
// replacing, environment and executable lookup, and file
// reads/writes in the JSON/Toolbox corners -- so they live
// here as stdlib/POSIX equivalents with the same behavior.
// The two genuinely host-only facilities (worker threads
// in Execution/Checker, the SMT solver subprocess in
// SMTBackend) keep Foundation behind `#if !os(WASI)`, so
// the Wasm build links no Foundation at all.

#if canImport(Glibc)
import Glibc
#elseif canImport(Darwin)
import Darwin
#endif
// macOS has no `environ` in scope (it lives behind
// `_NSGetEnviron`); the environment dictionary below
// reads it through Foundation there. That links
// Foundation on macOS only, where the host-only thread
// and subprocess gates already do; the Wasm build, the
// one this slice is about, links none.
#if canImport(Darwin)
import Foundation
#elseif canImport(WASILibc)
import WASILibc
#endif

/// A mutual-exclusion lock with the `lock()`/`unlock()`
/// shape the call sites already use, over a POSIX mutex
/// instead of `NSLock`. WASI (wasip1) has no pthread at
/// all and exactly one thread, so there the lock is a
/// no-op -- the concurrency the Wasm build has.
final class CoreLock: @unchecked Sendable {
    #if !os(WASI)
    private var mutex = pthread_mutex_t()

    init() {
        pthread_mutex_init(&mutex, nil)
    }

    deinit {
        pthread_mutex_destroy(&mutex)
    }
    #endif

    func lock() {
        #if !os(WASI)
        pthread_mutex_lock(&mutex)
        #endif
    }

    func unlock() {
        #if !os(WASI)
        pthread_mutex_unlock(&mutex)
        #endif
    }
}

// MARK: - Path trimming (NSString spellings, pure Swift)

/// `NSString.lastPathComponent`: the final component, with
/// trailing slashes ignored; "/" stays "/", "" stays "".
func lastPathComponent(of path: String) -> String {
    var trimmed = path[...]
    while trimmed.count > 1, trimmed.last == "/" {
        trimmed = trimmed.dropLast()
    }
    guard let slash = trimmed.lastIndex(of: "/") else {
        return String(trimmed)
    }
    let component = trimmed[trimmed.index(after: slash)...]
    // The root itself: "/" has no component after its slash.
    return component.isEmpty ? "/" : String(component)
}

/// `NSString.deletingLastPathComponent`: everything before
/// the final component; a bare file name gives "", a file
/// at the root gives "/".
func deletingLastPathComponent(of path: String) -> String {
    var trimmed = path[...]
    while trimmed.count > 1, trimmed.last == "/" {
        trimmed = trimmed.dropLast()
    }
    guard let slash = trimmed.lastIndex(of: "/") else {
        return ""
    }
    if slash == trimmed.startIndex {
        return "/"
    }
    var head = trimmed[..<slash]
    while head.count > 1, head.last == "/" {
        head = head.dropLast()
    }
    return String(head)
}

/// `NSString.pathExtension`: the final component's suffix
/// after its last dot; a leading dot (a hidden file) and a
/// trailing dot give "".
func pathExtension(of path: String) -> String {
    let component = lastPathComponent(of: path)
    guard let dot = component.lastIndex(of: "."),
          dot != component.startIndex
    else { return "" }
    return String(component[component.index(after: dot)...])
}

// MARK: - String trimming and replacing

/// `trimmingCharacters(in: .whitespaces)`: trims the
/// Unicode space separators and tab from both ends.
func trimmingWhitespace<S: StringProtocol>(_ text: S) -> String {
    func isWhitespace(_ character: Character) -> Bool {
        character.unicodeScalars.allSatisfy { scalar in
            scalar == "\t" || scalar == " " || scalar == "\u{00A0}"
                || scalar == "\u{1680}"
                || (0x2000...0x200A).contains(scalar.value)
                || scalar == "\u{202F}" || scalar == "\u{205F}"
                || scalar == "\u{3000}"
        }
    }
    var trimmed = text[...]
    while let first = trimmed.first, isWhitespace(first) {
        trimmed = trimmed.dropFirst()
    }
    while let last = trimmed.last, isWhitespace(last) {
        trimmed = trimmed.dropLast()
    }
    return String(trimmed)
}

/// `replacingOccurrences(of:with:)` for a literal needle:
/// non-overlapping, left to right.
func replacingOccurrences<S: StringProtocol>(
    in text: S, of needle: String, with replacement: String
) -> String {
    guard !needle.isEmpty else { return String(text) }
    var result = ""
    var rest = text[...]
    while let range = rest.firstRange(of: needle) {
        result += rest[..<range.lowerBound]
        result += replacement
        rest = rest[range.upperBound...]
    }
    result += rest
    return result
}

/// `components(separatedBy:)` for a literal separator,
/// keeping empty pieces.
func components(
    of text: String, separatedBy separator: String
) -> [String] {
    var pieces: [String] = []
    var rest = text[...]
    while let range = rest.firstRange(of: separator) {
        pieces.append(String(rest[..<range.lowerBound]))
        rest = rest[range.upperBound...]
    }
    pieces.append(String(rest))
    return pieces
}

/// Strips `, line: N, nameID: M` annotations from an
/// `Expr.Kind` description, the one regular-expression
/// replacement the core used
/// (`, line: -?[0-9]+, nameID: -?[0-9]+`).
func strippingLineAndNameIDAnnotations(_ text: String) -> String {
    var result = ""
    var rest = text[...]
    while let range = rest.firstRange(of: ", line: ") {
        let tail = rest[range.upperBound...]
        var cursor = tail.startIndex
        func skipInteger() -> Bool {
            if cursor < tail.endIndex, tail[cursor] == "-" {
                cursor = tail.index(after: cursor)
            }
            let digitsStart = cursor
            while cursor < tail.endIndex, tail[cursor].isNumber {
                cursor = tail.index(after: cursor)
            }
            return cursor > digitsStart
        }
        let afterLine = cursor
        if skipInteger(),
           tail[cursor...].hasPrefix(", nameID: ") {
            cursor = tail.index(
                cursor, offsetBy: ", nameID: ".count)
            if skipInteger() {
                result += rest[..<range.lowerBound]
                rest = tail[cursor...]
                continue
            }
        }
        _ = afterLine
        result += rest[..<range.upperBound]
        rest = tail
    }
    result += rest
    return result
}

// MARK: - Files, executables, environment (POSIX)

/// `FileManager.fileExists(atPath:)`.
func fileExists(atPath path: String) -> Bool {
    access(path, F_OK) == 0
}

/// `FileManager.isExecutableFile(atPath:)`.
func isExecutableFile(atPath path: String) -> Bool {
    access(path, X_OK) == 0
}

/// A file's size and modification time, for cache
/// invalidation without re-reading it. Nil when the file
/// cannot be stat'ed (or on WASI, where callers fall back
/// to reading).
struct FileStamp: Equatable {
    let size: Int64
    let modifiedSeconds: Int64
    let modifiedNanoseconds: Int64
}

func fileStamp(atPath path: String) -> FileStamp? {
    #if os(WASI)
    return nil
    #else
    var info = stat()
    guard stat(path, &info) == 0 else { return nil }
    #if canImport(Darwin)
    let modified = info.st_mtimespec
    #else
    let modified = info.st_mtim
    #endif
    return FileStamp(
        size: Int64(info.st_size),
        modifiedSeconds: Int64(modified.tv_sec),
        modifiedNanoseconds: Int64(modified.tv_nsec))
    #endif
}

/// The first `count` bytes of the file at `path`, or nil
/// when it cannot be opened (the solver shebang sniff).
func readFileHead(atPath path: String, count: Int) -> [UInt8]? {
    guard let file = fopen(path, "rb") else { return nil }
    defer { fclose(file) }
    var bytes = [UInt8](repeating: 0, count: count)
    let read = bytes.withUnsafeMutableBytes { buffer in
        fread(buffer.baseAddress, 1, count, file)
    }
    return Array(bytes.prefix(read))
}

/// The whole file at `path` as UTF-8 text, or nil when it
/// cannot be read. Invalid UTF-8 is repaired, as
/// `String(contentsOfFile:encoding:)` would throw instead;
/// the JSON corners only ever read text a model wrote.
func readTextFile(atPath path: String) -> String? {
    guard let file = fopen(path, "rb") else { return nil }
    defer { fclose(file) }
    var bytes: [UInt8] = []
    var chunk = [UInt8](repeating: 0, count: 8192)
    while true {
        let read = chunk.withUnsafeMutableBytes { buffer in
            fread(buffer.baseAddress, 1, buffer.count, file)
        }
        if read > 0 {
            bytes += chunk.prefix(read)
        }
        if read < chunk.count {
            if ferror(file) != 0 { return nil }
            break
        }
    }
    return String(decoding: bytes, as: UTF8.self)
}

/// Writes `text` to `path`, truncating. Returns an error
/// description on failure, nil on success.
func writeTextFile(atPath path: String, text: String) -> String? {
    guard let file = fopen(path, "wb") else {
        return String(cString: strerror(errno))
    }
    defer { fclose(file) }
    let bytes = Array(text.utf8)
    let written = bytes.withUnsafeBytes { buffer in
        fwrite(buffer.baseAddress, 1, buffer.count, file)
    }
    guard written == bytes.count else {
        return String(cString: strerror(errno))
    }
    return nil
}

/// `FileManager.createDirectory(withIntermediateDirectories:)`,
/// best-effort: existing components are not an error.
func createDirectoryPath(_ path: String) {
    var prefix = path.hasPrefix("/") ? "/" : ""
    for component in path.split(separator: "/") {
        if !prefix.isEmpty, !prefix.hasSuffix("/") {
            prefix += "/"
        }
        prefix += component
        mkdir(prefix, 0o777)
    }
}

/// The process environment as a dictionary
/// (`ProcessInfo.processInfo.environment`).
func processEnvironment() -> [String: String] {
    #if canImport(Darwin)
    return ProcessInfo.processInfo.environment
    #elseif os(WASI)
    // wasip1 exposes no `environ` array; the only readers
    // are solver discovery (`PATH`, `$TLA_SMT_SOLVER`) and
    // the launch plan's environment, and no solver process
    // can spawn on WASI anyway, so the two keys discovery
    // reads, via `getenv`, are the whole dictionary.
    var environment: [String: String] = [:]
    for key in ["PATH", "TLA_SMT_SOLVER", "TLA_ISABELLE", "TLA_ZENON"] {
        if let value = getenv(key) {
            environment[key] = String(cString: value)
        }
    }
    return environment
    #else
    var environment: [String: String] = [:]
    var cursor = environ
    while let entry = cursor.pointee {
        let text = String(cString: entry)
        if let equals = text.firstIndex(of: "=") {
            environment[String(text[..<equals])] =
                String(text[text.index(after: equals)...])
        }
        cursor = cursor.advanced(by: 1)
    }
    return environment
    #endif
}

extension String {
    /// Zero-padded to four digits, for `\\uXXXX` JSON
    /// escapes (the `String(format:)` spelling).
    var paddedToFourHexDigits: String {
        count >= 4 ? self
            : String(repeating: "0", count: 4 - count) + self
    }
}
