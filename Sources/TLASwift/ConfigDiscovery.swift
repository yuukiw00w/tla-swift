/// Config file discovery and watch-mode bookkeeping,
/// following TLC / tla-ts: a `.tla` module reads the
/// `.cfg` beside it (`Counter.tla` reads `Counter.cfg`)
/// unless `-config` names another, and a `.cfg` (or an
/// extensionless name) given as the input names its
/// model. The CLI prints which config it read and the
/// JSON output carries the discovery, so a sibling
/// `.cfg` never changes a verdict silently.
///
/// The pure pieces live here (Foundation-free, like the
/// rest of the core): the CLI supplies file existence
/// and contents, and watch mode reruns the command as a
/// child process when a snapshot changes.

/// Which `.cfg` a run reads, and where it came from.
public struct ConfigDiscovery: Equatable, Sendable {
    public enum Source: String, Equatable, Sendable {
        /// Named by `-config` (or given as the input).
        case explicit
        /// The sibling `.cfg` beside the model.
        case discovered
        /// No config: invariants and properties are
        /// inferred from the module.
        case none
    }

    public var path: String?
    public var source: Source

    public init(path: String?, source: Source) {
        self.path = path
        self.source = source
    }
}

/// The config for a model: an explicit `-config` wins
/// over the sibling `.cfg`, and is kept even when it
/// does not exist (reading it is then a file error,
/// never a silent fall back to the sibling).
public func discoverConfig(
    modelPath: String,
    explicitPath: String? = nil,
    fileExists: (String) -> Bool
) -> ConfigDiscovery {
    if let explicitPath {
        return ConfigDiscovery(
            path: explicitPath, source: .explicit)
    }
    for suffix in [".tla", ".swift"] where modelPath.hasSuffix(suffix) {
        let sibling = String(modelPath.dropLast(suffix.count))
            + ".cfg"
        if fileExists(sibling) {
            return ConfigDiscovery(
                path: sibling, source: .discovered)
        }
        return ConfigDiscovery(path: nil, source: .none)
    }
    return ConfigDiscovery(path: nil, source: .none)
}

/// The model an input path names: a `.tla` / `.swift`
/// file is itself, a `.cfg` names the sibling module
/// (`.tla` preferred over `.swift`, the TLC
/// convention), and an extensionless name gains
/// `.tla` / `.swift`. Anything else, or a `.cfg` /
/// extensionless name with no sibling module, is nil.
public func resolveModelPath(
    _ path: String,
    fileExists: (String) -> Bool
) -> String? {
    if path.hasSuffix(".tla") || path.hasSuffix(".swift") {
        return path
    }
    let base: String
    if path.hasSuffix(".cfg") {
        base = String(path.dropLast(".cfg".count))
    } else if path.split(separator: "/").last?
        .contains(".") == true {
        return nil
    } else {
        base = path
    }
    for suffix in [".tla", ".swift"] {
        if fileExists(base + suffix) {
            return base + suffix
        }
    }
    return nil
}

/// A content fingerprint of the watched files. Watch
/// mode polls snapshots and reruns on any change: an
/// edit, a deletion, a recreation, or a sibling module
/// appearing beside the model.
public struct WatchSnapshot: Equatable, Sendable {
    var fingerprints: [String: UInt64?]

    /// Paths whose fingerprint differs from `other`
    /// (including paths present on only one side),
    /// sorted for a deterministic report.
    public func changedPaths(
        comparedTo other: WatchSnapshot
    ) -> [String] {
        var changed: [String] = []
        for path in Set(fingerprints.keys)
            .union(other.fingerprints.keys)
        where fingerprints[path] != other.fingerprints[path] {
            changed.append(path)
        }
        return changed.sorted()
    }
}

/// Fingerprints `paths` by content (FNV-1a over the
/// UTF-8 bytes); `read` returns nil for a missing or
/// unreadable file, which fingerprints as absent.
public func watchSnapshot(
    paths: [String],
    read: (String) -> String?
) -> WatchSnapshot {
    var fingerprints: [String: UInt64?] = [:]
    for path in paths {
        guard let contents = read(path) else {
            fingerprints[path] = .some(nil)
            continue
        }
        var hash: UInt64 = 0xcbf2_9ce4_8422_2325
        for byte in contents.utf8 {
            hash ^= UInt64(byte)
            hash &*= 0x0000_0100_0000_01b3
        }
        fingerprints[path] = hash
    }
    return WatchSnapshot(fingerprints: fingerprints)
}

/// The arguments a watch-mode rerun passes to the child
/// process: the command as given, minus the watch
/// flags themselves. Values of other flags are kept
/// even when they look like watch values.
public func watchChildArguments(
    _ arguments: [String]
) -> [String] {
    var child: [String] = []
    var index = 0
    while index < arguments.count {
        let argument = arguments[index]
        if argument == "--watch" {
            index += 1
        } else if argument == "--watch-interval" {
            index += 2
        } else if argument.hasPrefix("--watch-interval=") {
            index += 1
        } else {
            child.append(argument)
            index += 1
        }
    }
    return child
}
