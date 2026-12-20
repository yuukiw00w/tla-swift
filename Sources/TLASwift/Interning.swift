import Foundation

/// Name interning for the evaluator hot path (thirty-second
/// slice). Profiling the philosophers benchmark showed string
/// hashing and dictionary finds at roughly a fifth of CPU:
/// every identifier read hashed its name into a
/// `[String: Value]` environment and every operator call
/// hashed into `[String: AnalyzedOperator]`, with Swift's
/// seeded SipHash. A name is interned once to a small integer
/// id; an identifier or function-call `Expr` carries its id
/// from construction, so evaluation never hashes a name it
/// reads. Writes that only know a name (binders, parameters,
/// state variables) intern it here — one table lookup per
/// write, against many reads.
///
/// The table is process-global and monotonic: ids are never
/// reused or removed, so an id minted while parsing one model
/// stays valid for every later model in the process. That is
/// what lets `Expr` cache its id at construction without
/// knowing which model it will be checked in. The cost is a
/// table that grows with the distinct names a process ever
/// sees, which for a checker process is bounded by the models
/// it loads.
///
/// Scope is deliberately the hot path only. Boundaries that
/// are not per-state work — predicate-solver assignments and
/// solutions, refinement mappings, constant tables, code
/// generation, lint — keep string-keyed dictionaries and
/// convert where they enter evaluation.
enum NameInterner {
    private final class Table: @unchecked Sendable {
        let lock = NSLock()
        var ids: [String: Int] = [:]
        var names: [String] = []
    }

    private static let table = Table()

    static func id(for name: String) -> Int {
        table.lock.lock()
        defer { table.lock.unlock() }
        if let existing = table.ids[name] {
            return existing
        }
        let id = table.names.count
        table.ids[name] = id
        table.names.append(name)
        return id
    }

    static func name(for id: Int) -> String {
        table.lock.lock()
        defer { table.lock.unlock() }
        return table.names[id]
    }
}

/// The evaluation environment: the names in scope (state
/// variables, constants, action/operator parameters, binders)
/// and their values, keyed by interned name id.
///
/// Environments are small — a handful of entries — so entries
/// live in a flat list scanned linearly by integer id rather
/// than a hash table: no string hashing, no bucket array, and
/// copying an environment (binder and operator-call scopes do
/// this per element/call) copies a short array. Overwriting a
/// name replaces its entry in place, so a binder loop that
/// rebinds the same names does not grow the list; assigning
/// nil removes the entry, matching dictionary semantics.
struct Environment: Equatable, Sendable {
    struct Entry: Equatable, Sendable {
        let id: Int
        var value: Value
    }

    private(set) var entries: [Entry] = []

    init() {}

    init(_ dictionary: [String: Value]) {
        entries = dictionary.map {
            Entry(id: NameInterner.id(for: $0.key), value: $0.value)
        }
    }

    var isEmpty: Bool { entries.isEmpty }

    /// The string-keyed view, for boundaries that still speak
    /// dictionaries (solver assignments, trace records).
    var dictionary: [String: Value] {
        Dictionary(uniqueKeysWithValues: entries.map {
            (NameInterner.name(for: $0.id), $0.value)
        })
    }

    func value(forID id: Int) -> Value? {
        for entry in entries where entry.id == id {
            return entry.value
        }
        return nil
    }

    mutating func set(_ value: Value?, forID id: Int) {
        for index in entries.indices where entries[index].id == id {
            if let value {
                entries[index].value = value
            } else {
                entries.remove(at: index)
            }
            return
        }
        if let value {
            entries.append(Entry(id: id, value: value))
        }
    }

    subscript(name: String) -> Value? {
        get { value(forID: NameInterner.id(for: name)) }
        set { set(newValue, forID: NameInterner.id(for: name)) }
    }
}

extension Environment: ExpressibleByDictionaryLiteral {
    init(dictionaryLiteral elements: (String, Value)...) {
        self.init()
        for (name, value) in elements {
            self[name] = value
        }
    }
}

/// The operators in scope during evaluation, keyed by interned
/// name id. Unlike the environment this is a dictionary:
/// a model can declare many operators, and a call site reads
/// exactly one by the id its expression already carries.
/// Operator arguments (`f(_)`) bind by name during a call, so
/// the table is mutable; copying it for a call shares the
/// dictionary buffer until a binding is added, as before.
struct OperatorTable: Sendable {
    private var byID: [Int: AnalyzedOperator] = [:]

    init() {}

    init(_ operators: [AnalyzedOperator]) {
        byID = Dictionary(uniqueKeysWithValues: operators.map {
            (NameInterner.id(for: $0.name), $0)
        })
    }

    init(_ dictionary: [String: AnalyzedOperator]) {
        byID = Dictionary(uniqueKeysWithValues: dictionary.map {
            (NameInterner.id(for: $0.key), $0.value)
        })
    }

    subscript(id: Int) -> AnalyzedOperator? {
        get { byID[id] }
        set { byID[id] = newValue }
    }

    subscript(name: String) -> AnalyzedOperator? {
        get { byID[NameInterner.id(for: name)] }
        set { byID[NameInterner.id(for: name)] = newValue }
    }
}

extension OperatorTable: ExpressibleByDictionaryLiteral {
    init(
        dictionaryLiteral elements: (String, AnalyzedOperator)...
    ) {
        self.init()
        for (name, analyzedOperator) in elements {
            self[name] = analyzedOperator
        }
    }
}
