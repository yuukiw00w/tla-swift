/// Symmetry reduction and view identity: how a generated state is
/// recognised as one already seen.
///
/// TLC fingerprints a state by its VIEW value when a view is given,
/// and by the least fingerprint over the SYMMETRY permutations
/// otherwise (the view value itself is permuted when both are
/// given). The permutation set is closed under composition:
/// the German protocol's `Permutations(NODE) \union
/// Permutations(DATA)` identifies states up to a node
/// permutation and a data permutation applied together, which
/// is the only reading under which its recorded distinct-state
/// count (852) holds. A merged
/// successor counts as seen: it is not explored and its invariant
/// is not checked (the corpus cases in checker/view and
/// checker/symmetry pin this down).

/// One permutation as a mapping, the shape a TLA+ permutation
/// function evaluates to. Values outside the mapping are fixed.
typealias Permutation = [DictionaryEntry]

/// The most permutations a symmetry may carry. Canonicalising a
/// state applies every permutation, so the cap is a performance
/// bound with a clear error past it (7! = 5040 fits).
let symmetryPermutationLimit = 10_000

/// Every permutation of `values`, as mappings. The caller caps the
/// count; this enumerates factorially.
func allPermutations(of values: [Value]) -> [Permutation] {
    func permutations(_ rest: [Value]) -> [[Value]] {
        guard let first = rest.first else { return [[]] }
        return permutations(Array(rest.dropFirst())).flatMap { tail in
            (0...tail.count).map { index in
                var result = tail
                result.insert(first, at: index)
                return result
            }
        }
    }
    return permutations(values).map { permuted in
        zip(values, permuted).map { DictionaryEntry(key: $0, value: $1) }
    }
}

/// A value with a permutation applied everywhere a model value (or
/// a Swift enum case) can hide: dictionary keys and values, set
/// elements (re-canonicalised), sequence elements, optionals.
/// Dictionary entries are re-sorted by permuted key, so a function
/// whose domain was permuted compares equal to the same function
/// written in canonical order.
func permuted(_ value: Value, by permutation: Permutation) -> Value {
    if let entry = permutation.first(where: { $0.key == value }) {
        return entry.value
    }
    switch value {
    case .dictionary(let entries):
        let mapped = entries.map {
            DictionaryEntry(
                key: permuted($0.key, by: permutation),
                value: permuted($0.value, by: permutation)
            )
        }
        // Scalar keys sort by the scalar itself, as in
        // `sortedDictionaryEntries`; building a valueOrderKey
        // string per comparison dominated SimplifiedFastPaxos
        // canonicalisation (144 permutations per successor).
        return .dictionary(sortedDictionaryEntries(mapped))
    case .optional(let wrapped):
        return .optional(wrapped.map { permuted($0, by: permutation) })
    case .array(let elements):
        return .array(elements.map { permuted($0, by: permutation) })
    case .set(let elements):
        return .set(canonicalSetElements(
            elements.map { permuted($0, by: permutation) }
        ))
    case .enumeration(let typeName, let caseName, let payloads):
        // A payload can hide a symmetric enum's case.
        return .enumeration(
            typeName: typeName, caseName: caseName,
            payloads: payloads.map {
                EnumPayloadValue(
                    label: $0.label,
                    value: permuted($0.value, by: permutation))
            })
    case .int, .bool, .string, .modelValue, .infiniteSet:
        return value
    }
}

/// A deterministic total order on values, for choosing the least
/// permuted form as a state's identity. Type-tagged and structural,
/// so distinct values never share a key.
func valueOrderKey(_ value: Value) -> String {
    switch value {
    case .bool(let bool):
        return "0\(bool ? 1 : 0)"
    case .int(let int):
        // Sign bucket plus complemented zero-padded magnitude, so
        // numeric order survives string comparison.
        let magnitude = String(int.magnitude)
        let padded = String(repeating: "0", count: max(0, 20 - magnitude.count))
            + magnitude
        return int < 0
            ? "10" + padded.map { String(9 - Int(String($0))!) }.joined()
            : "11" + padded
    case .string(let string):
        return "2\(string.count):\(string)"
    case .enumeration(let typeName, let caseName, let payloads):
        return "3\(typeName).\(caseName)("
            + payloads.map { valueOrderKey($0.value) }
                .joined(separator: ",") + ")"
    case .modelValue(let name):
        return "4\(name)"
    case .optional(let wrapped):
        return wrapped.map { "5" + valueOrderKey($0) } ?? "5"
    case .array(let elements):
        return "6[\(elements.map(valueOrderKey).joined(separator: ","))]"
    case .set(let elements):
        return "7{\(elements.map(valueOrderKey).joined(separator: ","))}"
    case .dictionary(let entries):
        let body = entries
            .map { "\(valueOrderKey($0.key))->\(valueOrderKey($0.value))" }
            .joined(separator: ",")
        return "8[\(body)]"
    case .infiniteSet(let set):
        return "9\(set)"
    }
}

/// A permutation with its lookup table built once, so
/// canonicalising every successor does not rebuild it (or
/// scan the entry list per leaf value).
struct PreparedPermutation {
    let entries: Permutation
    let lookup: [Value: Value]
    /// Kinds of the lookup keys, so a node whose kind no
    /// key has skips the dictionary probe (hashing every
    /// node of every candidate dominated the profile;
    /// symmetry keys are usually model values only).
    let keyKinds: Set<Int>

    init(_ entries: Permutation) {
        self.entries = entries
        var lookup: [Value: Value] = [:]
        var keyKinds: Set<Int> = []
        for entry in entries {
            keyKinds.insert(valueKindTag(entry.key))
            if lookup[entry.key] == nil {
                lookup[entry.key] = entry.value
            }
        }
        self.lookup = lookup
        self.keyKinds = keyKinds
    }
}

func valueKindTag(_ value: Value) -> Int {
    switch value {
    case .bool: return 0
    case .int: return 1
    case .string: return 2
    case .enumeration: return 3
    case .optional: return 4
    case .modelValue: return 5
    case .infiniteSet: return 6
    case .set: return 7
    case .array: return 8
    case .dictionary: return 9
    }
}

/// The sort key of `permuted(value, by:)` without building
/// the permuted value: canonicalisation compares every
/// permutation's key but keeps only the least candidate, so
/// building 143 of 144 candidates (SimplifiedFastPaxos'
/// group) was pure waste. Mirrors `appendSortKey` over the
/// permuted form, including dictionary entries re-sorted by
/// permuted key and set elements re-canonicalised (sorted
/// by key, duplicates dropped).
func appendPermutedSortKey(
    _ value: Value, by permutation: PreparedPermutation,
    into key: inout [UInt8]
) {
    if permutation.keyKinds.contains(valueKindTag(value)),
       let mapped = permutation.lookup[value] {
        appendSortKey(mapped, into: &key)
        return
    }
    switch value {
    case .dictionary(let entries):
        key.append(UInt8(ascii: "7"))
        appendPaddedCountForSymmetry(entries.count, into: &key)
        var keyed: [(key: [UInt8], value: [UInt8])] = []
        keyed.reserveCapacity(entries.count)
        for entry in entries {
            var entryKey: [UInt8] = []
            entryKey.reserveCapacity(64)
            appendPermutedSortKey(
                entry.key, by: permutation, into: &entryKey)
            var entryValue: [UInt8] = []
            entryValue.reserveCapacity(128)
            appendPermutedSortKey(
                entry.value, by: permutation, into: &entryValue)
            keyed.append((entryKey, entryValue))
        }
        keyed.sort { $0.key.lexicographicallyPrecedes($1.key) }
        for (index, entry) in keyed.enumerated() {
            if index > 0 { key.append(UInt8(ascii: ",")) }
            key.append(contentsOf: entry.key)
            key.append(UInt8(ascii: ":"))
            key.append(contentsOf: entry.value)
        }
    case .set(let elements):
        var elementKeys: [[UInt8]] = []
        elementKeys.reserveCapacity(elements.count)
        for element in elements {
            var elementKey: [UInt8] = []
            elementKey.reserveCapacity(128)
            appendPermutedSortKey(
                element, by: permutation, into: &elementKey)
            elementKeys.append(elementKey)
        }
        elementKeys.sort { $0.lexicographicallyPrecedes($1) }
        var unique: [[UInt8]] = []
        for elementKey in elementKeys where unique.last != elementKey {
            unique.append(elementKey)
        }
        key.append(UInt8(ascii: "5"))
        appendPaddedCountForSymmetry(unique.count, into: &key)
        for (index, elementKey) in unique.enumerated() {
            if index > 0 { key.append(UInt8(ascii: ",")) }
            key.append(contentsOf: elementKey)
        }
    case .array(let elements):
        key.append(UInt8(ascii: "6"))
        appendPaddedCountForSymmetry(elements.count, into: &key)
        for (index, element) in elements.enumerated() {
            if index > 0 { key.append(UInt8(ascii: ",")) }
            appendPermutedSortKey(
                element, by: permutation, into: &key)
        }
    case .optional(let wrapped):
        key.append(UInt8(ascii: "4"))
        if let wrapped {
            appendPermutedSortKey(
                wrapped, by: permutation, into: &key)
        }
    case .enumeration(let typeName, let caseName, let payloads):
        key.append(UInt8(ascii: "3"))
        key.append(contentsOf: typeName.utf8)
        key.append(UInt8(ascii: "."))
        key.append(contentsOf: caseName.utf8)
        key.append(UInt8(ascii: "("))
        for (index, payload) in payloads.enumerated() {
            if index > 0 { key.append(UInt8(ascii: ",")) }
            appendPermutedSortKey(
                payload.value, by: permutation, into: &key)
        }
        key.append(UInt8(ascii: ")"))
    case .int, .bool, .string, .modelValue, .infiniteSet:
        appendSortKey(value, into: &key)
    }
}

/// `appendSortKey`'s padded count, mirrored here because
/// that helper is private to AST.swift.
private func appendPaddedCountForSymmetry(
    _ count: Int, into key: inout [UInt8]
) {
    var digits: [UInt8] = []
    var remaining = count
    repeat {
        digits.append(UInt8(remaining % 10))
        remaining /= 10
    } while remaining > 0
    for _ in digits.count..<10 {
        key.append(UInt8(ascii: "0"))
    }
    for digit in digits.reversed() {
        key.append(UInt8(ascii: "0") + digit)
    }
}

/// The identity a state is deduplicated by: the least permuted
/// form of `base` (the state, or its view value as a one-element
/// list) over the symmetry permutations. With no permutations the
/// base itself is the identity.
func canonicalIdentity(
    of base: [Value], permutations: [Permutation]
) -> [Value] {
    canonicalIdentity(
        of: base,
        permutations: permutations.map(PreparedPermutation.init))
}

func canonicalIdentity(
    of base: [Value], permutations: [PreparedPermutation]
) -> [Value] {
    guard !permutations.isEmpty else { return base }
    var best: [Value]?
    var bestKey: [UInt8] = []
    var key: [UInt8] = []
    key.reserveCapacity(2048)
    for permutation in permutations {
        // Compare the candidate's key without building the
        // candidate; abandon it as soon as a prefix is
        // already greater than the best key's.
        key.removeAll(keepingCapacity: true)
        var abandoned = false
        for value in base {
            appendPermutedSortKey(
                value, by: permutation, into: &key)
            key.append(UInt8(ascii: ";"))
            if best != nil {
                // Abandon once a prefix byte is already
                // greater than the best key's at the first
                // differing position.
                for index in 0..<min(key.count, bestKey.count)
                where key[index] != bestKey[index] {
                    if key[index] > bestKey[index] {
                        abandoned = true
                    }
                    break
                }
                if abandoned { break }
            }
        }
        if abandoned { continue }
        if best == nil || key.lexicographicallyPrecedes(bestKey) {
            best = base.map { permuted($0, by: permutation.entries) }
            bestKey = key
        }
    }
    return best ?? base
}

/// The group generated by a set of permutations: closure
/// under composition, identity included, fixed points
/// dropped. Nil past the permutation limit.
func symmetryGroupClosure(
    of permutations: [Permutation]
) -> [Permutation]? {
    func normalized(_ permutation: Permutation) -> Permutation {
        var seen: Set<Value> = []
        return permutation.filter {
            $0.key != $0.value && seen.insert($0.key).inserted
        }.sorted { valueOrderKey($0.key) < valueOrderKey($1.key) }
    }
    func compose(
        _ first: Permutation, _ second: Permutation
    ) -> Permutation {
        // Apply first, then second.
        var keys: [Value] = []
        for entry in first + second where !keys.contains(entry.key) {
            keys.append(entry.key)
        }
        return normalized(keys.map { key in
            let middle = first.first { $0.key == key }?.value ?? key
            let value = second.first { $0.key == middle }?.value
                ?? middle
            return DictionaryEntry(key: key, value: value)
        })
    }
    var group: [Permutation] = [[]]
    var seen: Set<String> = [""]
    func key(of permutation: Permutation) -> String {
        permutation.map {
            "\(valueOrderKey($0.key))->\(valueOrderKey($0.value))"
        }.joined(separator: ",")
    }
    var frontier = permutations.map(normalized)
    while !frontier.isEmpty {
        var next: [Permutation] = []
        for permutation in frontier
        where seen.insert(key(of: permutation)).inserted {
            group.append(permutation)
            if group.count > symmetryPermutationLimit { return nil }
            next.append(permutation)
        }
        frontier = next.flatMap { added in
            group.map { compose($0, added) }
                + group.map { compose(added, $0) }
        }
    }
    return group
}
