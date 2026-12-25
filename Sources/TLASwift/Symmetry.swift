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
        return .dictionary(mapped.sorted {
            valueOrderKey($0.key) < valueOrderKey($1.key)
        })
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

/// The identity a state is deduplicated by: the least permuted
/// form of `base` (the state, or its view value as a one-element
/// list) over the symmetry permutations. With no permutations the
/// base itself is the identity.
func canonicalIdentity(
    of base: [Value], permutations: [Permutation]
) -> [Value] {
    guard !permutations.isEmpty else { return base }
    var best: [Value]?
    var bestKey: [UInt8] = []
    for permutation in permutations {
        let candidate = base.map { permuted($0, by: permutation) }
        // Byte sort keys, not interpolated strings:
        // SimplifiedFastPaxos canonicalises every
        // successor over its symmetry group.
        var key: [UInt8] = []
        for value in candidate {
            appendSortKey(value, into: &key)
            key.append(UInt8(ascii: ";"))
        }
        if best == nil || key.lexicographicallyPrecedes(bestKey) {
            best = candidate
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
