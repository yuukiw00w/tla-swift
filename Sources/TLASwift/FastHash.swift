/// A cheap structural hash for state identity, replacing
/// `Hasher` (SipHash with a per-process seed) on the search's
/// hottest path: every generated successor is hashed for the
/// dedup lookup, and the profile showed Hasher seeding and
/// finalising among the top costs. This is a plain FNV-style
/// mix over the value structure; it only has to agree with
/// `Value` equality (equal values hash equal) and spread well
/// enough for the bucket table — collisions are resolved by
/// equality, so correctness never depends on hash quality.
func fastValueHash(_ value: Value) -> UInt64 {
    var hash: UInt64 = 0xcbf2_9ce4_8422_2325
    mixValue(value, into: &hash)
    return hash
}

func fastStateHash(_ state: [Value]) -> UInt64 {
    var hash: UInt64 = 0xcbf2_9ce4_8422_2325
    mix(UInt64(state.count), into: &hash)
    for value in state {
        mixValue(value, into: &hash)
    }
    return hash
}

private func mix(_ word: UInt64, into hash: inout UInt64) {
    // splitmix64 finaliser on the word, folded in FNV-style, so
    // low-entropy words (small ints, tags) spread across the
    // bucket table's low bits too.
    var scrambled = word &+ 0x9e37_79b9_7f4a_7c15
    scrambled = (scrambled ^ (scrambled >> 30)) &* 0xbf58_476d_1ce4_e5b9
    scrambled = (scrambled ^ (scrambled >> 27)) &* 0x94d0_49bb_1331_11eb
    scrambled ^= scrambled >> 31
    hash ^= scrambled
    hash &*= 0x0000_0100_0000_01b3
}

private func mixString(_ string: String, into hash: inout UInt64) {
    mix(UInt64(string.utf8.count), into: &hash)
    for byte in string.utf8 {
        hash ^= UInt64(byte)
        hash &*= 0x0000_0100_0000_01b3
    }
}

private func mixValue(_ value: Value, into hash: inout UInt64) {
    switch value {
    case .int(let int):
        mix(1, into: &hash)
        mix(UInt64(bitPattern: Int64(int)), into: &hash)
    case .bool(let bool):
        mix(bool ? 3 : 2, into: &hash)
    case .string(let string):
        mix(4, into: &hash)
        mixString(string, into: &hash)
    case .enumeration(let typeName, let caseName):
        mix(5, into: &hash)
        mixString(typeName, into: &hash)
        mixString(caseName, into: &hash)
    case .dictionary(let entries):
        mix(6, into: &hash)
        mix(UInt64(entries.count), into: &hash)
        for entry in entries {
            mixValue(entry.key, into: &hash)
            mixValue(entry.value, into: &hash)
        }
    case .optional(let wrapped):
        mix(7, into: &hash)
        if let wrapped {
            mix(1, into: &hash)
            mixValue(wrapped, into: &hash)
        } else {
            mix(0, into: &hash)
        }
    case .array(let elements):
        mix(8, into: &hash)
        mix(UInt64(elements.count), into: &hash)
        for element in elements {
            mixValue(element, into: &hash)
        }
    case .set(let elements):
        mix(9, into: &hash)
        mix(UInt64(elements.count), into: &hash)
        for element in elements {
            mixValue(element, into: &hash)
        }
    case .modelValue(let name):
        mix(10, into: &hash)
        mixString(name, into: &hash)
    case .infiniteSet(let set):
        mix(11, into: &hash)
        mixInfiniteSet(set, into: &hash)
    }
}

private func mixInfiniteSet(_ set: InfiniteSet, into hash: inout UInt64) {
    switch set {
    case .nat:
        mix(1, into: &hash)
    case .int:
        mix(2, into: &hash)
    case .string:
        mix(3, into: &hash)
    case .seq(let inner):
        mix(4, into: &hash)
        mixValue(inner, into: &hash)
    case .subset(let inner):
        mix(5, into: &hash)
        mixValue(inner, into: &hash)
    case .functionSet(let domain, let codomain):
        mix(6, into: &hash)
        mixValue(domain, into: &hash)
        mixValue(codomain, into: &hash)
    case .recordSet(let fields):
        mix(7, into: &hash)
        mix(UInt64(fields.count), into: &hash)
        for field in fields {
            mixValue(field.key, into: &hash)
            mixValue(field.value, into: &hash)
        }
    case .product(let parts):
        mix(8, into: &hash)
        mix(UInt64(parts.count), into: &hash)
        for part in parts { mixValue(part, into: &hash) }
    case .union(let parts):
        mix(9, into: &hash)
        mix(UInt64(parts.count), into: &hash)
        for part in parts { mixValue(part, into: &hash) }
    case .intersection(let parts):
        mix(10, into: &hash)
        mix(UInt64(parts.count), into: &hash)
        for part in parts { mixValue(part, into: &hash) }
    case .difference(let left, let right):
        mix(11, into: &hash)
        mixValue(left, into: &hash)
        mixValue(right, into: &hash)
    case .interval(let low, let high):
        mix(12, into: &hash)
        mix(UInt64(bitPattern: Int64(low)), into: &hash)
        mix(UInt64(bitPattern: Int64(high)), into: &hash)
    case .any:
        mix(13, into: &hash)
    }
}
