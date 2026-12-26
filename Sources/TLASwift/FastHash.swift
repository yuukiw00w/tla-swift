/// A cheap structural hash for state identity, replacing
/// `Hasher` (SipHash with a per-process seed) on the search's
/// hottest path: every generated successor is hashed for the
/// dedup lookup, and the profile showed Hasher seeding and
/// finalising among the top costs. This is a plain FNV-style
/// mix over the value structure; it only has to agree with
/// `Value` equality (equal values hash equal) and spread well
/// enough for the bucket table — collisions are resolved by
/// equality, so correctness never depends on hash quality.

/// The elements of a dictionary that is a sequence (keys
/// exactly 1...n), in index order, or nil. A tuple and the
/// equal function value are the same TLA+ value
/// (`valuesEqual` says so), so they must hash the same: the
/// alternating-bit Lose action rebuilds a queue as
/// `[j \in 1..Len(q)-1 |-> ...]` where Append built an
/// array, and hashing them apart explored each state twice.
func sequenceDictionaryElements(
    _ entries: [DictionaryEntry]
) -> [Value]? {
    if entries.isEmpty { return [] }
    // A sequence's keys are all ints; a record or
    // tuple-keyed function (GameOfLife's grid) fails on
    // the first key without allocating the element array
    // this check used to build per hash.
    guard case .int = entries[0].key else { return nil }
    var elements: [Value?] = Array(repeating: nil, count: entries.count)
    for entry in entries {
        guard case .int(let position) = entry.key,
              position >= 1, position <= entries.count,
              elements[position - 1] == nil else { return nil }
        elements[position - 1] = entry.value
    }
    return elements.map { $0! }
}

func fastValueHash(_ value: borrowing Value) -> UInt64 {
    var hash: UInt64 = 0xcbf2_9ce4_8422_2325
    mixValue(value, into: &hash)
    return hash
}

func fastStateHash(_ state: borrowing [Value]) -> UInt64 {
    var hash: UInt64 = 0xcbf2_9ce4_8422_2325
    mix(UInt64(state.count), into: &hash)
    for index in state.indices {
        mixValue(state[index], into: &hash)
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

/// Strings mix eight bytes at a time (little-endian chunks,
/// the tail zero-padded; the length is mixed first, so the
/// padding cannot alias a shorter string). The byte-at-a-time
/// FNV loop over every state string -- phase names, record
/// field names, model values -- was a visible slice of the
/// commit profile. The chunking is by byte position, so the
/// result does not depend on the string's storage.
private func mixString(_ string: String, into hash: inout UInt64) {
    mix(UInt64(string.utf8.count), into: &hash)
    forEachStringChunk(string) { chunk in
        hash ^= chunk
        hash &*= 0x0000_0100_0000_01b3
    }
}

private func forEachStringChunk(
    _ string: String, _ body: (UInt64) -> Void
) {
    let handled = string.utf8.withContiguousStorageIfAvailable {
        buffer -> Bool in
        var offset = 0
        while offset < buffer.count {
            var chunk: UInt64 = 0
            let end = min(offset + 8, buffer.count)
            for index in offset..<end {
                chunk |= UInt64(buffer[index])
                    << UInt64((index - offset) * 8)
            }
            body(chunk)
            offset = end
        }
        return true
    }
    if handled == true { return }
    var chunk: UInt64 = 0
    var shift: UInt64 = 0
    for byte in string.utf8 {
        chunk |= UInt64(byte) << shift
        shift += 8
        if shift == 64 {
            body(chunk)
            chunk = 0
            shift = 0
        }
    }
    if shift > 0 { body(chunk) }
}

private func mixValue(
    _ value: borrowing Value, into hash: inout UInt64
) {
    switch value {
    case .int(let int):
        mix(1, into: &hash)
        mix(UInt64(bitPattern: Int64(int)), into: &hash)
    case .bool(let bool):
        mix(bool ? 3 : 2, into: &hash)
    case .string(let string):
        mix(4, into: &hash)
        mixString(string, into: &hash)
    case .enumeration(let typeName, let caseName, let payloads):
        mix(5, into: &hash)
        mixString(typeName, into: &hash)
        mixString(caseName, into: &hash)
        for payload in payloads {
            mixValue(payload.value, into: &hash)
        }
    case .dictionary(let entries):
        if let elements = sequenceDictionaryElements(entries) {
            mix(8, into: &hash)
            mix(UInt64(elements.count), into: &hash)
            for index in elements.indices {
                mixValue(elements[index], into: &hash)
            }
        } else {
            // Entry order is not part of the value: combine
            // per-entry hashes order-independently.
            mix(6, into: &hash)
            mix(UInt64(entries.count), into: &hash)
            var combined: UInt64 = 0
            for entry in entries {
                var entryHash: UInt64 = 0xcbf2_9ce4_8422_2325
                mixValue(entry.key, into: &entryHash)
                mixValue(entry.value, into: &entryHash)
                combined ^= entryHash
                combined &+= entryHash &* 0x9e37_79b9_7f4a_7c15
            }
            mix(combined, into: &hash)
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
        for index in elements.indices {
            mixValue(elements[index], into: &hash)
        }
    case .set(let elements):
        mix(9, into: &hash)
        mix(UInt64(elements.count), into: &hash)
        for index in elements.indices {
            mixValue(elements[index], into: &hash)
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

/// A 128-bit fingerprint of a state (or of a state's identity
/// key): two independent 64-bit structural mixes in one
/// traversal. The high half is exactly `fastStateHash`, so a
/// fingerprint only ever refines the old bucket key; the low
/// half runs the same traversal with different seeds, scramble
/// constants, and FNV prime, so the halves fail independently.
///
/// The fingerprint store (FingerprintStore.swift) treats
/// fingerprint equality as identity equality, as TLC treats its
/// 64-bit fingerprints: two distinct identities with the same
/// 128-bit fingerprint would be merged and one of them left
/// unexplored. By the birthday bound that needs on the order of
/// 2^64 distinct states to become likely; at a billion states
/// the probability is about 10^-21, and at the benchmark scale
/// (282,251 states) about 10^-28. That is the documented price
/// of not retaining every identity key; verdicts and traces are
/// otherwise identical to the retaining search.
struct StateFingerprint: Equatable, Hashable, Sendable {
    var hi: UInt64
    var lo: UInt64
}

func stateFingerprint(
    of state: borrowing [Value]
) -> StateFingerprint {
    var mixer = FingerprintMixer()
    mixer.mix(UInt64(state.count))
    for index in state.indices {
        mixer.mixValue(state[index])
    }
    return StateFingerprint(hi: mixer.hi, lo: mixer.lo)
}

/// A 128-bit fingerprint of an operator call's memo key:
/// its argument values plus the environment values of
/// the free names its body reads (nil where a name is
/// unbound, a definition name). The state-memo cache
/// (slice 136) treats fingerprint equality as key
/// equality, with the same documented collision risk as
/// the state fingerprint store: a collision would serve
/// one call's value for another, at a probability that
/// needs on the order of 2^64 distinct keys to become
/// likely.
func memoFingerprint(
    arguments: [Value], relevant: [Value?]
) -> StateFingerprint {
    var mixer = FingerprintMixer()
    mixer.mix(UInt64(arguments.count))
    for index in arguments.indices {
        mixer.mixValue(arguments[index])
    }
    mixer.mix(UInt64(relevant.count))
    for index in relevant.indices {
        if let value = relevant[index] {
            mixer.mix(1)
            mixer.mixValue(value)
        } else {
            mixer.mix(0)
        }
    }
    return StateFingerprint(hi: mixer.hi, lo: mixer.lo)
}

/// One traversal updating both halves. The `hi` operations are
/// byte-for-byte the `mix` / `mixString` / `mixValue` above.
private struct FingerprintMixer {
    var hi: UInt64 = 0xcbf2_9ce4_8422_2325
    var lo: UInt64 = 0x8422_2325_cbf2_9ce4

    mutating func mix(_ word: UInt64) {
        var scrambled = word &+ 0x9e37_79b9_7f4a_7c15
        scrambled = (scrambled ^ (scrambled >> 30)) &* 0xbf58_476d_1ce4_e5b9
        scrambled = (scrambled ^ (scrambled >> 27)) &* 0x94d0_49bb_1331_11eb
        scrambled ^= scrambled >> 31
        hi ^= scrambled
        hi &*= 0x0000_0100_0000_01b3

        var other = word &+ 0x632b_e59b_d35d_2c47
        other = (other ^ (other >> 29)) &* 0x9fb2_1c65_1e98_df25
        other = (other ^ (other >> 32)) &* 0x2545_f491_4f6c_dd1d
        other ^= other >> 28
        lo ^= other
        lo &*= 0x0000_0100_0000_01c3
    }

    mutating func mixString(_ string: String) {
        mix(UInt64(string.utf8.count))
        // The hi half performs exactly the free `mixString`
        // operations per chunk, so `hi` stays `fastStateHash`.
        forEachStringChunk(string) { chunk in
            hi ^= chunk
            hi &*= 0x0000_0100_0000_01b3
            lo ^= chunk &+ 0x9e37_79b9_7f4a_7c15
            lo &*= 0x0000_0100_0000_01c3
        }
    }

    mutating func mixValue(_ value: borrowing Value) {
        switch value {
        case .int(let int):
            mix(1)
            mix(UInt64(bitPattern: Int64(int)))
        case .bool(let bool):
            mix(bool ? 3 : 2)
        case .string(let string):
            mix(4)
            mixString(string)
        case .enumeration(let typeName, let caseName, let payloads):
            mix(5)
            mixString(typeName)
            mixString(caseName)
            for payload in payloads {
                mixValue(payload.value)
            }
        case .dictionary(let entries):
            if let elements = sequenceDictionaryElements(entries) {
                mix(8)
                mix(UInt64(elements.count))
                for index in elements.indices {
                    mixValue(elements[index])
                }
            } else {
                mix(6)
                mix(UInt64(entries.count))
                var combinedHi: UInt64 = 0
                var combinedLo: UInt64 = 0
                for entry in entries {
                    var entryMixer = FingerprintMixer()
                    entryMixer.mixValue(entry.key)
                    entryMixer.mixValue(entry.value)
                    combinedHi ^= entryMixer.hi
                    combinedHi &+= entryMixer.hi &* 0x9e37_79b9_7f4a_7c15
                    combinedLo ^= entryMixer.lo
                    combinedLo &+= entryMixer.lo &* 0x9e37_79b9_7f4a_7c15
                }
                mix(combinedHi)
                mix(combinedLo)
            }
        case .optional(let wrapped):
            mix(7)
            if let wrapped {
                mix(1)
                mixValue(wrapped)
            } else {
                mix(0)
            }
        case .array(let elements):
            mix(8)
            mix(UInt64(elements.count))
            for index in elements.indices {
                mixValue(elements[index])
            }
        case .set(let elements):
            mix(9)
            mix(UInt64(elements.count))
            for index in elements.indices {
                mixValue(elements[index])
            }
        case .modelValue(let name):
            mix(10)
            mixString(name)
        case .infiniteSet(let set):
            mix(11)
            mixInfiniteSet(set)
        }
    }

    mutating func mixInfiniteSet(_ set: InfiniteSet) {
        switch set {
        case .nat:
            mix(1)
        case .int:
            mix(2)
        case .string:
            mix(3)
        case .seq(let inner):
            mix(4)
            mixValue(inner)
        case .subset(let inner):
            mix(5)
            mixValue(inner)
        case .functionSet(let domain, let codomain):
            mix(6)
            mixValue(domain)
            mixValue(codomain)
        case .recordSet(let fields):
            mix(7)
            mix(UInt64(fields.count))
            for field in fields {
                mixValue(field.key)
                mixValue(field.value)
            }
        case .product(let parts):
            mix(8)
            mix(UInt64(parts.count))
            for part in parts { mixValue(part) }
        case .union(let parts):
            mix(9)
            mix(UInt64(parts.count))
            for part in parts { mixValue(part) }
        case .intersection(let parts):
            mix(10)
            mix(UInt64(parts.count))
            for part in parts { mixValue(part) }
        case .difference(let left, let right):
            mix(11)
            mixValue(left)
            mixValue(right)
        case .interval(let low, let high):
            mix(12)
            mix(UInt64(bitPattern: Int64(low)))
            mix(UInt64(bitPattern: Int64(high)))
        case .any:
            mix(13)
        }
    }
}
