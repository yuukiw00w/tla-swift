/// The state-fingerprint store: deduplication by 128-bit
/// fingerprint instead of by retained identity key.
///
/// Before the thirty-first slice the search kept every state's
/// identity key (`[[Value]]`, the concrete state itself when no
/// VIEW or SYMMETRY applied, so each state was retained twice)
/// in hash buckets resolved by equality. This table keeps one
/// 128-bit fingerprint and the state index per distinct
/// identity — 20 bytes a state in a flat open-addressing array,
/// no per-state allocation — and treats fingerprint equality as
/// identity equality. The collision risk that buys is the one
/// documented on `StateFingerprint`: negligible at any state
/// count this checker can reach, and the same trade TLC makes
/// with 64-bit fingerprints.
///
/// The table is serial-commit state: workers compute
/// fingerprints, only the commit phase looks up and inserts, so
/// insertion order (and therefore state indices, parents, and
/// traces) is exactly the serial BFS order at any worker count.
struct FingerprintTable {
    private var his: [UInt64]
    private var los: [UInt64]
    /// State index per slot; -1 is an empty slot.
    private var indices: [Int32]
    private(set) var count = 0

    init(capacity: Int = 1024) {
        var size = 16
        while size < capacity { size <<= 1 }
        his = Array(repeating: 0, count: size)
        los = Array(repeating: 0, count: size)
        indices = Array(repeating: -1, count: size)
    }

    private var mask: Int { indices.count - 1 }

    private func slot(for fingerprint: StateFingerprint) -> Int {
        // Both halves feed the slot: the high half alone is the
        // old bucket hash, whose low bits the mix already
        // spreads, and folding the low half in keeps probe
        // sequences independent of the fingerprint's own
        // structure.
        Int(truncatingIfNeeded: fingerprint.hi ^ fingerprint.lo) & mask
    }

    func index(of fingerprint: StateFingerprint) -> Int? {
        var slot = slot(for: fingerprint)
        while true {
            let index = indices[slot]
            if index < 0 { return nil }
            if his[slot] == fingerprint.hi,
               los[slot] == fingerprint.lo {
                return Int(index)
            }
            slot = (slot + 1) & mask
        }
    }

    /// Inserts a fingerprint the caller has checked is absent
    /// (the search looks up before it inserts); inserting a
    /// present fingerprint updates its index.
    mutating func insert(
        _ fingerprint: StateFingerprint, index: Int
    ) {
        if (count + 1) * 10 > indices.count * 7 {
            grow()
        }
        var slot = slot(for: fingerprint)
        while true {
            if indices[slot] < 0 {
                his[slot] = fingerprint.hi
                los[slot] = fingerprint.lo
                indices[slot] = Int32(index)
                count += 1
                return
            }
            if his[slot] == fingerprint.hi,
               los[slot] == fingerprint.lo {
                indices[slot] = Int32(index)
                return
            }
            slot = (slot + 1) & mask
        }
    }

    private mutating func grow() {
        let oldHis = his
        let oldLos = los
        let oldIndices = indices
        his = Array(repeating: 0, count: oldIndices.count * 2)
        los = Array(repeating: 0, count: oldIndices.count * 2)
        indices = Array(repeating: -1, count: oldIndices.count * 2)
        count = 0
        for slot in oldIndices.indices where oldIndices[slot] >= 0 {
            insert(
                StateFingerprint(hi: oldHis[slot], lo: oldLos[slot]),
                index: Int(oldIndices[slot]))
        }
    }
}
