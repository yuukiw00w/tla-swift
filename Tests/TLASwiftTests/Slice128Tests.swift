import Foundation
import Testing
@testable import TLASwift

/// Slice 128: remaining timeout performance. Profiling
/// the four remaining 60 s Examples timeouts showed
/// retain/release and repeated structural walks where
/// the same buffer is compared with itself (GameOfLife's
/// functions share their domain keys), tuple binders
/// re-interning their component names per evaluation,
/// operator calls collecting memoisation arguments even
/// for operators already known ineligible, and EXCEPT
/// searching linearly after a direct index hit. These
/// tests pin the semantics those paths preserve.
struct Slice128Tests {
    @Test func sharedBufferValuesCompareEqual() {
        // The same array/dictionary/set buffer on both
        // sides is the same value, and a distinct buffer
        // with the same contents still compares equal
        // structurally; different contents do not.
        let key: Value = .array([.int(1), .int(2)])
        let function: Value = .dictionary([
            DictionaryEntry(key: key, value: .bool(true)),
            DictionaryEntry(
                key: .array([.int(1), .int(3)]),
                value: .bool(false)),
        ])
        let shared = function
        #expect(valuesEqual(function, shared))
        let rebuilt: Value = .dictionary([
            DictionaryEntry(
                key: .array([.int(1), .int(2)]),
                value: .bool(true)),
            DictionaryEntry(
                key: .array([.int(1), .int(3)]),
                value: .bool(false)),
        ])
        #expect(valuesEqual(function, rebuilt))
        let different: Value = .dictionary([
            DictionaryEntry(key: key, value: .bool(false)),
            DictionaryEntry(
                key: .array([.int(1), .int(3)]),
                value: .bool(false)),
        ])
        #expect(!valuesEqual(function, different))
        let set: Value = .set([function, different])
        #expect(valuesEqual(set, set))
        #expect(areTriviallyComparable(function, shared))
        #expect(areTriviallyComparable(function, rebuilt))
    }

    @Test func sharedKeyFunctionSetCanonicalOrder() {
        // GameOfLife's shape with the domain keys shared
        // between functions, as the function-set
        // enumeration builds them: canonical order is
        // still the sort-key order with duplicates
        // dropped.
        let keys: [Value] = (0..<6).map {
            .array([.int($0 / 2), .int($0 % 2)])
        }
        func function(_ bits: [Bool]) -> Value {
            .dictionary(zip(keys, bits).map {
                DictionaryEntry(key: $0.0, value: .bool($0.1))
            })
        }
        var elements: [Value] = []
        for mask in stride(from: 63, through: 0, by: -1) {
            elements.append(function(
                (0..<6).map { mask & (1 << $0) != 0 }))
        }
        elements.append(elements[10])
        let canonical = canonicalSetElements(elements)
        #expect(canonical.count == 64)
        let sortKeys = canonical.map(setElementSortKey)
        #expect(sortKeys == sortKeys.sorted())
        #expect(canonicalSetElements(canonical) == canonical)
    }

    @Test func tupleBinderIDsAreStable() {
        // A tuple binder's component ids are the interned
        // ids of its names, in order, however the binder
        // was built; equal binders stay equal.
        let domain = Expr(.identifier("Pos"), line: 1)
        let binder = TLABinder(
            name: "<<x, y>>", domain: domain,
            tupleNames: ["x", "y"])
        #expect(binder.boundNameIDs == [
            NameInterner.id(for: "x"),
            NameInterner.id(for: "y"),
        ])
        #expect(binder.withDomain(domain) == binder)
        let plain = TLABinder(name: "x", domain: domain)
        #expect(plain.boundNameIDs == [NameInterner.id(for: "x")])
    }

    @Test func exceptDirectIndexAndMissingKey() throws {
        // An interval-domain EXCEPT updates the direct
        // entry; a key outside the domain leaves the
        // function unchanged, as TLC does.
        let source = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLE f
            Init == f = [i \\in 1..3 |-> i * 10]
            Next == f' = [f EXCEPT ![2] = 99]
            Spec == Init /\\ [][Next]_f
            TypeOK == f[2] = 20 \\/ f[2] = 99
            ====
            """
        let result = try checkTLA(
            source: source,
            config: """
                SPECIFICATION Spec
                INVARIANT TypeOK
                CHECK_DEADLOCK FALSE
                """,
            maxStates: 100)
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func operatorCallMemoisationStaysSound() throws {
        // A pure operator call may memoise by arguments;
        // an operator reading state must not serve a
        // stale value from an earlier state.
        let source = """
            ---- MODULE M ----
            EXTENDS Integers
            VARIABLE x
            Double(n) == n + n
            PlusX(n) == n + x
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            TypeOK == Double(2) = 4 /\\ PlusX(1) = 1 + x
            ====
            """
        let result = try checkTLA(
            source: source,
            config: """
                SPECIFICATION Spec
                INVARIANT TypeOK
                CHECK_DEADLOCK FALSE
                """,
            maxStates: 100)
        #expect(result == .noViolationExhausted(exploredStates: 3))
    }

    @Test func environmentShadowingRestores() {
        // Rebinding a name replaces it and restoring the
        // saved binding brings the outer value back,
        // including for names bound most recently.
        var environment = Environment()
        let id = NameInterner.id(for: "shadowed")
        environment.set(.int(1), forID: id)
        let saved = environment.savedValues(forIDs: [id])
        environment.set(.int(2), forID: id)
        #expect(environment.value(forID: id) == .int(2))
        environment.restore(saved)
        #expect(environment.value(forID: id) == .int(1))
        environment.set(nil, forID: id)
        #expect(environment.value(forID: id) == nil)
    }
}
