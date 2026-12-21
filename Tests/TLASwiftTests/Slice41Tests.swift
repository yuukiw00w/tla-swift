import Testing
@testable import TLASwift

/// Forty-first slice: shrink `Value`. The two-`String`
/// enumeration payload is the widest case and sets the stride of
/// every value copy, array element, dictionary entry, and state;
/// boxing that payload should leave the 16-byte string/array
/// payloads as the widest cases. These tests pin the layout and
/// the semantics the representation change must not move:
/// equality, hashing, canonical ordering, and fingerprints.
struct Slice41Tests {
    @Test func valueLayoutIsCompact() {
        #expect(MemoryLayout<Value>.size <= 24)
        #expect(MemoryLayout<Value>.stride <= 24)
        #expect(MemoryLayout<DictionaryEntry>.stride <= 48)
    }

    @Test func enumerationSemanticsAreUnchanged() {
        let alice = Value.enumeration(typeName: "Account", caseName: "alice")
        let sameAlice = Value.enumeration(
            typeName: "Account", caseName: "alice")
        let bob = Value.enumeration(typeName: "Account", caseName: "bob")
        let otherAlice = Value.enumeration(
            typeName: "User", caseName: "alice")

        #expect(alice == sameAlice)
        #expect(alice != bob)
        #expect(alice != otherAlice)
        #expect(alice.hashValue == sameAlice.hashValue)
        #expect(fastValueHash(alice) == fastValueHash(sameAlice))
        #expect(
            stateFingerprint(of: [alice, .int(2)])
                == stateFingerprint(of: [sameAlice, .int(2)]))
        #expect(
            stateFingerprint(of: [alice, .int(2)])
                != stateFingerprint(of: [bob, .int(2)]))
        #expect(alice.description == ".alice")
    }

    @Test func enumerationDictionaryWorkersAgree() throws {
        let source = """
            enum Account { case alice, bob }
            var balances: [Account: Int] = [.alice: 2, .bob: 2]
            func transfer(from: Account, to: Account, amount: Int) {
                guard amount > 0 else { return }
                guard balances[from] >= amount else { return }
                balances[from] -= amount
                balances[to] += amount
            }
            func noOverdraft() -> Bool {
                balances[.alice] >= 0 && balances[.bob] >= 0
            }
            """
        var oneWorker = CheckOptions()
        oneWorker.workers = 1
        var twoWorkers = CheckOptions()
        twoWorkers.workers = 2
        let serial = try check(
            source: source, moduleName: "Bank",
            maxStates: 100_000, options: oneWorker)
        let parallel = try check(
            source: source, moduleName: "Bank",
            maxStates: 100_000, options: twoWorkers)
        #expect(serial == parallel)
        guard case .noViolationExhausted = serial else {
            Issue.record("expected exhausted, got \(serial)")
            return
        }
    }
}
