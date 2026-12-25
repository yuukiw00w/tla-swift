import Foundation
import Testing
@testable import TLASwift

/// Slice 118: evaluator-level performance. Profiles of the
/// five remaining Examples timeouts (MCCRDT, GameOfLife,
/// SlidingPuzzles, TransitiveClosure, YoYoAllGraphs) and the
/// benchmarks show retain/release traffic, `Hasher` seeding
/// and SipHash combining inside `Value`'s synthesised
/// `Hashable`, name interning under a lock on captured
/// binding installation, and name collection
/// (`collectNames` into string sets) per LET / operator
/// argument. These tests pin the semantics the
/// optimisations must preserve.
struct Slice118Tests {
    // MARK: Value hashing

    @Test func valueHashingKeepsSetAndDictionarySemantics() {
        // Exact duplicates merge in a Set; distinct values,
        // including cross-representation spellings that
        // `valuesEqual` identifies but `==` does not, stay
        // distinct entries exactly as before.
        let record: Value = .dictionary([
            DictionaryEntry(key: .string("type"),
                            value: .string("prepare")),
            DictionaryEntry(key: .string("rm"), value: .int(3)),
        ])
        let sameRecord: Value = .dictionary([
            DictionaryEntry(key: .string("type"),
                            value: .string("prepare")),
            DictionaryEntry(key: .string("rm"), value: .int(3)),
        ])
        let reordered: Value = .dictionary([
            DictionaryEntry(key: .string("rm"), value: .int(3)),
            DictionaryEntry(key: .string("type"),
                            value: .string("prepare")),
        ])
        #expect(Set([record, sameRecord]).count == 1)
        #expect(Set([record, reordered]).count == 2)
        // A tuple and the equal function are distinct Set
        // entries (canonicalisation merges them, hashing
        // does not).
        let tuple: Value = .array([.int(1), .int(2)])
        let function: Value = .dictionary([
            DictionaryEntry(key: .int(1), value: .int(1)),
            DictionaryEntry(key: .int(2), value: .int(2)),
        ])
        #expect(Set([tuple, function]).count == 2)
        // Values as dictionary keys round-trip, including
        // nested sets, optionals, enums, and model values
        // that share a spelling with a string.
        var table: [Value: Int] = [:]
        table[.set([.int(1), .int(2)])] = 1
        table[.optional(.int(3))] = 2
        table[.optional(nil)] = 3
        table[.enumeration(typeName: "Phase", caseName: "down")] = 4
        table[.modelValue("down")] = 5
        table[.string("down")] = 6
        table[record] = 7
        #expect(table[.set([.int(1), .int(2)])] == 1)
        #expect(table[.optional(.int(3))] == 2)
        #expect(table[.optional(nil)] == 3)
        #expect(table[.enumeration(
            typeName: "Phase", caseName: "down")] == 4)
        #expect(table[.modelValue("down")] == 5)
        #expect(table[.string("down")] == 6)
        #expect(table[sameRecord] == 7)
        #expect(table[reordered] == nil)
        // Equal values hash equal, whatever the shape.
        let values: [Value] = [
            .int(-3), .bool(true), .string("x"), record,
            .array([.set([.int(1)]), .optional(nil)]),
            .set([.array([.int(0), .int(1)])]),
        ]
        for value in values {
            var first = Hasher()
            value.hash(into: &first)
            var second = Hasher()
            value.hash(into: &second)
            #expect(first.finalize() == second.finalize())
        }
    }

    @Test func scalarTupleOrderMatchesSortKeyOrder() {
        // The structural tuple order must be the sort-key
        // order, or canonical forms and dictionary entry
        // order would change: length first, then element
        // type rank (bool before int), then value.
        let tuples: [Value] = [
            .array([]),
            .array([.bool(false)]),
            .array([.bool(true)]),
            .array([.int(-10)]),
            .array([.int(2)]),
            .array([.bool(false), .int(9)]),
            .array([.int(0), .int(0)]),
            .array([.int(0), .int(1)]),
            .array([.int(1), .int(0)]),
        ]
        for left in tuples {
            for right in tuples {
                let structural = scalarTupleOrder(left, right)
                let keyOrder = setElementSortKey(left)
                    < setElementSortKey(right) ? -1
                    : setElementSortKey(left)
                        == setElementSortKey(right) ? 0 : 1
                #expect(structural == keyOrder)
            }
        }
        #expect(scalarTupleOrder(
            .array([.string("a")]), .array([.int(1)])) == nil)
        #expect(scalarTupleOrder(.int(1), .int(2)) == nil)
        // Canonical tuple sets stay; disorder and duplicates
        // still canonicalise to the same form.
        let canonical: [Value] = [
            .array([.int(0), .int(0)]),
            .array([.int(0), .int(1)]),
            .array([.int(1), .int(0)]),
        ]
        #expect(canonicalSetElements(canonical) == canonical)
        #expect(canonicalSetElements(
            [canonical[2], canonical[0], canonical[0],
             canonical[1]]) == canonical)
        // Dictionary entries with tuple keys sort as the
        // sort-key order did, stably for equal keys.
        let entries = canonical.enumerated().map {
            DictionaryEntry(key: $0.element, value: .int($0.offset))
        }
        #expect(sortedDictionaryEntries(entries) == entries)
        #expect(sortedDictionaryEntries(
            [entries[2], entries[0], entries[1]]) == entries)
    }

    // MARK: Captured bindings

    @Test func lambdaCaptureResolvesInWritingScope() throws {
        // `FoldLeft(op(_,_), ...)` passing a LAMBDA whose body
        // reads the enclosing `op`: the captured binding, not
        // the callee's same-named parameter, resolves it.
        // Subtraction is order-sensitive, so a dynamic-scope
        // reading gives a different (wrong) number or
        // recurses forever.
        let source = """
            ---- MODULE Capture ----
            EXTENDS Integers, Sequences
            Apply(op(_,_), a, b) == op(a, b)
            Flipped(op(_,_), a, b) ==
                Apply(LAMBDA x, y : op(y, x), a, b)
            Sub(x, y) == x - y
            ASSUME Flipped(Sub, 10, 3) = -7
            ASSUME Apply(Sub, 10, 3) = 7
            ====
            """
        let result = try checkTLA(
            source: source, config: "", maxStates: 10_000)
        #expect(result == .noViolationExhausted(exploredStates: 0))
    }

    @Test func letCaptureAndParameterRestore() throws {
        // LET bindings capture the environment where written;
        // nested calls reusing a parameter name restore the
        // caller's binding on exit, including through a
        // recursive definition.
        let source = """
            ---- MODULE Trail ----
            EXTENDS Integers
            RECURSIVE SumTo(_)
            SumTo(n) == IF n = 0 THEN 0 ELSE n + SumTo(n - 1)
            Outer(n) == LET Inner(m) == m + n
                             Doubled == Inner(n)
                         IN Doubled + SumTo(3)
            ASSUME Outer(5) = 16
            ASSUME Outer(0) = 6
            VARIABLE x
            Init == x = Outer(2)
            Next == x' = x + 1
            Spec == Init /\\ [][Next]_x
            Inv == x >= 10
            ====
            """
        let config = """
            INVARIANT Inv
            SPECIFICATION Spec
            """
        let result = try checkTLA(
            source: source, config: config, maxStates: 12)
        // Init x = 10, then increments to the bound.
        if case .noViolationWithinBound = result {
            // Expected: the bound cuts the search.
        } else {
            Issue.record("unexpected result \(result)")
        }
    }

    @Test func operatorArgumentNameCaptureMerges() throws {
        // An operator passed by name captures the bindings in
        // scope where it is passed, merging over captures it
        // already carries.
        let source = """
            ---- MODULE Merge ----
            EXTENDS Integers
            ApplyTwice(f(_), v) == f(f(v))
            Bump(v) == LET step == 3 IN
                ApplyTwice(LAMBDA w : w + step, v)
            ASSUME Bump(1) = 7
            ====
            """
        let result = try checkTLA(
            source: source, config: "", maxStates: 10_000)
        #expect(result == .noViolationExhausted(exploredStates: 0))
    }
}
