import Foundation
import Testing
@testable import TLASwift

/// Slice 126: remaining timeout performance. Profiling
/// the four remaining 60 s Examples timeouts showed
/// `mentionsTargets` re-expanding definitions (with a
/// substitution rebuild per call site) on every ask,
/// `evaluateLeaf` re-expanding its expression for every
/// candidate assignment, sort-key construction
/// allocating a digits array per integer, and the
/// canonical-set caches hashing every element of a
/// domain-sized set (GameOfLife's 65,536 functions)
/// only to miss. These tests pin the semantics those
/// paths must preserve.
struct Slice126Tests {
    @Test func unusedParameterArgumentIsNotMentioned() throws {
        // The argument mentions y', but the definition
        // ignores its parameter, so the ENABLED check
        // must not need a domain for y.
        let source = """
            ---- MODULE IgnoreParam ----
            VARIABLE x, y
            Ignore(a) == x' = 1
            Init == x = 0 /\\ y = 0
            Next == x' = 1 /\\ y' = y
            Spec == Init /\\ [][Next]_<<x, y>>
            Inv == ENABLED Ignore(y')
            ====
            """
        let result = try checkTLA(
            source: source,
            config: """
                SPECIFICATION Spec
                INVARIANT Inv
                CHECK_DEADLOCK FALSE
                """)
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func usedParameterArgumentIsMentioned() throws {
        // The parameter is read, so the argument's y'
        // mention reaches the solver through the call.
        let source = """
            ---- MODULE UseParam ----
            VARIABLE x, y
            Use(a) == x' = a
            Init == x = 0 /\\ y = 0
            Next == Use(y') /\\ y' = 2
            Spec == Init /\\ [][Next]_<<x, y>>
            Inv == x <= 2
            ====
            """
        let result = try checkTLA(
            source: source,
            config: """
                SPECIFICATION Spec
                INVARIANT Inv
                CHECK_DEADLOCK FALSE
                """)
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func enabledUsedParameterArgumentIsMentioned() throws {
        // The ENABLED solver must see y' through the
        // used parameter to enumerate it from the
        // equality beside the call; missing it leaves x
        // with no domain to enumerate from.
        let source = """
            ---- MODULE EnabledUseParam ----
            VARIABLE x, y
            Use(a) == x' = a
            Init == x = 0 /\\ y = 0
            Next == x' = 1 /\\ y' = y
            Spec == Init /\\ [][Next]_<<x, y>>
            Inv == ENABLED (Use(y') /\\ y' = 2)
            ====
            """
        let result = try checkTLA(
            source: source,
            config: """
                SPECIFICATION Spec
                INVARIANT Inv
                CHECK_DEADLOCK FALSE
                """)
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func recursiveDefinitionMentionsStillSolve() throws {
        // A recursive definition's mentions are computed
        // with the recursion guarded, as before: the
        // primed mention in the base case is seen.
        let source = """
            ---- MODULE RecursiveMention ----
            VARIABLE x, y
            RECURSIVE Count(_)
            Count(n) == IF n = 0 THEN x' = 1 ELSE Count(n - 1)
            Init == x = 0 /\\ y = 0
            Next == x' = 1 /\\ y' = y
            Spec == Init /\\ [][Next]_<<x, y>>
            Inv == ENABLED Count(2)
            ====
            """
        let result = try checkTLA(
            source: source,
            config: """
                SPECIFICATION Spec
                INVARIANT Inv
                CHECK_DEADLOCK FALSE
                """)
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func nestedDefinitionMentionsThroughParameters() throws {
        // Mentions pass through two parameterised layers:
        // Outer's argument is read by Inner's parameter.
        let source = """
            ---- MODULE NestedParam ----
            VARIABLE x, y
            Inner(a) == x' = a
            Outer(b) == Inner(b)
            Init == x = 0 /\\ y = 0
            Next == Outer(y') /\\ y' = 3
            Spec == Init /\\ [][Next]_<<x, y>>
            Inv == x <= 3
            ====
            """
        let result = try checkTLA(
            source: source,
            config: """
                SPECIFICATION Spec
                INVARIANT Inv
                CHECK_DEADLOCK FALSE
                """)
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func sortKeyIntegerOrderPreserved() {
        // The padded integer key orders numerically,
        // negatives included, across digit counts.
        let values: [Value] = [
            .int(100), .int(-1), .int(0), .int(-100),
            .int(9), .int(-9), .int(10),
        ]
        let sorted = values.sorted {
            setElementSortKey($0) < setElementSortKey($1)
        }
        #expect(sorted == [
            .int(-100), .int(-9), .int(-1), .int(0),
            .int(9), .int(10), .int(100),
        ])
    }

    @Test func largeCanonicalSetOrderAndDedup() {
        // A domain-sized set of records canonicalises to
        // sort-key order with duplicates dropped, the
        // same result the cached path gave.
        var elements: [Value] = []
        for index in stride(from: 599, through: 0, by: -1) {
            elements.append(.dictionary([
                DictionaryEntry(
                    key: .string("a"), value: .int(index)),
                DictionaryEntry(
                    key: .string("b"), value: .bool(index % 2 == 0)),
            ]))
        }
        elements.append(elements[10])
        elements.append(elements[20])
        let canonical = canonicalSetElements(elements)
        #expect(canonical.count == 600)
        let keys = canonical.map(setElementSortKey)
        #expect(keys == keys.sorted())
        #expect(Set(keys).count == 600)
    }

    @Test func binderCopyKeepsInternedID() {
        // Rebuilding a binder with a rewritten domain
        // keeps its interned id and tuple names instead
        // of re-interning the name.
        var binder = TLABinder(
            name: "<<p, q>>",
            domain: Expr(.identifier("S"), line: 1))
        binder.tupleNames = ["p", "q"]
        let copy = binder.withDomain(
            Expr(.identifier("T"), line: 2))
        #expect(copy.name == binder.name)
        #expect(copy.nameID == binder.nameID)
        #expect(copy.tupleNames == ["p", "q"])
        #expect(copy.domain == Expr(.identifier("T"), line: 2))
    }
}
