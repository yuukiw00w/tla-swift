import Foundation
import Testing
@testable import TLASwift

/// Slice 123: remaining timeout performance. Profiling
/// the four remaining 60 s timeouts showed evaluator
/// retain/release everywhere, `mentionsTargets`
/// re-expanding definitions (and
/// `expandCallsMentioningTargets` asking it up to four
/// times per layer), every identifier/call construction
/// hashing its name again for the bloom summary, and
/// `internAwareSortKey` rebuilding dictionary key sort
/// keys per comparison. These tests pin the semantics
/// those paths must preserve.
struct Slice123Tests {
    private func ident(_ name: String) -> Expr {
        Expr(.identifier(name), line: 1)
    }

    @Test func bloomBitMatchesCandidateBit() {
        // Substitution pruning is sound only if the bit a
        // subtree summary carries for a read name is the
        // bit the candidate scan tests for that name.
        for name in ["x", "count", "downMsgs", "\u{1}state", "F"] {
            let expression = ident(name)
            #expect(
                expression.nameBloom
                    & Expr.nameBloomBit(for: name) != 0)
            let call = Expr(
                .functionCall(name: name, arguments: []), line: 1)
            #expect(
                call.nameBloom & Expr.nameBloomBit(for: name) != 0)
        }
    }

    @Test func substitutionStillFindsDeepName() {
        var expression = ident("leaf")
        for _ in 0..<20 {
            expression = Expr(
                .binary(.add, expression, ident("other")), line: 1)
        }
        let result = substituting(
            expression,
            assignments: [(name: "leaf", value: ident("z"))])
        #expect(result != expression)
        let untouched = substituting(
            expression,
            assignments: [(name: "absent", value: ident("z"))])
        #expect(untouched == expression)
    }

    @Test func dictionarySortKeyOrdersByKeyThenValue() {
        // The intern-aware key of a dictionary value must
        // not depend on entry order, and must order by
        // the sorted keys' values.
        let first = Value.dictionary([
            DictionaryEntry(key: .string("b"), value: .int(1)),
            DictionaryEntry(key: .string("a"), value: .int(2)),
        ])
        let reordered = Value.dictionary([
            DictionaryEntry(key: .string("a"), value: .int(2)),
            DictionaryEntry(key: .string("b"), value: .int(1)),
        ])
        let smaller = Value.dictionary([
            DictionaryEntry(key: .string("a"), value: .int(1)),
            DictionaryEntry(key: .string("b"), value: .int(1)),
        ])
        #expect(
            internAwareSortKey(first)
                == internAwareSortKey(reordered))
        #expect(
            internAwareSortKey(smaller)
                < internAwareSortKey(first))
    }

    @Test func applyFindsFirstDuplicateKey() throws {
        // TLC searches a function's entries linearly: with
        // a duplicated key the first entry wins, including
        // on the interval direct-index path.
        let function = Value.dictionary([
            DictionaryEntry(key: .int(1), value: .string("first")),
            DictionaryEntry(key: .int(1), value: .string("second")),
            DictionaryEntry(key: .int(2), value: .string("third")),
        ])
        #expect(try tlaApply(function, key: .int(1)) == .string("first"))
        #expect(try tlaApply(function, key: .int(2)) == .string("third"))
    }

    @Test func enabledDefinitionMentioningPrimedSolves() throws {
        // ENABLED over a definition whose body mentions a
        // primed variable only through a nested definition:
        // mentionsTargets must see through both layers or
        // the leaf solver enumerates from no domain.
        let source = """
            ---- MODULE EnabledNested ----
            VARIABLE x
            Inner == x' = x + 1
            Outer == Inner /\\ x < 3
            Init == x = 0
            Next == Outer
            Spec == Init /\\ [][Next]_x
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
        #expect(result == .noViolationExhausted(exploredStates: 4))
    }
}
