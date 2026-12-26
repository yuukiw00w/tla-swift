import Foundation
import Testing
@testable import TLASwift

/// Slice 127: remaining timeout performance. Profiling
/// the four remaining 60 s Examples timeouts showed
/// capture avoidance renaming binders for names bound
/// inside the substituted value itself (YoYo's LET
/// `downMsgs == {msg \in mailbox[n] : ...}` renamed
/// every `msg` binder in the body), alpha renaming
/// rebuilding binder-free subtrees, GameOfLife's
/// function-set canonicalisation building a sort key
/// per function, and dictionary lookup paying the
/// generic comparability/equality walk per entry.
/// These tests pin the semantics those paths preserve.
struct Slice127Tests {
    @Test func freeNamesExcludeBoundOccurrences() throws {
        // Only names read from the enclosing scope are
        // free: binder, LET, lambda, and `$0` occurrences
        // bound inside the expression are not, while a
        // later binder domain reading an earlier binder
        // is bound by it (sequential binders).
        let source = """
            ---- MODULE M ----
            EXTENDS Integers
            Op == LET downMsgs == {msg \\in mailbox[n] : msg > limit}
                      senders(m) == {msg \\in downMsgs : msg.sndr = m}
                  IN \\A msg \\in downMsgs, other \\in senders(msg) :
                         msg + other + free
            ====
            """
        var parser = try TLAParser(source: source)
        let module = try parser.parseModule()
        let body = module.definitions.first { $0.name == "Op" }!.body
        #expect(freeNamesAppearing(in: body) == [
            "mailbox", "n", "limit", "free",
        ])
    }

    @Test func substitutionDoesNotRenameForBoundValueNames() throws {
        // The substituted value binds `msg` itself, so
        // inserting it under a `msg` binder captures
        // nothing: the binder keeps its name instead of
        // being alpha-renamed (and the whole body
        // rebuilt) per successor.
        let source = """
            ---- MODULE M ----
            EXTENDS Integers
            Op == \\A msg \\in downMsgs : msg > 0
            ====
            """
        var parser = try TLAParser(source: source)
        let module = try parser.parseModule()
        let body = module.definitions.first { $0.name == "Op" }!.body
        let value = Expr(
            .setBuilder(
                element: Expr(.identifier("msg"), line: 1),
                binders: [TLABinder(
                    name: "msg",
                    domain: Expr(.identifier("mailbox"), line: 1))],
                predicate: nil),
            line: 1)
        let substituted = substituting(body, assignments: [
            (name: "downMsgs", value: value),
        ])
        #expect(!namesAppearing(in: substituted)
            .contains { $0.hasPrefix("msg__subst") })
    }

    @Test func substitutionStillRenamesForFreeValueNames() throws {
        // A free `msg` in the value would be captured by
        // the body's binder, so the rename still happens.
        let source = """
            ---- MODULE M ----
            EXTENDS Integers
            Op == \\A msg \\in downMsgs : msg > 0
            ====
            """
        var parser = try TLAParser(source: source)
        let module = try parser.parseModule()
        let body = module.definitions.first { $0.name == "Op" }!.body
        let substituted = substituting(body, assignments: [
            (name: "downMsgs",
             value: Expr(.identifier("msg"), line: 1)),
        ])
        #expect(namesAppearing(in: substituted)
            .contains { $0.hasPrefix("msg__subst") })
    }

    @Test func alphaRenamingPreservesBinderFreeSubtrees() {
        // A subtree with no binder cannot be renamed;
        // it comes back untouched, source column
        // included, instead of being rebuilt.
        let inner = Expr(
            .binary(
                .add,
                Expr(.identifier("x"), line: 3, column: 5),
                Expr(.identifier("y"), line: 3, column: 9)),
            line: 3, column: 7)
        let renamed = alphaRenamingBinders(
            inner, avoiding: ["x"]
        ) { "\($0)__renamed" }
        #expect(renamed == inner)
        #expect(renamed.column == 7)
    }

    @Test func fixedShapeDictionarySetCanonicalOrder() {
        // GameOfLife's shape: functions over tuple keys
        // with Bool values. Canonical order is the
        // sort-key order, duplicates dropped, however
        // the input was ordered.
        func function(_ bits: [Bool]) -> Value {
            .dictionary(bits.enumerated().map { index, bit in
                DictionaryEntry(
                    key: .array([.int(index / 2), .int(index % 2)]),
                    value: .bool(bit))
            })
        }
        var elements: [Value] = []
        for mask in stride(from: 63, through: 0, by: -1) {
            elements.append(function(
                (0..<6).map { mask & (1 << $0) != 0 }))
        }
        elements.append(elements[10])
        elements.append(elements[20])
        let canonical = canonicalSetElements(elements)
        #expect(canonical.count == 64)
        let keys = canonical.map(setElementSortKey)
        #expect(keys == keys.sorted())
        #expect(Set(keys).count == 64)
        // Already canonical input returns in the same
        // order (no re-sort into a different form).
        #expect(canonicalSetElements(canonical) == canonical)
    }

    @Test func scalarKeyLookupPreservesFailureOrder() throws {
        // TLC's linear search: an untyped model value
        // before the match compares unequal and is
        // skipped; a typed model value of another type
        // reached before the match is a failure, even
        // though the key exists later in the domain.
        let untyped: Value = .dictionary([
            DictionaryEntry(key: .modelValue("other"), value: .int(1)),
            DictionaryEntry(key: .modelValue("n1"), value: .int(2)),
        ])
        #expect(try tlaApply(untyped, key: .modelValue("n1"))
            == .int(2))
        let typed: Value = .dictionary([
            DictionaryEntry(key: .modelValue("T_a"), value: .int(1)),
            DictionaryEntry(key: .modelValue("U_b"), value: .int(2)),
        ])
        #expect(throws: TLAError.self) {
            try tlaApply(typed, key: .modelValue("U_b"))
        }
        // A match before the incomparable key returns.
        let matchFirst: Value = .dictionary([
            DictionaryEntry(key: .modelValue("U_b"), value: .int(2)),
            DictionaryEntry(key: .modelValue("T_a"), value: .int(1)),
        ])
        #expect(try tlaApply(matchFirst, key: .modelValue("U_b"))
            == .int(2))
    }
}
