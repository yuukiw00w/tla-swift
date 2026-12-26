import Foundation
import Testing
@testable import TLASwift

/// Slice 131: remaining timeout performance. Profiling
/// the four remaining Examples timeouts (gprofng,
/// bounded runs) showed retain/release throughout, the
/// operator table's SipHash dictionary lookup on every
/// operator call, and GameOfLife canonicalising its
/// function set through two separate validation walks
/// (merge-safety, then fixed shape) over every grid.
/// These tests pin the semantics the faster paths
/// preserve.
struct Slice131Tests {
    private func makeOperator(_ name: String, _ value: Int)
        -> AnalyzedOperator
    {
        AnalyzedOperator(
            name: name, kind: .helper, parameters: [],
            returnType: .int,
            expression: Expr(.literal(.int(value)), line: 1),
            line: 1)
    }

    @Test func operatorTableSurvivesGrowthRebindAndRemoval() {
        // Enough operators to grow the table several
        // times; every one reads back by id and name,
        // rebinding replaces, removing unbinds, and a
        // removed name can be bound again.
        var table = OperatorTable()
        for index in 0..<200 {
            table["Slice131Op\(index)"] =
                makeOperator("Slice131Op\(index)", index)
        }
        for index in 0..<200 {
            let id = NameInterner.id(for: "Slice131Op\(index)")
            #expect(table.box(id: id)?.value.name
                == "Slice131Op\(index)")
            #expect(table.contains(id: id))
        }
        #expect(!table.contains(name: "Slice131Absent"))
        table["Slice131Op7"] = makeOperator("Replacement", 7)
        #expect(table["Slice131Op7"]?.name == "Replacement")
        for index in stride(from: 0, to: 200, by: 2) {
            table["Slice131Op\(index)"] = nil
        }
        for index in 0..<200 {
            let present = table["Slice131Op\(index)"] != nil
            #expect(present == (index % 2 == 1))
        }
        table["Slice131Op0"] = makeOperator("Back", 0)
        #expect(table["Slice131Op0"]?.name == "Back")
    }

    @Test func operatorTableCopyAndRestoreAreIndependent() {
        // A copy shares boxes until a binding changes;
        // trail restore puts back exactly what was
        // saved, including an unbound name.
        var table = OperatorTable([makeOperator("Base", 1)])
        var copy = table
        copy["Base"] = makeOperator("Changed", 2)
        copy["Extra"] = makeOperator("Extra", 3)
        #expect(table["Base"]?.name == "Base")
        #expect(table["Extra"] == nil)
        #expect(copy["Base"]?.name == "Changed")

        let baseID = NameInterner.id(for: "Base")
        let extraID = NameInterner.id(for: "Extra")
        let saved = table.savedOperators(forIDs: [baseID, extraID])
        table[baseID] = makeOperator("Temporary", 4)
        table[extraID] = makeOperator("TemporaryExtra", 5)
        table.restore(saved)
        #expect(table["Base"]?.name == "Base")
        #expect(table["Extra"] == nil)
    }

    @Test func fixedShapeSetCanonicalisesAndDeduplicates() {
        // GameOfLife's shape: dictionaries with tuple
        // keys and Bool values, already in key order.
        // Canonical form is sort-key order with
        // duplicates dropped, first spelling kept.
        func grid(_ alive: Bool) -> Value {
            .dictionary([
                DictionaryEntry(
                    key: .array([.int(1), .int(1)]),
                    value: .bool(alive)),
                DictionaryEntry(
                    key: .array([.int(1), .int(2)]),
                    value: .bool(!alive)),
            ])
        }
        let result = canonicalSetElements(
            [grid(true), grid(false), grid(true)])
        #expect(result == [grid(false), grid(true)])
        // Already canonical input returns as-is.
        #expect(canonicalSetElements([grid(false), grid(true)])
            == [grid(false), grid(true)])
    }

    @Test func mixedAndUnsortedSetsKeepSortKeyForm() {
        // A dictionary beside an array is not the
        // fixed-shape path, and a dictionary whose
        // entries are out of key order falls back to
        // the built key: both keep the sort-key
        // canonical form (array tag before dictionary).
        let array: Value = .array([.int(1)])
        let unsorted: Value = .dictionary([
            DictionaryEntry(key: .int(2), value: .bool(true)),
            DictionaryEntry(key: .int(1), value: .bool(false)),
        ])
        let sorted: Value = .dictionary([
            DictionaryEntry(key: .int(1), value: .bool(false)),
            DictionaryEntry(key: .int(2), value: .bool(true)),
        ])
        #expect(canonicalSetElements([unsorted, array])
            == [array, unsorted])
        // The same function value in two entry orders
        // is one set element; the first spelling wins.
        #expect(canonicalSetElements([unsorted, sorted])
            == [unsorted])
        #expect(canonicalSetElements([sorted, unsorted])
            == [sorted])
    }

    @Test func environmentManyEntriesReadBack() {
        var environment = Environment()
        for index in 0..<64 {
            environment.set(
                .int(index),
                forID: NameInterner.id(for: "slice131var\(index)"))
        }
        environment.set(
            .int(-1),
            forID: NameInterner.id(for: "slice131var3"))
        for index in 0..<64 {
            let value = environment.value(
                forID: NameInterner.id(for: "slice131var\(index)"))
            #expect(value == .int(index == 3 ? -1 : index))
        }
        #expect(environment.value(
            forID: NameInterner.id(for: "slice131absent")) == nil)
    }
}
