import Testing
@testable import TLASwift

/// Slice 146: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng,
/// release): MCCRDT 6,000 states in 10.8 s --
/// retain/release about 27% combined plus the
/// deinit slow path, EXCEPT evaluation 64%
/// inclusive, scalar-key search 5%; GameOfLife
/// N=3 repeated -- retain/release about 35%
/// combined, the CHOOSE-order walks
/// (isScalarContainer, scalarContainerOrder,
/// scalarTupleOrder) re-walking tuple leaves
/// per neighbour point, operator-table
/// replace/box and the shared cache locks
/// among the callers. The CHOOSE order for an
/// already-ordered scalar-tuple set is now
/// decided by the one fused tuple walk (which
/// validates every leaf) instead of a
/// scalar-container walk plus an order walk;
/// a set of strings / model values /
/// payload-free enumerations orders by
/// decorated intern rank instead of built
/// sort-key strings; a body's collected
/// call/identifier names cache on the
/// expression node instead of a locked
/// dictionary keyed by node identity; and
/// operator-table slot reads and the
/// fingerprint / LET-box hashes use the box
/// address directly instead of
/// `ObjectIdentifier.hashValue`. The
/// fingerprint test also caught a latent
/// defect: the entry mix crossed two
/// independent lanes after finalising, so
/// the XOR over bindings was unchanged when
/// two names swapped boxes; the box lane is
/// now seeded with the id lane. These tests
/// pin the semantics: CHOOSE order shapes,
/// kind order across strings, enumerations,
/// and model values, the collected-names
/// cache slot, LET capture over varying
/// state, and the operator-table
/// fingerprint's install/restore identity.
struct Slice146Tests {
    private func tuple(_ values: [Value]) -> Value {
        .array(values)
    }

    @Test func chooseOrderedScalarTuples() {
        let small = tuple([.int(0), .int(1)])
        let tall = tuple([.int(1), .int(0)])
        let wide = tuple([.int(1), .int(2)])
        #expect(
            chooseOrdered([small, tall, wide])
                == [small, tall, wide])
        #expect(
            chooseOrdered([wide, small, tall])
                == [small, tall, wide])
        #expect(chooseOrdered([tall]) == [tall])
        #expect(chooseOrdered([]) == [])
        // Duplicates are not strictly increasing:
        // the canonical form deduplicates them.
        #expect(
            chooseOrdered([tall, small, tall])
                == [small, tall])
        // A non-scalar leaf past a decided prefix
        // still leaves the tuple path: the order
        // is the intern-aware one, a permutation
        // and idempotent.
        let a = tuple([.int(1), .string("a")])
        let b = tuple([.int(2), .string("b")])
        let ordered = chooseOrdered([b, a])
        #expect(Set(ordered) == Set([a, b]))
        #expect(chooseOrdered(ordered) == ordered)
    }

    @Test func chooseOrderedNamedKinds() {
        // The intern-aware key prefixes decide
        // across kinds (string "2", enumeration
        // "3", model value "45") whatever the
        // intern ranks are.
        let string = Value.string("slice146")
        let enumeration = Value.enumeration(
            typeName: "Slice146Kind", caseName: "slice146")
        let model = Value.modelValue("slice146")
        #expect(
            chooseOrdered([model, enumeration, string])
                == [string, enumeration, model])
        // Within one kind the order is a
        // permutation by intern rank, idempotent.
        let nodes = [
            Value.modelValue("slice146n3"),
            Value.modelValue("slice146n1"),
            Value.modelValue("slice146n2"),
        ]
        let ordered = chooseOrdered(nodes)
        #expect(Set(ordered) == Set(nodes))
        #expect(chooseOrdered(ordered) == ordered)
    }

    @Test func chooseSumShape() throws {
        // GameOfLife's Sum recursion: CHOOSE the
        // first point, remove it, repeat.
        let result = try checkTLA(source: """
            ---- MODULE Slice146Choose ----
            EXTENDS Integers
            VARIABLE x
            RECURSIVE Sum(_)
            Sum(S) == IF S = {} THEN 0
                      ELSE LET p == CHOOSE p \\in S : TRUE
                           IN p[1] + p[2] + Sum(S \\ {p})
            TypeOK ==
                (CHOOSE p \\in {<<2, 1>>, <<1, 9>>} : TRUE)
                    = <<1, 9>>
                /\\ Sum({<<1, 2>>, <<0, 1>>, <<1, 0>>}) = 5
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 3),
            "gave \(result)")
    }

    @Test func collectedNamesCacheSlot() {
        let expression = Expr(
            .identifier("slice146Name"), line: 1)
        #expect(expression.cachedCollectedNames() == nil)
        expression.storeCollectedNames(
            calls: [7], identifiers: [7, 9])
        let cached = expression.cachedCollectedNames()
        #expect(cached?.calls == [7])
        #expect(cached?.identifiers == [7, 9])
        // A distinct node has its own slot.
        let other = Expr(
            .identifier("slice146Name"), line: 1)
        #expect(other.cachedCollectedNames() == nil)
    }

    @Test func letCaptureOverVaryingState() throws {
        // The collected-names cache is syntactic:
        // a LET operator capturing the state must
        // still read each state's value.
        let result = try checkTLA(source: """
            ---- MODULE Slice146Let ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK ==
                LET Add(a) == a + x
                    Twice == Add(x)
                IN Twice = 2 * x /\\ Add(1) = x + 1
            Init == x = 0
            Next == x' = IF x < 3 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 4),
            "gave \(result)")
    }

    @Test func operatorTableFingerprintIdentity() {
        func analyzed(_ name: String) -> AnalyzedOperator {
            AnalyzedOperator(
                name: name, kind: .helper, parameters: [],
                returnType: .int,
                expression: Expr(.literal(.int(1)), line: 1),
                line: 1)
        }
        var table = OperatorTable()
        let empty = table.fingerprint()
        let first = OperatorBox(analyzed("Slice146F"))
        let second = OperatorBox(analyzed("Slice146G"))
        let firstID = NameInterner.id(for: "Slice146F")
        let secondID = NameInterner.id(for: "Slice146G")
        let installed = table.install(
            [(id: firstID, box: first),
             (id: secondID, box: second)])
        let bound = table.fingerprint()
        #expect(bound.0 != empty.0 || bound.1 != empty.1)
        // Swapping the boxes between names is a
        // different table.
        table.setBox(second, forID: firstID)
        table.setBox(first, forID: secondID)
        let swapped = table.fingerprint()
        #expect(swapped.0 != bound.0 || swapped.1 != bound.1)
        table.setBox(first, forID: firstID)
        table.setBox(second, forID: secondID)
        #expect(table.fingerprint() == bound)
        // Restore returns to the empty table, and
        // lookups follow the bindings.
        #expect(table.box(id: firstID) === first)
        table.restoreInstalled(installed)
        #expect(table.fingerprint() == empty)
        #expect(table.box(id: firstID) == nil)
        #expect(!table.contains(id: secondID))
    }
}
