import Testing
@testable import TLASwift

// Slice 110: deeper type checking. The lightweight
// inference already caught most mismatches, but three
// shapes slipped through to the checker (or silently
// into the state): an enum payload argument was never
// checked against the payload's type, a bare `nil`
// inferred as "unknown" and so passed every
// `if let type` check (nil elements, nil operands, nil
// arguments), and a set variable compared equal to an
// array variable (the literal spelling is the only
// legitimate set/array comparison). Each is now a
// semantic error at analysis time, with the column of
// the offending expression where the frontend knows
// it. Shapes Swift accepts keep working: nil widens a
// collection literal to optional elements, a ternary
// or `??` with a nil branch is optional, and
// `contains` takes the wrapped value of an optional
// element type.

private func typeError110(
    _ source: String, contains fragment: String,
    column: Int? = nil
) {
    do {
        _ = try compile(source: source, moduleName: "M110")
        Issue.record("expected a type error containing: \(fragment)")
    } catch {
        #expect(
            error.description.contains(fragment),
            "error was: \(error.description)")
        if let column {
            #expect(
                error.description.contains("column \(column):"),
                "error was: \(error.description)")
        }
    }
}

@Test func payloadArgumentTypeIsChecked() {
    // Assignment, initial value, helper result, and a
    // literal switch pattern all check the payload.
    typeError110("""
        enum Status { case idle, failed(code: Int) }
        var status = Status.idle
        func go() { status = .failed(code: true) }
        """, contains: "argument 'code' of '.failed' is Bool, expected Int",
        column: 36)
    typeError110("""
        enum Status { case idle, failed(code: Int) }
        var status = Status.failed(code: "x")
        func go() { status = .idle }
        """, contains: "argument 'code' of '.failed' is String, expected Int")
    typeError110("""
        enum Status { case idle, failed(code: Int) }
        var status = Status.idle
        func make() -> Status { .failed(code: nil) }
        func go() { status = make() }
        """, contains: "argument 'code' of '.failed' cannot be nil")
    typeError110("""
        enum Status { case idle, failed(code: Int) }
        var status = Status.idle
        var count = 0
        func go() {
            switch status {
            case .failed(true): count = 1
            default: count = 2
            }
        }
        """, contains: "argument 'code' of '.failed' is Bool, expected Int")
    // An unlabeled payload names its position, and a
    // nested enum payload checks the enum identity.
    typeError110("""
        enum Status { case idle, pair(Int, Bool) }
        var status = Status.idle
        func go() { status = .pair(1, 2) }
        """, contains: "argument 2 of '.pair' is Int, expected Bool")
    typeError110("""
        enum A { case x, y }
        enum Status { case idle, wrapped(A) }
        var status = Status.idle
        func go() { status = .wrapped(1) }
        """, contains: "argument 1 of '.wrapped' is Int, expected A")
    // The well-typed forms still compile, including an
    // optional payload taking nil and a wrapped value.
    _ = try? compile(source: """
        enum Status { case idle, failed(code: Int), maybe(Int?) }
        var status = Status.failed(code: 3)
        func go() { status = .maybe(nil) }
        func reset() { status = .maybe(1) }
        """, moduleName: "M110")
}

@Test func nilElementWidensCollectionLiteral() {
    // `[1, nil]` is `[Int?]`: it no longer fits `[Int]`,
    // in a state variable, a set, a dictionary value, or
    // a helper result.
    typeError110("""
        var xs: [Int] = [1, nil]
        func go() { xs.append(2) }
        """, contains: "collection element cannot be nil")
    typeError110("""
        var seen: Set<Int> = [1, nil]
        func go() { seen.insert(2) }
        """, contains: "collection element cannot be nil")
    typeError110("""
        enum A { case x, y }
        var table: [A: Int] = [.x: nil, .y: 0]
        func go() { table[.x] = 1 }
        """, contains: "dictionary value cannot be nil")
    typeError110("""
        var xs: [Int] = []
        func make() -> [Int] { [nil] }
        func go() { xs = make() }
        """, contains: "collection element cannot be nil")
    // Annotated optional elements accept the same
    // literals, and an unannotated literal widens.
    _ = try? compile(source: """
        var xs: [Int?] = [1, nil]
        var count = 0
        func go() { count = xs.count }
        """, moduleName: "M110")
    _ = try? compile(source: """
        var xs = [nil, 1]
        var count = 0
        func go() { count = xs.count }
        """, moduleName: "M110")
}

@Test func nilArgumentsAndAssignmentsAreChecked() {
    typeError110("""
        var xs: [Int] = []
        func go() { xs.append(nil) }
        """, contains: "'append' argument cannot be nil")
    typeError110("""
        var seen: Set<Int> = []
        func go() { seen.insert(nil) }
        """, contains: "'insert' argument cannot be nil")
    typeError110("""
        var seen: Set<Int> = []
        func go() { seen.remove(nil) }
        """, contains: "'remove' argument cannot be nil")
    typeError110("""
        var xs: [Int] = []
        var found = false
        func go() { found = xs.contains(nil) }
        """, contains: "'contains' argument cannot be nil")
    typeError110("""
        enum A { case x, y }
        var table: [A: Int] = [.x: 0, .y: 0]
        func go() { table[.x] = nil }
        """, contains: "cannot assign nil to 'table[...]' of type Int")
    typeError110("""
        var xs: [Int] = [1]
        func go() { xs[0] = nil }
        """, contains: "cannot assign nil to 'xs[...]' of type Int")
    typeError110("""
        var pair: (Int, Bool) = (0, true)
        func go() { pair.0 = nil }
        """, contains: "cannot assign nil to 'pair.0[...]' of type Int")
    typeError110("""
        var count = 0
        func go() { var x = 1; x = nil; count = x }
        """, contains: "cannot assign nil to 'x' of type Int")
    // The same shapes in a pure body.
    typeError110("""
        enum A { case x, y }
        var count = 0
        func f() -> Int {
            var table: [A: Int] = [.x: 0, .y: 0]
            table[.x] = nil
            return table[.x]
        }
        func go() { count = f() }
        """, contains: "cannot assign nil")
    // Optional elements still take nil everywhere.
    _ = try? compile(source: """
        var xs: [Int?] = []
        var seen: Set<Int?> = []
        var found = false
        func go() {
            xs.append(nil)
            seen.insert(nil)
            found = xs.contains(nil)
        }
        """, moduleName: "M110")
}

@Test func nilOperandsAreChecked() {
    typeError110("""
        var count = 0
        func go() { count = count + nil }
        """, contains: "'+' requires Int, found nil")
    typeError110("""
        var ready = true
        func go() { ready = ready && nil }
        """, contains: "'&&' requires Bool, found nil")
    typeError110("""
        var ready = true
        func go() { ready = !nil }
        """, contains: "'!' requires Bool, found nil")
    typeError110("""
        var count = 0
        func go() { count = -nil }
        """, contains: "unary '-' requires Int, found nil")
    typeError110("""
        var count = 0
        var small = false
        func go() { small = count < nil }
        """, contains: "'comparison' requires Int, found nil")
    typeError110("""
        var xs: [Int] = [1]
        var count = 0
        func go() { count = xs[nil] }
        """, contains: "array index cannot be nil")
    typeError110("""
        var label = "a"
        var found = false
        func go() { found = label.hasPrefix(nil) }
        """, contains: "'hasPrefix' argument cannot be nil")
    typeError110("""
        var count = 0
        func go() { count = nil ? 1 : 2 }
        """, contains: "ternary condition must be Bool, found nil")
    typeError110("""
        var count = 0
        func go() { if nil { count += 1 } }
        """, contains: "'if' condition must be Bool, found nil")
}

@Test func nilBranchMakesOptionalResult() {
    // A ternary or `??` with a nil branch is optional:
    // it fits an optional target, not a plain one.
    typeError110("""
        var count = 0
        func go() { count = count > 0 ? 1 : nil }
        """, contains: "cannot assign Int? to 'count' of type Int")
    typeError110("""
        var maybe: Int? = nil
        var count = 0
        func go() { count = maybe ?? nil }
        """, contains: "cannot assign Int? to 'count' of type Int")
    _ = try? compile(source: """
        var maybe: Int? = nil
        func go() { maybe = maybe ?? nil }
        func pick() { maybe = maybe == nil ? 1 : nil }
        """, moduleName: "M110")
}

@Test func tupleElementNilIsChecked() {
    typeError110("""
        var pair: (Int, Bool) = (nil, true)
        func go() { pair.0 = 1 }
        """, contains: "tuple element 1 cannot be nil")
    typeError110("""
        var pair: (Int, Bool) = (0, true)
        func make() -> (Int, Bool) { (nil, true) }
        func go() { pair = make() }
        """, contains: "tuple element 1 cannot be nil")
    _ = try? compile(source: """
        var pair: (Int?, Bool) = (nil, true)
        func go() { pair.1 = false }
        """, moduleName: "M110")
}

@Test func setAndArrayVariablesDoNotCompare() {
    typeError110("""
        var seen: Set<Int> = []
        var xs: [Int] = []
        var same = false
        func go() { same = seen == xs }
        """, contains: "cannot compare Set<Int> with [Int]")
    typeError110("""
        var seen: Set<Int> = []
        var xs: [Int] = []
        var same = false
        func go() { same = xs != seen }
        """, contains: "cannot compare [Int] with Set<Int>")
    // The literal spelling stays a set comparison, as
    // Swift spells set literals as array literals.
    _ = try? compile(source: """
        enum A { case x, y }
        var seen: Set<A> = []
        var same = false
        func go() { same = seen == [.x, .y] }
        """, moduleName: "M110")
}

@Test func containsArgumentMustFitElement() {
    // An optional argument does not fit a plain element
    // type; the wrapped value fits an optional element.
    typeError110("""
        var xs: [Int] = []
        var maybe: Int? = nil
        var found = false
        func go() { found = xs.contains(maybe) }
        """, contains: "'contains' argument is Int? but the collection holds Int")
    _ = try? compile(source: """
        var xs: [Int?] = []
        var found = false
        func go() { found = xs.contains(1) }
        """, moduleName: "M110")
}

@Test func typeErrorsCarryColumn() {
    // Existing mismatch diagnostics now name the column
    // of the offending value, not just the line.
    typeError110("""
        var count = 0
        func go() { count = true }
        """, contains: "cannot assign Bool to 'count' of type Int",
        column: 21)
    typeError110("""
        var xs: [Int] = []
        func go() { xs.append(true) }
        """, contains: "'append' argument is Bool but 'xs' holds Int",
        column: 23)
}
