import Testing
@testable import TLASwift

@Test func parseErrorCarriesLineNumber() {
    #expect(throws: TLAError.parse(
        line: 2,
        message: "expected an expression, found '}'"
    )) {
        try compile(source: "var count = 0\nfunc broken() { count = }", moduleName: "Broken")
    }
}

@Test func unknownNameIsSemanticErrorWithLine() {
    do {
        _ = try compile(source: """
        var count = 0
        func small() -> Bool { total < 3 }
        """, moduleName: "Counter")
        Issue.record("expected semantic error")
    } catch {
        // Ninety-eighth slice: the error also carries the
        // column of the unknown name (diagnostics quality).
        #expect(error == .semantic(
            line: 2, column: 24, message: "unknown name 'total'"))
    }
}

@Test func assigningToConstantIsRejected() {
    #expect(throws: TLAError.self) {
        try compile(source: """
        let limit = 3
        func bump() { limit += 1 }
        """, moduleName: "Limited")
    }
}

@Test func duplicateDeclarationIsRejected() {
    #expect(throws: TLAError.self) {
        try compile(source: """
        var count = 0
        var count = 1
        """, moduleName: "Counter")
    }
}

@Test func typeMismatchIsRejected() {
    #expect(throws: TLAError.self) {
        try compile(source: """
        var count = 0
        func reset() { count = true }
        """, moduleName: "Counter")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
        var count: Bool = 0
        """, moduleName: "Counter")
    }
}

@Test func unsupportedConstructsFailClearly() {
    // Parameter defaults, non-Bool returns, and top-level statements are
    // outside the subset; each must be a parse error, not a silent
    // miscompilation. (Plain parameters landed in the second slice.)
    #expect(throws: TLAError.self) {
        try compile(source: "var count = 0\nfunc add(amount: Int = 1) { count += amount }", moduleName: "Counter")
    }
    #expect(throws: TLAError.self) {
        try compile(source: "var count = 0\nfunc value() -> Int { count }", moduleName: "Counter")
    }
    #expect(throws: TLAError.self) {
        try compile(source: "print(\"hello\")", moduleName: "Main")
    }
    // String interpolation landed in the ninety-fifth
    // slice; it compiles (Slice95Tests pins its reading).
}

@Test func invalidModuleNameIsRejected() {
    #expect(throws: TLAError.invalidModuleName("my counter")) {
        try compile(source: counterSource, moduleName: "my counter")
    }
    #expect(throws: TLAError.invalidModuleName("")) {
        try compile(source: counterSource, moduleName: "")
    }
}

@Test func moduleNameDerivation() {
    #expect(moduleName(fromFileName: "counter.swift") == "Counter")
    #expect(moduleName(fromFileName: "counter.tla.swift") == "Counter")
    #expect(moduleName(fromFileName: "bounded-counter.swift") == "BoundedCounter")
    #expect(moduleName(fromFileName: "TwoPhaseCommit.swift") == "TwoPhaseCommit")
}
