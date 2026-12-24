import Testing
@testable import TLASwift

// Enums are the Swift analogue of a tla-ts literal union: the parameter
// domain is exactly the cases, which is also how a domain is narrowed.
// Cases print in TLA+ as strings, as tla-ts prints "red" | "green" as
// {"red", "green"}; traces stay Swift-like (.alice).

@Test func compileEnumStateAndParameterDomain() throws {
    let tla = try compile(source: """
    enum Account { case alice, bob }
    var owner: Account = .alice
    func handOver(to: Account) { owner = to }
    func staysAlice() -> Bool { owner == .alice }
    """, moduleName: "Owner")
    #expect(tla.contains("Init == owner = \"alice\""))
    #expect(tla.contains("handOver(to) == owner' = to"))
    #expect(tla.contains("Next == \\E to \\in {\"alice\", \"bob\"} : handOver(to)"))
    #expect(tla.contains("staysAlice == owner = \"alice\""))
}

@Test func compileQualifiedCaseAndSeveralCaseLines() throws {
    let tla = try compile(source: """
    enum Phase {
        case idle
        case running
        case done
    }
    var phase = Phase.idle
    func finish() { phase = .done }
    func notDone() -> Bool { phase != Phase.done }
    """, moduleName: "Phase")
    #expect(tla.contains("Init == phase = \"idle\""))
    #expect(tla.contains("finish == phase' = \"done\""))
    #expect(tla.contains("notDone == phase /= \"done\""))
}

@Test func checkEnumParameterTriesEveryCase() throws {
    let result = try check(source: """
    enum Account { case alice, bob }
    var owner: Account = .alice
    func handOver(to: Account) { owner = to }
    func staysAlice() -> Bool { owner == .alice }
    """, moduleName: "Owner", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["handOver(to: .bob)"])
    #expect(violation.trace.last?.state == [
        VariableValue(name: "owner", value: .enumeration(typeName: "Account", caseName: "bob")),
    ])
}

@Test func enumConstantAndEqualityInGuard() throws {
    let tla = try compile(source: """
    enum Account { case alice, bob }
    let home: Account = .alice
    var owner: Account = .bob
    func goHome() {
        guard owner != home else { return }
        owner = home
    }
    """, moduleName: "Owner")
    #expect(tla.contains("home == \"alice\""))
    #expect(tla.contains("owner /= home"))
    #expect(tla.contains("owner' = home"))
}

@Test func enumNarrowsDomainUnlikeString() throws {
    // A String parameter would also try "", "a", "b"; an Account parameter
    // tries exactly the two cases, so this exhausts in two states.
    let result = try check(source: """
    enum Account { case alice, bob }
    var owner: Account = .alice
    func handOver(to: Account) { owner = to }
    func known() -> Bool { owner == .alice || owner == .bob }
    """, moduleName: "Owner", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 2))
}

@Test func enumRawValuesAreSemanticErrors() {
    // Associated values landed in slice 94 and Int/String
    // raw values in slice 96 (this test's raw-value error
    // expectations were superseded by the new semantics);
    // a raw value without a raw type, and a Double raw
    // type, remain semantic errors.
    #expect(throws: Never.self) {
        try compile(
            source: """
                enum E: String { case a, b }
                var e: E = .a
                func known() -> Bool { e.rawValue == "a" }
                """,
            moduleName: "E")
    }
    #expect(throws: Never.self) {
        try compile(
            source: """
                enum E: Int { case a }
                var e: E = .a
                func known() -> Bool { e.rawValue == 0 }
                """,
            moduleName: "E")
    }
    #expect(throws: TLAError.self) {
        try compile(source: "enum E { case a = \"a\" }", moduleName: "E")
    }
    do {
        _ = try compile(source: "enum E: Double { case a }", moduleName: "E")
        Issue.record("expected semantic error")
    } catch {
        guard case .semantic = error else {
            Issue.record("expected semantic error, got \(error)")
            return
        }
    }
}

@Test func enumCaseErrorsAreSemantic() {
    // Unknown case.
    #expect(throws: TLAError.self) {
        try compile(source: """
        enum Account { case alice, bob }
        var owner: Account = .carol
        """, moduleName: "Owner")
    }
    // Case of the wrong enum.
    #expect(throws: TLAError.self) {
        try compile(source: """
        enum Account { case alice, bob }
        enum Phase { case idle, done }
        var owner: Account = .alice
        func reset() { owner = .idle }
        """, moduleName: "Owner")
    }
    // Unqualified case with no expected type.
    #expect(throws: TLAError.self) {
        try compile(source: "var owner = .alice", moduleName: "Owner")
    }
    // Duplicate case and empty enum.
    #expect(throws: TLAError.self) {
        try compile(source: "enum E { case a, a }", moduleName: "E")
    }
    #expect(throws: TLAError.self) {
        try compile(source: "enum E { }", moduleName: "E")
    }
    // Enum name colliding with a variable; unknown type name.
    #expect(throws: TLAError.self) {
        try compile(source: """
        enum Account { case alice }
        var Account = 0
        """, moduleName: "Owner")
    }
    #expect(throws: TLAError.self) {
        try compile(source: "var owner: Missing = .alice", moduleName: "Owner")
    }
    // Comparing an enum with an Int, and ordering an enum.
    #expect(throws: TLAError.self) {
        try compile(source: """
        enum Account { case alice, bob }
        var owner: Account = .alice
        func bad() -> Bool { owner == 1 }
        """, moduleName: "Owner")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
        enum Account { case alice, bob }
        var owner: Account = .alice
        func bad() -> Bool { owner < .bob }
        """, moduleName: "Owner")
    }
}
