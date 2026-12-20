import Testing
@testable import TLASwift

struct StackTests {
    @Test func veryDeepConjunction() throws {
        let conjuncts = (0..<5000).map { _ in "x >= 0" }.joined(separator: " /\\ ")
        let module = """
            ---- MODULE Deep ----
            VARIABLES x
            vars == <<x>>
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_vars
            TypeOK == \(conjuncts)
            ====
            """
        let result = try checkTLA(source: module, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(result == .noViolationExhausted(exploredStates: 1))
    }

    @Test func deeplyNestedNegation() throws {
        let expr = String(repeating: "~(", count: 2000) + "x = 0" + String(repeating: ")", count: 2000)
        let module = """
            ---- MODULE Deep ----
            VARIABLES x
            vars == <<x>>
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_vars
            TypeOK == \(expr)
            ====
            """
        // 2000 negations: even, so TypeOK holds.
        let result = try checkTLA(source: module, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(result == .noViolationExhausted(exploredStates: 1))
    }

    @Test func deepSwiftExpressionCompilesAndChecks() throws {
        let expr = (0..<3000).map { _ in "count >= 0" }.joined(separator: " && ")
        let source = """
            var count = 0
            func increment() { if count < 2 { count += 1 } }
            func ok() -> Bool { \(expr) }
            """
        _ = try compile(source: source, moduleName: "Deep")
        let result = try check(source: source, moduleName: "Deep")
        #expect(result == .noViolationExhausted(exploredStates: 3))
    }
}
