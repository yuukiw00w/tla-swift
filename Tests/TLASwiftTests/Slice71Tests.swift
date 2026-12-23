import Foundation
import Testing
@testable import TLASwift

// Seventy-first slice: div/mod identities. Division and
// remainder by a constant were already in the linear
// fragment, but each occurrence got its own quotient and
// remainder variables, so even
// `a = 3 * (a \div 3) + (a % 3)` stayed unproven (the
// parentheses matter: TLA+ `%` binds no tighter than
// `+`); a variable divisor was outside the
// fragment entirely, which kept the div/mod identity and
// the remainder bounds out of the library-lemma registry.
// Now a div/mod pair shares one quotient/remainder pair
// (keyed by dividend, divisor, and flooring vs truncating
// semantics), a variable divisor splits on the signs of
// dividend and divisor with the remainder range and the
// quotient's sign and magnitude bound in each case (the
// zero divisor keeps both values free, as TLA+ leaves
// them undefined), and a product of the quotient with a
// multiple of the divisor linearises through the identity
// itself. The identity and bounds join the registry.

private func module71(body: String) -> String {
    """
    ---- MODULE DivMod ----
    EXTENDS Integers
    VARIABLE x
    Init == x = 0
    Next == x' = x + 1
    Spec == Init /\\ [][Next]_x
    \(body)
    ====
    """
}

@Test func constantDivisorIdentityProves() throws {
    // The shared pair: the quotient in the product and the
    // remainder beside it are the same division.
    let results = try proveTheoremsTLA(source: module71(
        body: #"""
        THEOREM ASSUME NEW CONSTANT a, a \in Int
                PROVE a = 3 * (a \div 3) + (a % 3)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, a \in Int
                PROVE a = (a \div (0 - 3)) * (0 - 3) + (a % (0 - 3))
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, a \in Int
                PROVE a % 3 >= 0 /\ a % 3 < 3
                      /\ a % (0 - 3) <= 0 /\ a % (0 - 3) > 0 - 3
        PROOF OBVIOUS
        """#))
    #expect(results.count == 3)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func variableDivisorIdentityAndBoundsProve() throws {
    let results = try proveTheoremsTLA(source: module71(
        body: #"""
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Int, b \in Int, b # 0
                PROVE a = b * (a \div b) + (a % b)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Int, b \in Int, b > 0
                PROVE a % b >= 0 /\ a % b < b
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Int, b \in Int, b < 0
                PROVE a % b <= 0 /\ a % b > b
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Int, b \in Int, a >= 0, b > 0
                PROVE a \div b >= 0 /\ a \div b <= a
        PROOF OBVIOUS
        """#))
    #expect(results.count == 4)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func quotientProductWithDivisorMultipleLinearises() throws {
    // A multiple of the divisor (plus a constant) times
    // the quotient: `2b * (a \div b) = 2(a - a % b)` and
    // `(b + 1) * (a \div b) = a - (a % b) + (a \div b)`.
    let results = try proveTheoremsTLA(source: module71(
        body: #"""
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Int, b \in Int, b # 0
                PROVE (2 * b) * (a \div b) = 2 * (a - (a % b))
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Int, b \in Int, b # 0
                PROVE (b + 1) * (a \div b)
                      = a - (a % b) + (a \div b)
        PROOF OBVIOUS
        """#))
    #expect(results.count == 2)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func zeroDivisorStaysUnproven() throws {
    // TLA+ leaves `a \div 0` and `a % 0` undefined, so
    // without a nonzero premise the identity and the
    // bounds must not prove -- and must not refute either,
    // since no exact witness can break them.
    let results = try proveTheoremsTLA(source: module71(
        body: #"""
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Int, b \in Int
                PROVE a = b * (a \div b) + (a % b)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Int, b \in Int
                PROVE a % b >= 0
        PROOF OBVIOUS
        """#))
    #expect(results.count == 2)
    #expect(results.allSatisfy { !$0.isProved })
}

@Test func falseDivModClaimsDoNotProve() throws {
    // The widened fragment must not prove the truncating
    // reading of TLA+ `%`, nor a quotient bound that
    // fails for negative dividends.
    let results = try proveTheoremsTLA(source: module71(
        body: #"""
        THEOREM ASSUME NEW CONSTANT a, a \in Int, a < 0
                PROVE a % 3 <= 0
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Int, b \in Int, b > 0
                PROVE a \div b >= 0
        PROOF OBVIOUS
        """#))
    #expect(results.count == 2)
    #expect(results.allSatisfy { !$0.isProved })
}

@Test func divModLibraryLemmasCite() throws {
    // The registry gains the identity and bounds, and a
    // citation instantiates them at the context's terms.
    let names = Set(libraryLemmas.map(\.name))
    for name in [
        "DivModIdentity", "ModBounds", "ModBoundsNegative",
        "DivInInt", "ModInInt", "DivNonnegative",
        "DivLeDividend", "NatDivClosed", "NatModClosed",
        "NatModLt",
    ] {
        #expect(names.contains(name))
    }
    let results = try proveTheoremsTLA(source: module71(
        body: #"""
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Int, b \in Int, b > 0
                PROVE a = b * (a \div b) + (a % b)
                      /\ a % b >= 0 /\ a % b < b
        PROOF BY DivModIdentity, ModBounds
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Nat, b \in Nat, b > 0
                PROVE a \div b \in Nat /\ a % b < b
        PROOF BY NatDivClosed, NatModLt
        """#))
    #expect(results.count == 2)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func swiftTruncatingIdentityProves() throws {
    // Swift's `/` and `%` truncate: the identity and the
    // remainder's sign follow the dividend, with a
    // variable divisor held positive by the invariant.
    let source = """
    var total = 0
    var per = 3

    func grow() {
        total += 1
    }

    func divided() -> Bool {
        per > 0 && total >= 0
            && total == per * (total / per) + total % per
            && total % per >= 0 && total % per < per
    }
    """
    let result = try prove(
        source: source, moduleName: "DivModSwift")
    #expect(result.isProved)
}

@Test func divModExampleProves() throws {
    let url = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("prove-div-mod.tla")
    let source = try String(contentsOf: url, encoding: .utf8)
    let results = try proveTheoremsTLA(source: source)
    #expect(!results.isEmpty)
    #expect(results.allSatisfy { $0.isProved })
}
