/// Library lemmas for the standard modules, citable as
/// `BY` / `USE` / `HIDE` facts in a theorem proof, as
/// TLAPM library lemmas are cited.
///
/// A lemma is in scope only when its module is
/// `EXTENDS`-ed (directly, through a sibling module, or
/// through the standard hierarchy below: Integers,
/// Sequences, and FiniteSets each bring Naturals). It may
/// be cited bare (`BY LenInNat`) or qualified
/// (`BY Sequences!LenInNat`). A proved theorem or a
/// definition of the same name in the module wins over
/// the library, so a citation never silently changes
/// meaning when a module grows its own `LenInNat`.
///
/// A citation is not trusted. The lemma's statement is
/// discharged by the same obligation engine, from no
/// context, before it may be assumed for the goal; a
/// statement the engine cannot discharge keeps the
/// obligation unproven with the lemma named, exactly as
/// an undischarged `BY` expression fact does. The
/// registry therefore only holds lemmas the linear
/// fragment can actually prove -- every entry is pinned
/// by a test that discharges it outright (`PROOF
/// OBVIOUS`) and by citation. Facts the fragment cannot
/// discharge are deliberately absent, however standard.
/// (The div/mod identity and remainder bounds
/// joined the registry once a div/mod pair shared one
/// quotient/remainder pair in the fragment and a
/// variable divisor split on signs; note TLA+ `%` binds
/// no tighter than `+`, so the identity is stated with
/// the remainder parenthesised. Natural multiplication
/// closure and subset cardinality joined once a general
/// product split on the factors' signs and a subset leaf
/// split on the right side's finiteness -- the subset
/// lemmas keep that finiteness premise, since the
/// cardinality of an infinite set is unspecified.
/// Sequence membership closure joined once a
/// `s \in Seq(S)` leaf read as an abstract proposition
/// whose negated closure shapes split over their
/// premises; the converse direction is not a lemma,
/// because `Len` of a non-sequence is unspecified.
/// Element readings joined once `Head(s)` read as the
/// first element, a variable-index read `s[i]` as a
/// canonical element variable, and a holding membership
/// bounded an element reading split on the index being
/// in range -- so the element lemmas keep their range
/// premise, without which the reading is unspecified.
/// Concat/SubSeq decomposition joined once those
/// readings split on where the index lands, so the
/// decomposition lemmas likewise keep the premise
/// that puts the index on the side they name. The
/// indexed forms joined once instantiation pruned
/// to the instances that can reach the goal: before
/// that, citing one in a concrete context
/// instantiated the nested index binder at every
/// name in scope and the assumptions split past the
/// branch cap.)
///
/// A cited universal lemma is instantiated at the terms
/// the context gives memberships for (a bounded binder),
/// or at the names the goal and facts read (an unbounded
/// binder), so `BY AppendLen` reaches a concrete
/// `Len(Append(s, n))` goal under `s \in Seq(Int)` and
/// `n \in Int`. Only the instances that can reach the
/// goal are kept -- an antecedent the facts already
/// establish, or a consequent subterm the goal or the
/// facts already read -- so an irrelevant instance
/// cannot split the assumption branches. The same
/// instantiation applies to any universal fact in
/// context, lemma or not.
public struct LibraryLemma: Equatable, Sendable {
    /// The citable name, e.g. `LenInNat`.
    public let name: String
    /// The standard module that owns the lemma; it must
    /// be `EXTENDS`-ed for the lemma to be in scope.
    public let module: String
    /// The lemma's statement, in TLA+ syntax.
    public let statement: String

    public init(name: String, module: String, statement: String) {
        self.name = name
        self.module = module
        self.statement = statement
    }
}

/// Every library lemma, grouped by owning module in
/// registry order. See `LibraryLemma` for the citation
/// contract; docs/modeling.md lists the same table.
public let libraryLemmas: [LibraryLemma] = [
    // Naturals
    LibraryLemma(
        name: "NatSubsetInt", module: "Naturals",
        statement: #"\A n \in Nat : n \in Int"#),
    LibraryLemma(
        name: "NatNonnegative", module: "Naturals",
        statement: #"\A n \in Nat : n >= 0"#),
    LibraryLemma(
        name: "NatAddClosed", module: "Naturals",
        statement: #"\A a \in Nat, b \in Nat : a + b \in Nat"#),
    LibraryLemma(
        name: "NatDivClosed", module: "Naturals",
        statement: #"\A a \in Nat, b \in Nat : "#
            + #"b > 0 => a \div b \in Nat"#),
    LibraryLemma(
        name: "NatModClosed", module: "Naturals",
        statement: #"\A a \in Nat, b \in Nat : "#
            + #"b > 0 => a % b \in Nat"#),
    LibraryLemma(
        name: "NatModLt", module: "Naturals",
        statement: #"\A a \in Nat, b \in Nat : "#
            + #"b > 0 => a % b < b"#),
    LibraryLemma(
        name: "NatMulClosed", module: "Naturals",
        statement: #"\A a \in Nat, b \in Nat : a * b \in Nat"#),
    // Integers
    LibraryLemma(
        name: "IntAddClosed", module: "Integers",
        statement: #"\A a \in Int, b \in Int : a + b \in Int"#),
    LibraryLemma(
        name: "IntSubClosed", module: "Integers",
        statement: #"\A a \in Int, b \in Int : a - b \in Int"#),
    LibraryLemma(
        name: "IntNatOrNeg", module: "Integers",
        statement: #"\A n \in Int : n \in Nat \/ -n \in Nat"#),
    LibraryLemma(
        name: "IntSquareNonnegative", module: "Integers",
        statement: #"\A n \in Int : n * n >= 0"#),
    LibraryLemma(
        name: "IntLeTransitive", module: "Integers",
        statement: #"\A a \in Int, b \in Int, c \in Int : "#
            + #"a <= b /\ b <= c => a <= c"#),
    LibraryLemma(
        name: "DivModIdentity", module: "Integers",
        statement: #"\A a \in Int, b \in Int : "#
            + #"b # 0 => a = b * (a \div b) + (a % b)"#),
    LibraryLemma(
        name: "ModBounds", module: "Integers",
        statement: #"\A a \in Int, b \in Int : "#
            + #"b > 0 => a % b >= 0 /\ a % b < b"#),
    LibraryLemma(
        name: "ModBoundsNegative", module: "Integers",
        statement: #"\A a \in Int, b \in Int : "#
            + #"b < 0 => a % b <= 0 /\ a % b > b"#),
    LibraryLemma(
        name: "DivInInt", module: "Integers",
        statement: #"\A a \in Int, b \in Int : "#
            + #"b # 0 => a \div b \in Int"#),
    LibraryLemma(
        name: "ModInInt", module: "Integers",
        statement: #"\A a \in Int, b \in Int : "#
            + #"b # 0 => a % b \in Int"#),
    LibraryLemma(
        name: "DivNonnegative", module: "Integers",
        statement: #"\A a \in Int, b \in Int : "#
            + #"a >= 0 /\ b > 0 => a \div b >= 0"#),
    LibraryLemma(
        name: "DivLeDividend", module: "Integers",
        statement: #"\A a \in Int, b \in Int : "#
            + #"a >= 0 /\ b > 0 => a \div b <= a"#),
    LibraryLemma(
        name: "IntMulClosed", module: "Integers",
        statement: #"\A a \in Int, b \in Int : a * b \in Int"#),
    LibraryLemma(
        name: "MulNonnegative", module: "Integers",
        statement: #"\A a \in Int, b \in Int : "#
            + #"a >= 0 /\ b >= 0 => a * b >= 0"#),
    LibraryLemma(
        name: "MulNonpositive", module: "Integers",
        statement: #"\A a \in Int, b \in Int : "#
            + #"a >= 0 /\ b <= 0 => a * b <= 0"#),
    // Sequences. Element type is pinned to Int, the
    // fragment's sequence reading; the length facts
    // themselves do not depend on it.
    LibraryLemma(
        name: "LenInNat", module: "Sequences",
        statement: #"\A s \in Seq(Int) : Len(s) \in Nat"#),
    LibraryLemma(
        name: "AppendLen", module: "Sequences",
        statement: #"\A s \in Seq(Int), x \in Int : "#
            + #"Len(Append(s, x)) = Len(s) + 1"#),
    LibraryLemma(
        name: "ConcatLen", module: "Sequences",
        statement: #"\A s \in Seq(Int), t \in Seq(Int) : "#
            + #"Len(s \o t) = Len(s) + Len(t)"#),
    LibraryLemma(
        name: "TailLen", module: "Sequences",
        statement: #"\A s \in Seq(Int) : "#
            + #"Len(s) >= 1 => Len(Tail(s)) = Len(s) - 1"#),
    LibraryLemma(
        name: "EmptySeqLen", module: "Sequences",
        statement: #"Len(<<>>) = 0"#),
    LibraryLemma(
        name: "EmptySeq", module: "Sequences",
        statement: #"<<>> \in Seq(Int)"#),
    LibraryLemma(
        name: "AppendSeq", module: "Sequences",
        statement: #"\A s \in Seq(Int), x \in Int : "#
            + #"Append(s, x) \in Seq(Int)"#),
    LibraryLemma(
        name: "TailSeq", module: "Sequences",
        statement: #"\A s \in Seq(Int) : "#
            + #"Tail(s) \in Seq(Int)"#),
    LibraryLemma(
        name: "ConcatSeq", module: "Sequences",
        statement: #"\A s \in Seq(Int), t \in Seq(Int) : "#
            + #"s \o t \in Seq(Int)"#),
    LibraryLemma(
        name: "SubSeqSeq", module: "Sequences",
        statement: #"\A s \in Seq(Int), m \in Int, "#
            + #"n \in Int : SubSeq(s, m, n) \in Seq(Int)"#),
    LibraryLemma(
        name: "SeqNatSubsetInt", module: "Sequences",
        statement: #"\A s \in Seq(Nat) : s \in Seq(Int)"#),
    LibraryLemma(
        name: "HeadNat", module: "Sequences",
        statement: #"\A s \in Seq(Nat) : "#
            + #"Len(s) >= 1 => Head(s) \in Nat"#),
    LibraryLemma(
        name: "TailHeadNat", module: "Sequences",
        statement: #"\A s \in Seq(Nat) : "#
            + #"Len(s) >= 2 => Head(Tail(s)) \in Nat"#),
    LibraryLemma(
        name: "SeqElementNat", module: "Sequences",
        statement: #"\A s \in Seq(Nat) : \A i : "#
            + #"i \in 1..Len(s) => s[i] \in Nat"#),
    LibraryLemma(
        name: "ConcatHead", module: "Sequences",
        statement: #"\A s \in Seq(Int), t \in Seq(Int) : "#
            + #"Len(s) >= 1 => Head(s \o t) = Head(s)"#),
    LibraryLemma(
        name: "ConcatHeadEmpty", module: "Sequences",
        statement: #"\A s \in Seq(Int), t \in Seq(Int) : "#
            + #"Len(s) = 0 /\ Len(t) >= 1 "#
            + #"=> Head(s \o t) = Head(t)"#),
    LibraryLemma(
        name: "SubSeqHead", module: "Sequences",
        statement: #"\A s \in Seq(Int), m \in Int, "#
            + #"n \in Int : m >= 1 /\ m <= n "#
            + #"=> Head(SubSeq(s, m, n)) = s[m]"#),
    LibraryLemma(
        name: "ConcatElement", module: "Sequences",
        statement: #"\A s \in Seq(Int), t \in Seq(Int) : "#
            + #"\A i : (i \in 1..Len(s) "#
            + #"=> (s \o t)[i] = s[i]) "#
            + #"/\ (i > Len(s) "#
            + #"/\ i <= Len(s) + Len(t) "#
            + #"=> (s \o t)[i] = t[i - Len(s)])"#),
    LibraryLemma(
        name: "SubSeqElement", module: "Sequences",
        statement: #"\A s \in Seq(Int), m \in Int, "#
            + #"n \in Int : \A i : "#
            + #"m >= 1 /\ i >= 1 /\ i <= n - m + 1 "#
            + #"=> SubSeq(s, m, n)[i] = s[m + i - 1]"#),
    // FiniteSets. The set binders are unbounded; the
    // finiteness premise is part of each statement.
    LibraryLemma(
        name: "CardinalityInNat", module: "FiniteSets",
        statement: #"\A S : IsFiniteSet(S) "#
            + #"=> Cardinality(S) \in Nat"#),
    LibraryLemma(
        name: "EmptySetFinite", module: "FiniteSets",
        statement: #"IsFiniteSet({})"#),
    LibraryLemma(
        name: "EmptyCardinality", module: "FiniteSets",
        statement: #"Cardinality({}) = 0"#),
    LibraryLemma(
        name: "SingletonCardinality", module: "FiniteSets",
        statement: #"\A x \in Int : Cardinality({x}) = 1"#),
    LibraryLemma(
        name: "SingletonFinite", module: "FiniteSets",
        statement: #"\A x \in Int : IsFiniteSet({x})"#),
    LibraryLemma(
        name: "UnionFinite", module: "FiniteSets",
        statement: #"\A S : \A T : "#
            + #"IsFiniteSet(S) /\ IsFiniteSet(T) "#
            + #"=> IsFiniteSet(S \cup T)"#),
    LibraryLemma(
        name: "UnionCardinalityLe", module: "FiniteSets",
        statement: #"\A S : \A T : "#
            + #"IsFiniteSet(S) /\ IsFiniteSet(T) "#
            + #"=> Cardinality(S \cup T) "#
            + #"<= Cardinality(S) + Cardinality(T)"#),
    LibraryLemma(
        name: "IntersectCardinalityLe", module: "FiniteSets",
        statement: #"\A S : \A T : IsFiniteSet(S) "#
            + #"=> Cardinality(S \cap T) <= Cardinality(S)"#),
    LibraryLemma(
        name: "DifferenceCardinalityLe", module: "FiniteSets",
        statement: #"\A S : \A T : IsFiniteSet(S) "#
            + #"=> Cardinality(S \ T) <= Cardinality(S)"#),
    LibraryLemma(
        name: "SubsetFinite", module: "FiniteSets",
        statement: #"\A S : \A T : "#
            + #"IsFiniteSet(T) /\ S \subseteq T "#
            + #"=> IsFiniteSet(S)"#),
    LibraryLemma(
        name: "SubsetCardinalityLe", module: "FiniteSets",
        statement: #"\A S : \A T : "#
            + #"IsFiniteSet(T) /\ S \subseteq T "#
            + #"=> Cardinality(S) <= Cardinality(T)"#),
]

/// The standard modules an `EXTENDS` of the key module
/// also brings into scope, for library-lemma scoping:
/// the hierarchy the standard modules themselves
/// declare (Integers, Sequences, and FiniteSets each
/// extend Naturals; Reals extends Integers).
let libraryModuleHierarchy: [String: [String]] = [
    "Integers": ["Naturals"],
    "Sequences": ["Naturals"],
    "FiniteSets": ["Naturals"],
    "Reals": ["Integers", "Naturals"],
    "RealTime": ["Reals", "Integers", "Naturals"],
    "TLC": ["Naturals", "Sequences", "FiniteSets"],
    "Toolbox": ["Naturals", "FiniteSets", "TLC", "Sequences"],
]

/// The library lemma a citation names, when it is in
/// scope: a bare name whose owning module is extended,
/// or a qualified `Module!Name` naming the owner. A
/// lemma that exists but whose module is not extended
/// is returned separately so the caller can name the
/// missing `EXTENDS` in its reason instead of reporting
/// a bare unknown fact.
func resolveLibraryLemma(
    _ citation: String, extendedModules: Set<String>
) -> (lemma: LibraryLemma, inScope: Bool)? {
    let parts = citation.split(
        separator: "!", maxSplits: 1).map(String.init)
    let lemma: LibraryLemma?
    if parts.count == 2 {
        lemma = libraryLemmas.first {
            $0.module == parts[0] && $0.name == parts[1]
        }
    } else {
        lemma = libraryLemmas.first { $0.name == citation }
    }
    guard let lemma else { return nil }
    return (lemma, extendedModules.contains(lemma.module))
}

/// The modules in scope for library lemmas given the
/// module's `EXTENDS` list: the list itself plus the
/// standard hierarchy each entry brings.
func libraryModulesInScope(
    extends: [String]
) -> Set<String> {
    var scope = Set(extends)
    for name in extends {
        scope.formUnion(libraryModuleHierarchy[name] ?? [])
    }
    return scope
}
