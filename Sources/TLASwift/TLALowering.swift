/// Lowering a parsed TLA+ module (plus an optional .cfg) to the
/// common IR, so the existing checker and liveness engine run it.
///
/// Transition construction is the design constraint: successors of
/// an arbitrary `Next` predicate cannot be enumerated without
/// variable domains, so `Next` must have the generated/typical
/// shape — a disjunction of actions, each an existential over finite
/// (constant) domains of a conjunction of guards, primed equalities,
/// and `UNCHANGED`. Anything else is a clear error naming the
/// construct, and stays a TODO item.

struct TLAConfig {
    var specification: String?
    var initName: String?
    var nextName: String?
    var invariants: [String] = []
    var properties: [String] = []
    var constraints: [String] = []
    var actionConstraints: [String] = []
    var postconditions: [String] = []
    var view: String?
    var symmetry: String?
    var alias: String?
    var constants: [(name: String, value: Expr)] = []
    /// `CONSTANT name <- expr`: a definition substitution, as TLC
    /// allows for operators from extended modules (_TETrace).
    var overrides: [(name: String, value: Expr)] = []
    /// `Ballot <-[Voting] MCBallot`: a definition override
    /// scoped to one instantiated module (Paxos's .cfg).
    var scopedOverrides: [(
        name: String, module: String, value: Expr
    )] = []
    var checkDeadlock: Bool?
    var possible: [String] = []
    var reward: String?
}

private let tlaConfigKeywords: Set<String> = [
    "SPECIFICATION", "INIT", "NEXT", "INVARIANT", "INVARIANTS",
    "PROPERTY", "PROPERTIES", "CONSTRAINT", "CONSTRAINTS",
    "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS", "CONSTANTS", "CONSTANT",
    "CHECK_DEADLOCK", "SYMMETRY", "VIEW", "POSTCONDITION", "ALIAS",
    "_POSSIBLE", "_RL_REWARD",
]

func parseTLAConfig(source: String) throws(TLAError) -> TLAConfig {
    do {
        return try parseTLAConfigImpl(source: source)
    } catch let error {
        // A malformed .cfg is its own class (tla-ts's
        // TlaConfigError), not a spec parse error; the
        // line and message are the .cfg parser's own.
        switch error {
        case .parse(let line, let column, let message):
            throw TLAError.config(
                line: line, column: column, message: message)
        case .semantic(let line, let column, let message):
            throw TLAError.config(
                line: line, column: column, message: message)
        default:
            throw error
        }
    }
}

private func parseTLAConfigImpl(
    source: String
) throws(TLAError) -> TLAConfig {
    var parser = try TLAParser(source: source)
    var config = TLAConfig()
    while parser.current.kind != .end {
        guard case .identifier(let keyword) = parser.current.kind,
              tlaConfigKeywords.contains(keyword) else {
            throw parser.error(
                "expected a .cfg entry (SPECIFICATION, INVARIANT, "
                    + "CONSTANTS, ...), found '\(parser.current.text)'"
            )
        }
        parser.advance()
        switch keyword {
        case "SPECIFICATION":
            config.specification = try parseConfigName(&parser)
        case "INIT":
            config.initName = try parseConfigName(&parser)
        case "NEXT":
            config.nextName = try parseConfigName(&parser)
        case "INVARIANT", "INVARIANTS":
            config.invariants += try parseConfigNames(&parser)
        case "PROPERTY", "PROPERTIES":
            config.properties += try parseConfigNames(&parser)
        case "CONSTRAINT", "CONSTRAINTS":
            config.constraints += try parseConfigNames(&parser)
        case "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS":
            config.actionConstraints += try parseConfigNames(&parser)
        case "POSTCONDITION":
            config.postconditions += try parseConfigNames(&parser)
        case "_POSSIBLE":
            config.possible += try parseConfigNames(&parser)
        case "_RL_REWARD":
            config.reward = try parseConfigName(&parser)
        case "CONSTANTS", "CONSTANT":
            while case .identifier(let name) = parser.current.kind,
                  !tlaConfigKeywords.contains(name) {
                parser.advance()
                if parser.isSymbol("<-") {
                    parser.advance()
                    if parser.isSymbol("[") {
                        // `Ballot <-[Voting] MCBallot`: the
                        // override applies to Voting's Ballot
                        // definition, not the main module's.
                        parser.advance()
                        let scope = try parser.expectIdentifier().name
                        try parser.expectSymbol("]")
                        let value = try parser.parseExpr(
                            minPrecedence: 0, bullet: nil)
                        config.scopedOverrides.append((
                            name: name, module: scope, value: value))
                    } else {
                        let value = try parser.parseExpr(
                            minPrecedence: 0, bullet: nil)
                        config.overrides.append(
                            (name: name, value: value))
                    }
                    if parser.isSymbol(",") { parser.advance() }
                    continue
                }
                try parser.expectSymbol("=")
                if parser.isSymbol("["),
                   case .identifier = parser.peek(1).kind,
                   parser.isSymbol("]", at: 2) {
                    // `NoHash = [Nano]NoHashVal`
                    // (NanoBlockchain's cfg): the `=` form
                    // of the scoped definition override,
                    // pinning Nano's NoHash definition to
                    // the model value. A bracketed single
                    // identifier is not an expression on
                    // its own, so this cannot be confused
                    // with a record, function set, or
                    // EXCEPT value (those have more than
                    // the identifier inside the brackets).
                    parser.advance()
                    let scope = try parser.expectIdentifier().name
                    try parser.expectSymbol("]")
                    let value = try parser.parseExpr(
                        minPrecedence: 0, bullet: nil)
                    config.scopedOverrides.append((
                        name: name, module: scope, value: value))
                } else {
                    let value = try parser.parseExpr(
                        minPrecedence: 0, bullet: nil)
                    config.constants.append((name: name, value: value))
                }
                if parser.isSymbol(",") { parser.advance() }
            }
        case "CHECK_DEADLOCK":
            guard config.checkDeadlock == nil else {
                throw parser.error(
                    "the .cfg gives CHECK_DEADLOCK more than once")
            }
            guard case .identifier(let value) = parser.current.kind,
                  value == "TRUE" || value == "FALSE" else {
                throw parser.error("CHECK_DEADLOCK takes TRUE or FALSE")
            }
            parser.advance()
            config.checkDeadlock = value == "TRUE"
        case "SYMMETRY":
            guard config.symmetry == nil else {
                throw parser.error("the .cfg gives SYMMETRY more than once")
            }
            config.symmetry = try parseConfigName(&parser)
        case "VIEW":
            guard config.view == nil else {
                throw parser.error("the .cfg gives VIEW more than once")
            }
            config.view = try parseConfigName(&parser)
        case "ALIAS":
            guard config.alias == nil else {
                throw parser.error("the .cfg gives ALIAS more than once")
            }
            config.alias = try parseConfigName(&parser)
        default:
            throw parser.error("\(keyword) in a .cfg is not supported yet")
        }
    }
    return config
}

/// One .cfg name, possibly qualified through INSTANCE
/// (`SPECIFICATION I!Spec`): the joined spelling is the
/// generated definition's name.
private func parseConfigName(
    _ parser: inout TLAParser
) throws(TLAError) -> String {
    var name = try parser.expectIdentifier().name
    while parser.isSymbol("!"),
          case .identifier = parser.peek(1).kind {
        parser.advance()
        name += "!" + (try parser.expectIdentifier().name)
    }
    return name
}

private func parseConfigNames(
    _ parser: inout TLAParser
) throws(TLAError) -> [String] {
    var names: [String] = []
    while case .identifier(let name) = parser.current.kind,
          !tlaConfigKeywords.contains(name) {
        names.append(try parseConfigName(&parser))
        if parser.isSymbol(",") { parser.advance() }
    }
    // An empty section (every entry commented out, as in
    // acp's PROPERTIES) is accepted by TLC and means no
    // entries; the next keyword or the end follows.
    return names
}

private let tlaStandardModules: Set<String> = [
    "Integers", "Naturals", "Sequences", "FiniteSets", "TLC",
    "TLCExt", "Json", "Bags", "Randomization",
    // TLC override modules: the corpus ships a stub .tla whose
    // definitions the Java overrides replace (Warshall, Serialize,
    // ANY), so the stub is never read.
    "TransitiveClosure", "IOUtils", "AnySet",
    // TLC's internal modules, as the conformance corpus uses them:
    // _Possible (reachability tracking) and _JsonTrace (writing the
    // counterexample as JSON from a POSTCONDITION).
    "_Possible", "_JsonTrace",
]

/// Standard modules whose definitions are plain TLA+ (no Java
/// override), bundled as source and merged like a sibling module:
/// Reals (dummy definitions; TLC cannot evaluate real arithmetic),
/// RealTime (declares `now`; RTBound/RTnow are temporal forms TLC
/// cannot check, kept as harmless dummies), Toolbox (trace
/// exploration position), and _TLCTrace (a postcondition that
/// writes the counterexample; here it simply holds).
private let tlaBundledModules: [String: String] = [
    "Reals": """
        ---- MODULE Reals ----
        EXTENDS Integers
        Real == "Reals"
        Infinity == CHOOSE i : (i \\notin Real)
            /\\ (\\A r \\in Real : i > r)
        ====
        """,
    "RealTime": """
        ---- MODULE RealTime ----
        EXTENDS Reals
        VARIABLE now
        RTBound(A, v, D, E) == TLCGet("RTBound")
        RTnow(v) == TLCGet("RTnow")
        ====
        """,
    "Toolbox": """
        ---- MODULE Toolbox ----
        EXTENDS Naturals, FiniteSets, TLC
        _TETrace == CHOOSE f \\in [(Nat \\ {0}) -> STRING] : TRUE
        _TETraceLength == Cardinality(DOMAIN _TETrace)
        _TEPosition ==
            IF TLCGet("level") >= _TETraceLength
            THEN _TETraceLength
            ELSE IF TLCGet("level") = 0 THEN 1 ELSE TLCGet("level")
        ====
        """,
    "_TLCTrace": """
        ---- MODULE _TLCTrace ----
        _TLCTrace == TRUE
        ====
        """,
    // TLAPS is the proof module: its names are proof backends
    // and lemmas for TLAPM, which the checker ignores (as TLC
    // does). Bundled empty so `EXTENDS TLAPS` in a checked
    // spec loads; a TLAPS operator used in a checked
    // expression is still an unknown name.
    "TLAPS": """
        ---- MODULE TLAPS ----
        ====
        """,
    // The theorem libraries are proof-only in the same way:
    // their lemmas are BY facts for TLAPM, not operators a
    // checked expression calls.
    "FiniteSetTheorems": """
        ---- MODULE FiniteSetTheorems ----
        ====
        """,
    "NaturalsInduction": """
        ---- MODULE NaturalsInduction ----
        ====
        """,
    "FunctionTheorems": """
        ---- MODULE FunctionTheorems ----
        ====
        """,
    "FiniteSetsExtTheorems": """
        ---- MODULE FiniteSetsExtTheorems ----
        ====
        """,
    "SequencesExtTheorems": """
        ---- MODULE SequencesExtTheorems ----
        ====
        """,
    "SequenceTheorems": """
        ---- MODULE SequenceTheorems ----
        ====
        """,
    "FoldsTheorems": """
        ---- MODULE FoldsTheorems ----
        ====
        """,
    "GraphTheorems": """
        ---- MODULE GraphTheorems ----
        ====
        """,
    "WellFoundedInduction": """
        ---- MODULE WellFoundedInduction ----
        ====
        """,
    // CommunityModules (tlaplus/CommunityModules, MIT): the
    // modules real-world specs EXTEND most, bundled as plain
    // TLA+ definitions with equivalent formulations, merged
    // like a sibling module. Folds and FiniteSetsExt come
    // along because Functions and SequencesExt build on them.
    // Three formulations differ from upstream so they stay
    // evaluable without TLC's Java overrides, with the same
    // values on finite inputs: AllSubSeqs builds each
    // subsequence in index order (upstream folds over a
    // CHOOSE order, so the element order is unspecified
    // there), ReplaceAllSubSeqs scans left to right replacing
    // non-overlapping occurrences (upstream searches a
    // BoundedSeq space), and UndirectedGraphs'
    // AreConnectedIn / ConnectedComponents bound path length
    // by the node count (a simple path witnesses
    // connectivity; upstream quantifies over Seq(node),
    // which TLC cannot enumerate).
    // The CommunityModules Bitwise module: &, |, and ^^
    // over the naturals (SDP's Encrypt is `d ^^ k`), plus
    // the named forms. TLC overrides these with Java
    // two's-complement arithmetic; on Nat inputs the
    // recursive forms agree. A negative input is an
    // evaluation failure here, where TLC's override
    // would wrap -- a documented deviation.
    "Bitwise": #"""
        ---- MODULE Bitwise ----
        EXTENDS Naturals
        RECURSIVE BitAnd(_, _), BitOr(_, _), BitXor(_, _)
        BitAnd(a, b) ==
            IF a < 0 \/ b < 0
            THEN Assert(FALSE, "Bitwise on a negative number")
            ELSE IF a = 0 \/ b = 0 THEN 0
            ELSE (a % 2) * (b % 2)
                 + 2 * BitAnd(a \div 2, b \div 2)
        BitOr(a, b) ==
            IF a < 0 \/ b < 0
            THEN Assert(FALSE, "Bitwise on a negative number")
            ELSE IF a = 0 THEN b
            ELSE IF b = 0 THEN a
            ELSE (IF a % 2 = 1 \/ b % 2 = 1 THEN 1 ELSE 0)
                 + 2 * BitOr(a \div 2, b \div 2)
        BitXor(a, b) ==
            IF a < 0 \/ b < 0
            THEN Assert(FALSE, "Bitwise on a negative number")
            ELSE IF a = 0 THEN b
            ELSE IF b = 0 THEN a
            ELSE (IF a % 2 # b % 2 THEN 1 ELSE 0)
                 + 2 * BitXor(a \div 2, b \div 2)
        a & b == BitAnd(a, b)
        a | b == BitOr(a, b)
        a ^^ b == BitXor(a, b)
        ====
        """#,
    "Folds": #"""
        ---- MODULE Folds ----
        MapThenFoldSet(op(_,_), base, f(_), choose(_), S) ==
            LET iter[s \in SUBSET S] ==
                    IF s = {} THEN base
                    ELSE LET x == choose(s)
                         IN  op(f(x), iter[s \ {x}])
            IN  iter[S]
        ====
        """#,
    "Functions": #"""
        ---- MODULE Functions ----
        EXTENDS Integers, Folds
        Restrict(f, S) == [x \in S |-> f[x]]
        RestrictDomain(f, Test(_)) ==
            Restrict(f, {x \in DOMAIN f : Test(x)})
        RestrictValues(f, Test(_)) ==
            Restrict(f, {x \in DOMAIN f : Test(f[x])})
        IsRestriction(narrow, wide) ==
            /\ DOMAIN narrow \subseteq DOMAIN wide
            /\ \A x \in DOMAIN narrow \intersect DOMAIN wide :
                   narrow[x] = wide[x]
        Range(f) == {f[x] : x \in DOMAIN f}
        Pointwise(f, g, T(_,_)) ==
            [e \in DOMAIN f |-> T(f[e], g[e])]
        Inverse(f, S, T) ==
            [t \in T |-> CHOOSE s \in S :
                             t \in Range(f) => f[s] = t]
        AntiFunction(f) == Inverse(f, DOMAIN f, Range(f))
        IsInjective(f) ==
            \A a, b \in DOMAIN f : f[a] = f[b] => a = b
        Injection(S, T) == {M \in [S -> T] : IsInjective(M)}
        Surjection(S, T) ==
            {M \in [S -> T] : \A t \in T : \E s \in S : M[s] = t}
        Bijection(S, T) == Injection(S, T) \cap Surjection(S, T)
        ExistsInjection(S, T) == Injection(S, T) # {}
        ExistsSurjection(S, T) == Surjection(S, T) # {}
        ExistsBijection(S, T) == Bijection(S, T) # {}
        FoldFunctionOnSet(op(_,_), base, fun, indices) ==
            MapThenFoldSet(op, base, LAMBDA i : fun[i],
                           LAMBDA s : CHOOSE x \in s : TRUE,
                           indices)
        FoldFunction(op(_,_), base, fun) ==
            FoldFunctionOnSet(op, base, fun, DOMAIN fun)
        SumFunctionOnSet(fun, indices) ==
            FoldFunctionOnSet(+, 0, fun, indices)
        SumFunction(fun) == SumFunctionOnSet(fun, DOMAIN fun)
        ====
        """#,
    "FiniteSetsExt": #"""
        ---- MODULE FiniteSetsExt ----
        EXTENDS Integers, FiniteSets, Folds, Functions
        FoldSet(op(_,_), base, set) ==
            MapThenFoldSet(op, base, LAMBDA x : x,
                           LAMBDA s : CHOOSE x \in s : TRUE, set)
        SumSet(set) == FoldSet(+, 0, set)
        ProductSet(set) == FoldSet(LAMBDA x, y : x * y, 1, set)
        ReduceSet(op(_,_), set, acc) == FoldSet(op, acc, set)
        MapThenSumSet(op(_), set) ==
            MapThenFoldSet(+, 0, op,
                           LAMBDA s : CHOOSE x \in s : TRUE, set)
        FlattenSet(S) == UNION S
        SymDiff(A, B) == (A \ B) \cup (B \ A)
        Quantify(S, P(_)) == Cardinality({s \in S : P(s)})
        kSubset(k, S) == {s \in SUBSET S : Cardinality(s) = k}
        Max(S) == CHOOSE x \in S : \A y \in S : x >= y
        Min(S) == CHOOSE x \in S : \A y \in S : x =< y
        Choices(Sets) ==
            LET ChoiceFunction(Ts) ==
                    {f \in [Ts -> UNION Ts] :
                        \A T \in Ts : f[T] \in T}
            IN  {Range(f) : f \in ChoiceFunction(Sets)}
        ChooseUnique(S, P(_)) ==
            CHOOSE x \in S : P(x) /\ \A y \in S : P(y) => y = x
        ====
        """#,
    "SequencesExt": #"""
        ---- MODULE SequencesExt ----
        EXTENDS Sequences, Naturals, FiniteSets, FiniteSetsExt,
                Folds, Functions, Bags, TLC
        ToSet(s) == {s[i] : i \in DOMAIN s}
        ToBag(s) ==
            [x \in Range(s) |->
                Cardinality({i \in DOMAIN s : s[i] = x})]
        SetToSeq(S) ==
            CHOOSE f \in [1..Cardinality(S) -> S] : IsInjective(f)
        SetToSeqs(S) ==
            LET D == 1..Cardinality(S)
            IN  {f \in [D -> S] :
                    \A i, j \in D : i # j => f[i] # f[j]}
        SetToSortSeq(S, op(_,_)) == SortSeq(SetToSeq(S), op)
        SetToAllKPermutations(S) ==
            UNION {SetToSeqs(s) : s \in SUBSET S}
        TupleOf(set, n) == [1..n -> set]
        SeqOf(set, n) == UNION {[1..m -> set] : m \in 0..n}
        BoundedSeq(S, n) == SeqOf(S, n)
        Contains(s, e) == \E i \in 1..Len(s) : s[i] = e
        IsSorted(s, op(_,_)) ==
            \A i, j \in 1..Len(s) : i < j => op(s[i], s[j])
        Reverse(s) == [i \in 1..Len(s) |-> s[Len(s) - i + 1]]
        Remove(s, e) == SelectSeq(s, LAMBDA t : t # e)
        ReplaceAll(s, old, new) ==
            [i \in 1..Len(s) |-> IF s[i] = old THEN new ELSE s[i]]
        SelectInSeq(seq, Test(_)) ==
            LET I == {i \in 1..Len(seq) : Test(seq[i])}
            IN  IF I # {} THEN Min(I) ELSE 0
        SelectInSubSeq(seq, from, to, Test(_)) ==
            LET I == {i \in from..to : Test(seq[i])}
            IN  IF I # {} THEN Min(I) ELSE 0
        SelectLastInSeq(seq, Test(_)) ==
            LET I == {i \in 1..Len(seq) : Test(seq[i])}
            IN  IF I # {} THEN Max(I) ELSE 0
        SelectLastInSubSeq(seq, from, to, Test(_)) ==
            LET I == {i \in from..to : Test(seq[i])}
            IN  IF I # {} THEN Max(I) ELSE 0
        InsertAt(s, i, e) ==
            SubSeq(s, 1, i - 1) \o <<e>> \o SubSeq(s, i, Len(s))
        ReplaceAt(s, i, e) == [s EXCEPT ![i] = e]
        RemoveAt(s, i) ==
            SubSeq(s, 1, i - 1) \o SubSeq(s, i + 1, Len(s))
        RemoveFirst(s, e) ==
            IF \E i \in 1..Len(s) : s[i] = e
            THEN RemoveAt(s, SelectInSeq(s, LAMBDA v : v = e))
            ELSE s
        RemoveFirstMatch(s, Test(_)) ==
            IF \E i \in 1..Len(s) : Test(s[i])
            THEN RemoveAt(s, SelectInSeq(s, Test))
            ELSE s
        Cons(elt, seq) == <<elt>> \o seq
        Snoc(elt, seq) == Append(seq, elt)
        Front(s) == SubSeq(s, 1, Len(s) - 1)
        Last(s) == s[Len(s)]
        IsPrefix(s, t) ==
            Len(s) <= Len(t)
                /\ SubSeq(s, 1, Len(s)) = SubSeq(t, 1, Len(s))
        IsStrictPrefix(s, t) == IsPrefix(s, t) /\ s # t
        IsSuffix(s, t) == IsPrefix(Reverse(s), Reverse(t))
        IsStrictSuffix(s, t) == IsSuffix(s, t) /\ s # t
        Prefixes(s) == {SubSeq(s, 1, l) : l \in 0..Len(s)}
        CommonPrefixes(S) ==
            LET P == UNION {Prefixes(seq) : seq \in S}
            IN  {prefix \in P : \A t \in S : IsPrefix(prefix, t)}
        LongestCommonPrefix(S) ==
            CHOOSE longest \in CommonPrefixes(S) :
                \A other \in CommonPrefixes(S) :
                    Len(other) <= Len(longest)
        Suffixes(s) ==
            {SubSeq(s, l, Len(s)) : l \in 1..Len(s)} \cup {<<>>}
        SeqMod(a, b) == IF a % b = 0 THEN b ELSE a % b
        FoldSeq(op(_,_), base, seq) == FoldFunction(op, base, seq)
        FoldLeft(op(_,_), base, seq) ==
            MapThenFoldSet(LAMBDA x, y : op(y, x), base,
                           LAMBDA i : seq[i],
                           LAMBDA S : Max(S),
                           DOMAIN seq)
        FoldRight(op(_,_), seq, base) ==
            MapThenFoldSet(op, base,
                           LAMBDA i : seq[i],
                           LAMBDA S : Min(S),
                           DOMAIN seq)
        FoldLeftDomain(op(_,_), base, seq) ==
            FoldLeft(op, base, [i \in DOMAIN seq |-> i])
        FoldRightDomain(op(_,_), seq, base) ==
            FoldRight(op, [i \in DOMAIN seq |-> i], base)
        FlattenSeq(seqs) ==
            IF Len(seqs) = 0 THEN seqs
            ELSE LET flatten[i \in 1..Len(seqs)] ==
                        IF i = 1 THEN seqs[i]
                        ELSE flatten[i - 1] \o seqs[i]
                 IN  flatten[Len(seqs)]
        Zip(s, t) ==
            LET l == IF Len(s) <= Len(t) THEN Len(s) ELSE Len(t)
            IN  [i \in 1..l |-> <<s[i], t[i]>>]
        Interleave(s, t) ==
            CASE Len(s) = Len(t) /\ Len(s) > 0 ->
                    LET u[i \in 1..Len(s)] ==
                            IF i = 1
                            THEN << <<s[i]>> >> \o << <<t[i]>> >>
                            ELSE u[i - 1] \o << <<s[i]>> >>
                                             \o << <<t[i]>> >>
                    IN  Last(u)
              [] Len(s) = Len(t) /\ Len(s) = 0 -> <<>>
        SubSeqs(s) ==
            {SubSeq(s, i + 1, j) : i, j \in 0..Len(s)}
        AllSubSeqs(s) ==
            {[i \in 1..Cardinality(D) |->
                 s[SetToSortSeq(D, <)[i]]] : D \in SUBSET DOMAIN s}
        IndexFirstSubSeq(s, t) ==
            LET last == CHOOSE i \in 0..Len(t) :
                            /\ s \in SubSeqs(SubSeq(t, 1, i))
                            /\ \A j \in 0..i - 1 :
                                   s \notin SubSeqs(SubSeq(t, 1, j))
            IN  last - (Len(s) - 1)
        ReplaceSubSeqAt(i, r, s, t) ==
            SubSeq(t, 1, i - 1) \o r
                \o SubSeq(t, i + Len(s), Len(t))
        ReplaceFirstSubSeq(r, s, t) ==
            IF s \in SubSeqs(t)
            THEN ReplaceSubSeqAt(IndexFirstSubSeq(s, t), r, s, t)
            ELSE t
        ReplaceAllSubSeqs(r, s, t) ==
            IF Len(s) = 0 /\ Len(t) = 0 THEN r
            ELSE IF Len(s) = 0
                 THEN FlattenSeq(Interleave(
                          [i \in 1..Len(t) |-> r],
                          [i \in 1..Len(t) |-> <<t[i]>>]))
                 ELSE LET scan[k \in 0..Len(t)] ==
                             IF k = Len(t) THEN <<>>
                             ELSE IF Len(s) <= Len(t) - k
                                     /\ SubSeq(t, k + 1,
                                                k + Len(s)) = s
                                  THEN r \o scan[k + Len(s)]
                                  ELSE <<t[k + 1]>>
                                           \o scan[k + 1]
                      IN  scan[0]
        ====
        """#,
    "UndirectedGraphs": #"""
        ---- MODULE UndirectedGraphs ----
        EXTENDS Naturals, Sequences, FiniteSets
        IsUndirectedGraph(G) ==
            /\ G = [node |-> G.node, edge |-> G.edge]
            /\ \A e \in G.edge :
                   \E a, b \in G.node : e = {a, b}
        IsLoopFreeUndirectedGraph(G) ==
            /\ G = [node |-> G.node, edge |-> G.edge]
            /\ \A e \in G.edge :
                   \E a, b \in G.node : a # b /\ e = {a, b}
        UndirectedSubgraph(G) ==
            {H \in [node : SUBSET G.node, edge : SUBSET G.edge] :
                IsUndirectedGraph(H)}
        Path(G) ==
            {p \in Seq(G.node) :
                /\ p # <<>>
                /\ \A i \in 1..(Len(p) - 1) :
                       {p[i], p[i + 1]} \in G.edge}
        SimplePath(G) ==
            {p \in Path(G) :
                \A i, j \in 1..Len(p) : p[i] = p[j] => i = j}
        AreConnectedIn(m, n, G) ==
            \E p \in UNION {[1..k -> G.node] :
                                 k \in 1..Cardinality(G.node)} :
                /\ p[1] = m /\ p[Len(p)] = n
                /\ \A i \in 1..(Len(p) - 1) :
                       {p[i], p[i + 1]} \in G.edge
        ConnectedComponents(G) ==
            LET IsCC(S) ==
                    /\ S # {}
                    /\ \A m, n \in S :
                           \E p \in UNION {[1..k -> S] :
                                                k \in 1..Cardinality(S)} :
                               /\ p[1] = m /\ p[Len(p)] = n
                               /\ \A i \in 1..Len(p) - 1 :
                                      {p[i], p[i + 1]} \in G.edge
            IN  {S \in SUBSET G.node :
                    /\ IsCC(S)
                    /\ \A T \in SUBSET G.node :
                           S \subseteq T /\ S # T => ~IsCC(T)}
        IsStronglyConnected(G) == ConnectedComponents(G) = {G.node}
        UndirectedGraphs(S) ==
            [node : {S},
             edge : SUBSET {{s, t} : <<s, t>> \in S \X S}]
        ====
        """#,
    // The upstream LOCAL helpers are prefixed here: LOCAL is
    // not enforced by the merge, so an unprefixed `concurrent`
    // would collide with a user definition of the same name.
    "VectorClocks": #"""
        ---- MODULE VectorClocks ----
        EXTENDS Naturals, Sequences, Functions
        VectorClocksConcurrent(v1, v2) ==
            \E i, j \in DOMAIN v1 :
                i # j /\ v1[i] < v2[i] /\ v1[j] > v2[j]
        VectorClocksHappenedBefore(v1, v2) ==
            /\ \A i \in DOMAIN v1 : v1[i] <= v2[i]
            /\ \E i \in DOMAIN v1 : v1[i] < v2[i]
        IsCausalOrder(log, clock(_)) ==
            \A i \in 1..Len(log) :
                \A j \in 1..(i - 1) :
                    LET Fill(c, D) ==
                            [d \in D |->
                                IF d \in DOMAIN c THEN c[d] ELSE 0]
                        D == DOMAIN clock(log[i])
                                 \cup DOMAIN clock(log[j])
                        vci == Fill(clock(log[i]), D)
                        vcj == Fill(clock(log[j]), D)
                    IN  VectorClocksHappenedBefore(vcj, vci)
                            \/ VectorClocksConcurrent(vcj, vci)
        \* CausalOrder(log, clock, node, domain) is a
        \* native builtin (Semantics.swift): upstream
        \* chooses a permutation out of the whole function
        \* set, which this checker caps enumeration of.
        ====
        """#,
    // SVG element constructors build records, as upstream.
    // SVGElemToString is TRUE upstream too (TLC overrides it);
    // SVGSerialize is overridden by TLC to write a file and
    // return TRUE, and here returns TRUE writing nothing, so
    // animation specs check with the same verdicts and state
    // counts but produce no frames.
    "SVG": #"""
        ---- MODULE SVG ----
        EXTENDS Integers, Sequences, TLC
        SVGMerge(r1, r2) ==
            LET D1 == DOMAIN r1
                D2 == DOMAIN r2
            IN  [k \in D1 \cup D2 |->
                    IF k \in D1 THEN r1[k] ELSE r2[k]]
        SVGElem(_name, _attrs, _children, _innerText) ==
            [name |-> _name, attrs |-> _attrs,
             children |-> _children, innerText |-> _innerText]
        Line(x1, y1, x2, y2, attrs) ==
            SVGElem("line",
                    SVGMerge([x1 |-> ToString(x1),
                              y1 |-> ToString(y1),
                              x2 |-> ToString(x2),
                              y2 |-> ToString(y2)], attrs),
                    <<>>, "")
        Circle(cx, cy, r, attrs) ==
            SVGElem("circle",
                    SVGMerge([cx |-> ToString(cx),
                              cy |-> ToString(cy),
                              r |-> ToString(r)], attrs),
                    <<>>, "")
        Rect(x, y, w, h, attrs) ==
            SVGElem("rect",
                    SVGMerge([x |-> ToString(x),
                              y |-> ToString(y),
                              width |-> ToString(w),
                              height |-> ToString(h)], attrs),
                    <<>>, "")
        Text(x, y, text, attrs) ==
            SVGElem("text",
                    SVGMerge([x |-> ToString(x),
                              y |-> ToString(y)], attrs),
                    <<>>, text)
        Image(x, y, width, height, href, attrs) ==
            SVGElem("image",
                    SVGMerge("xlink:href" :> href
                                 @@ "x" :> ToString(x)
                                 @@ "y" :> ToString(y)
                                 @@ "width" :> ToString(width)
                                 @@ "height" :> ToString(height),
                             attrs),
                    <<>>, "")
        Group(children, attrs) ==
            SVGElem("g", attrs, children, "")
        Svg(children, attrs) ==
            SVGElem("svg", attrs, children, "")
        SVGDoc(children, vbX, vbY, vbW, vbH, attrs) ==
            LET svgAttrs ==
                    "xmlns:xlink" :> "http://www.w3.org/1999/xlink"
                        @@ "xmlns" :> "http://www.w3.org/2000/svg"
                        @@ "viewBox" :> ToString(vbX) \o " "
                                            \o ToString(vbY) \o " "
                                            \o ToString(vbW) \o " "
                                            \o ToString(vbH)
            IN  Svg(<<children>>, SVGMerge(svgAttrs, attrs))
        SVGElemToString(elem) == TRUE
        NodeOfRingNetwork(cx, cy, r, n, m) == [x |-> 0, y |-> 0]
        NodesOfDirectedMultiGraph(nodes, edges, options) ==
            CHOOSE f \in [nodes -> [x : Int, y : Int]] : TRUE
        PointOnLine(from, to, segment) ==
            [x |-> from.x + (to.x - from.x) \div segment,
             y |-> from.y + (to.y - from.y) \div segment]
        SVGSerialize(svg, frameNamePrefix, frameNumber) == TRUE
        ====
        """#,
]

private let tlaBuiltinOperators: [String: ClosedRange<Int>] = [
    "Len": 1...1, "Head": 1...1, "Tail": 1...1, "Append": 2...2,
    "SubSeq": 3...3, "Cardinality": 1...1, "IsFiniteSet": 1...1,
    "PrintT": 1...1, "-.": 1...1, "Print": 2...2, "Assert": 2...2, "Seq": 1...1,
    "SelectSeq": 2...2, "SortSeq": 2...2, "ToString": 1...1,
    "Permutations": 1...1,
    // TLC registers.
    "TLCGet": 1...1, "TLCSet": 2...2,
    // TLCExt.
    "AssertEq": 2...2, "AssertError": 2...2, "TLCCache": 2...2,
    "TLCFP": 1...1, "TLCModelValue": 1...1, "TLCGetOrDefault": 2...2,
    "TLCEvalDefinition": 1...1, "TLCGetAndSet": 4...4, "ToTrace": 1...1,
    "PickSuccessor": 1...1, "TLCNoOp": 1...1, "TLCDefer": 1...1,
    // Json.
    "ToJson": 1...1, "ToJsonArray": 1...1, "ToJsonObject": 1...1,
    "JsonSerialize": 2...2, "JsonDeserialize": 1...1,
    "ndJsonSerialize": 2...2, "ndJsonDeserialize": 1...1,
    // Bags.
    "IsABag": 1...1, "BagToSet": 1...1, "SetToBag": 1...1,
    "BagUnion": 1...1, "BagCardinality": 1...1, "CopiesIn": 2...2,
    "BagIn": 2...2, "BagOfAll": 2...2, "SubBag": 1...1,
    "TLCEval": 1...1,
    // Randomization.
    "RandomSubset": 2...2, "RandomSetOfSubsets": 3...3,
    "TestRandomSetOfSubsets": 3...3,
    "RandomElement": 1...1, "RandomSubsetSet": 3...3,
    // TransitiveClosure / IOUtils overrides.
    "Warshall": 1...1, "CausalOrder": 4...4, "Serialize": 3...3, "Deserialize": 2...2,
    // IOUtils: parse an environment string as an integer
    // (TestGraphs' Workers).
    "atoi": 1...1,
    // _Possible / _JsonTrace.
    "_Track": 2...2, "_CheckName": 1...1, "_JsonTrace": 0...0,
]

private let tlaBuiltinIdentifiers: Set<String> = [
    "Nat", "Int", "STRING", "Any", "ANY",
    // TLCExt / Bags / _Possible state-level identifiers.
    "Trace", "CounterExample", "EmptyBag", "_Counts", "_PrintCounts",
    // IOUtils: the process environment as a record.
    "IOEnv",
]

/// Model checks a TLA+ module. `config` is the text of the `.cfg`
/// file (SPECIFICATION / INVARIANT / PROPERTY / CONSTANTS / ...);
/// without one, the specification is taken from `Spec` (or the
/// `Init`/`Next` definitions) and invariants and properties are
/// inferred from definitions — a documented deviation from TLC,
/// which checks nothing without a .cfg, matching the convenience of
/// `tla file.swift`. Deadlock is reported only when asked for, by
/// `checkDeadlock` or `CHECK_DEADLOCK TRUE` in the .cfg.
public func checkTLA(
    source: String,
    config: String? = nil,
    maxStates: Int = 10_000,
    checkDeadlock: Bool = false,
    options: CheckOptions = CheckOptions(),
    modules: [String: String] = [:]
) throws(TLAError) -> CheckResult {
    guard maxStates > 0 else {
        throw TLAError.invalidBound(maxStates)
    }
    return try runWithLargeStack { () throws(TLAError) -> CheckResult in
        try checkTLAImpl(
            source: source, config: config,
            maxStates: maxStates, checkDeadlock: checkDeadlock,
            options: options, modules: modules
        )
    }
}

private func checkTLAImpl(
    source: String,
    config: String?,
    maxStates: Int,
    checkDeadlock: Bool,
    options: CheckOptions,
    modules: [String: String]
) throws(TLAError) -> CheckResult {
    TLCRuntime.shared.runLock.lock()
    defer { TLCRuntime.shared.runLock.unlock() }
    var parser = try TLAParser(source: source)
    let module = try parser.parseModule()
    let parsedConfig: TLAConfig?
    if let config {
        parsedConfig = try parseTLAConfig(source: config)
    } else {
        parsedConfig = nil
    }
    // Registers, Trace, and statistics start fresh for each run, as
    // in TLC; ASSUME evaluation during lowering may already set them.
    TLCRuntime.shared.reset()
    // UniqueString intern order: module text first, then the
    // .cfg and sibling modules, as TLC parses them.
    TLCRuntime.shared.seedInternOrder(internOrderNames(in: source))
    if let config {
        TLCRuntime.shared.seedInternOrder(internOrderNames(in: config))
    }
    for moduleSource in modules.values.sorted() {
        TLCRuntime.shared.seedInternOrder(
            internOrderNames(in: moduleSource))
    }
    // Init evaluation during lowering may already read
    // TLCGet("config") / -D properties.
    TLCRuntime.shared.defines = options.defines
    TLCRuntime.shared.simulating = options.simulation != nil
    TLCRuntime.shared.coverage = options.coverage
    TLCRuntime.shared.toolMode = options.toolMode
    TLCRuntime.shared.configRecord = configRecord(
        options: options,
        deadlock: options.deadlockChecking
            ?? (checkDeadlock || (parsedConfig?.checkDeadlock ?? false)))
    if options.simulation != nil {
        // Diameter in simulation counts the current trace, and
        // Init may already read it during lowering.
        TLCRuntime.shared.diameter = 1
    }
    var lowering = TLALowering(
        module: module, config: parsedConfig, moduleSources: modules)
    var model = try lowering.lower()
    for text in options.runtimeInvariants {
        var expressionParser = try TLAParser(source: text)
        let expression = try expressionParser.parseExpr(
            minPrecedence: 0, bullet: nil)
        model.invariants.append(AnalyzedInvariant(
            name: "-inv", expression: expression, line: 0))
    }
    return try runCheck(
        model: model, maxStates: maxStates,
        checkDeadlock: checkDeadlock || (parsedConfig?.checkDeadlock ?? false),
        options: options
    )
}

/// Lowers a TLA+ module without running a check: the abstract
/// contract of an `@refines` mapping (Refinement.swift).
func lowerTLAModule(
    source: String, config: TLAConfig?, modules: [String: String]
) throws(TLAError) -> (module: TLAModule, model: AnalyzedModel) {
    var parser = try TLAParser(source: source)
    let module = try parser.parseModule()
    var lowering = TLALowering(
        module: module, config: config, moduleSources: modules)
    let model = try lowering.lower()
    // The lowered module, not the parsed one: merging
    // EXTENDS/INSTANCE has augmented its `extends` with
    // the standard modules sibling modules bring in,
    // which is what library-lemma scoping reads.
    return (lowering.module, model)
}

struct TLALowering {
    var module: TLAModule
    let config: TLAConfig?
    /// Sibling module sources by name, for EXTENDS / INSTANCE
    /// module loading (the CLI reads the `.tla` files beside the
    /// module). Parsed on demand, only when named.
    var moduleSources: [String: String] = [:]
    var loadedModules: [String: TLAModule] = [:]
    var mergedExtends: Set<String> = []
    var definitions: [String: TLAModule.Definition] = [:]
    /// INSTANCE-expanded definitions whose body primes a
    /// substituted expression (`v <- x + 1`, body `v' = 1`).
    /// In a PROPERTY (the refinement mapping shape) the
    /// primed expression reads the after state and checks
    /// fine; in Next, TLC cannot assign through it and the
    /// evaluation fails, so action extraction traps there.
    var primedSubstitutedDefinitions: Set<String> = []
    var constantValues: [String: Value] = [:]
    var fairness: [(
        isStrong: Bool, action: Expr, binders: [TLABinder],
        subscriptExpression: Expr
    )] = []
    /// Fairness entries already applied (applyFairness runs
    /// once for Spec fairness and again after PROPERTY
    /// classification; only new entries are processed).
    var appliedFairnessCount = 0
    var formulaFairness: [FormulaFairness] = []
    var specProperties: [(name: String, body: Expr)] = []
    /// `<>[][A]_e` Spec conjuncts, as assumptions.
    var specAssumptions: [(name: String, body: Expr)] = []
    var specStepAssumptions: [(
        step: Expr, subscriptExpression: Expr
    )] = []
    var initName: String?
    var nextName: String?
    var specName: String?
    var viewName: String?
    var symmetryPermutations: [Permutation] = []
    var assumeOnly = false
    var hasNextRelation = true
    /// Cached definitionOperators table, so closed
    /// constant memoisation (OperatorBox) survives
    /// across the many lowering evaluations. Keyed by
    /// the definitions list and constant names it was
    /// built from; a mutation rebuilds it.
    final class DefinitionOperatorsCache {
        var definitions: [TLAModule.Definition]?
        var constantNames: Set<String>?
        var table: OperatorTable?
    }
    var definitionOperatorsCache = DefinitionOperatorsCache()

    var variableNames: Set<String> { Set(module.variables) }

    func semanticError(
        _ message: String, line: Int? = nil, column: Int = 0
    ) -> TLAError {
        .semantic(
            line: line, column: column > 0 ? column : nil,
            message: message)
    }

    /// Parse a sibling module by name, on demand.
    mutating func loadModule(_ name: String) throws(TLAError) -> TLAModule? {
        if let loaded = loadedModules[name] { return loaded }
        guard let source = moduleSources[name]
            ?? tlaBundledModules[name] else { return nil }
        var parser = try TLAParser(source: source)
        let parsed = try parser.parseModule()
        loadedModules[name] = parsed
        return parsed
    }

    /// EXTENDS of a sibling module: its declarations and
    /// definitions come into scope (recursively), as in SANY. A
    /// name the main module also declares wins, so a user module
    /// named like a standard one (`Strings.tla`) contributes its
    /// own definitions. Standard and override modules need no
    /// file. An EXTENDS with no sibling file is an error.
    mutating func mergeExtends() throws(TLAError) {
        var queue = module.extends
        var merged = mergedExtends
        while !queue.isEmpty {
            let name = queue.removeFirst()
            if tlaStandardModules.contains(name) || merged.contains(name) {
                continue
            }
            merged.insert(name)
            guard let extended = try loadModule(name) else {
                throw TLAError.missingModule(
                    name: name,
                    message: "EXTENDS \(name): no such module "
                        + "(no \(name).tla beside the module, and it "
                        + "is not a standard module)")
            }
            queue += extended.extends
            for standard in extended.extends
            where tlaStandardModules.contains(standard)
                && !module.extends.contains(standard) {
                module.extends.append(standard)
            }
            let existingDefinitions = Set(module.definitions.map(\.name))
            for definition in extended.definitions
            where !existingDefinitions.contains(definition.name) {
                module.definitions.append(definition)
            }
            for constant in extended.constants
            where !module.constants.contains(constant) {
                module.constants.append(constant)
            }
            for variable in extended.variables
            where !module.variables.contains(variable) {
                module.variables.append(variable)
            }
            module.assumptions += extended.assumptions
            module.namedAssumptions += extended.namedAssumptions
            module.instances += extended.instances
            // Theorems travel too: MCVoting reads Voting's
            // `QuorumNonEmpty!:` statement.
            for theorem in extended.theorems
            where !module.theorems.contains(where: {
                $0.name != nil && $0.name == theorem.name
            }) {
                module.theorems.append(theorem)
            }
            // A RECURSIVE declaration travels with its
            // definition (CarTalk's Sum is declared in the
            // EXTENDed module, not the model module).
            for declaration in extended.recursiveDeclarations
            where !module.recursiveDeclarations.contains(
                where: { $0.name == declaration.name }) {
                module.recursiveDeclarations.append(declaration)
            }
            for (innerName, inner) in extended.innerModules
            where module.innerModules[innerName] == nil {
                module.innerModules[innerName] = inner
            }
        }
        mergedExtends = merged
    }

    /// INSTANCE expansion: a bare instance of a standard module
    /// is an EXTENDS; a named one makes its operators available
    /// qualified (`M!BagIn`, dispatched to the builtin by suffix).
    /// An instance of a sibling or inner module generates one
    /// definition per inner definition, qualified by the
    /// instance name when named, with WITH substitutions and
    /// inner references rewritten. An instantiated module may
    /// itself contain an INSTANCE (glowingRaccoon's stages
    /// instantiates clean; Paxos's Voting instantiates
    /// Consensus): expansion recurses, composing the
    /// substitutions and prefixing the qualified names
    /// (`stagesInstance!cleanInstance!Spec`).
    mutating func expandInstances() throws(TLAError) {
        for instance in module.instances {
            try expandInstance(
                instance,
                prefix: instance.name.map { "\($0)!" } ?? "",
                substitutions: instance.substitutions,
                scopeNames: Set(module.definitions.map(\.name)),
                depth: 0)
        }
    }

    private mutating func expandInstance(
        _ instance: TLAModule.Instance,
        prefix: String,
        substitutions: [(name: String, value: Expr)],
        scopeNames: Set<String>,
        depth: Int
    ) throws(TLAError) {
        guard depth < 32 else {
            throw semanticError(
                "INSTANCE expansion is too deep (recursive "
                    + "instantiation?)", line: instance.line)
        }
        if tlaStandardModules.contains(instance.module) {
            if instance.name == nil,
               !module.extends.contains(instance.module) {
                module.extends.append(instance.module)
            }
            return
        }
        let loaded = try loadModule(instance.module)
        guard let inner = module.innerModules[instance.module]
            ?? loaded else {
            throw TLAError.missingModule(
                name: instance.module, line: instance.line,
                message: "INSTANCE \(instance.module): "
                    + "no such module "
                    + "(no \(instance.module).tla beside the "
                    + "module, and it is not a standard or inner "
                    + "module)")
        }
        for name in inner.extends
        where !module.extends.contains(name) {
            module.extends.append(name)
        }
        let innerNames = Set(inner.definitions.map(\.name))
        // Qualified names of the inner module's own named
        // instances (`cleanInstance!Spec` inside stages):
        // references to them in inner definitions are
        // renamed under this instance's prefix, and the
        // instances themselves expand recursively below.
        var qualifiedInnerNames: Set<String> = []
        for innerInstance in inner.instances {
            guard !tlaStandardModules.contains(innerInstance.module)
            else { continue }
            let nestedLoaded = try loadModule(innerInstance.module)
            if let nested = module.innerModules[innerInstance.module]
                ?? nestedLoaded {
                for definition in nested.definitions {
                    if let innerInstanceName = innerInstance.name {
                        qualifiedInnerNames.insert(
                            "\(innerInstanceName)!\(definition.name)")
                    } else if !innerNames.contains(definition.name) {
                        // A bare INSTANCE inside the inner
                        // module: its definitions are plain
                        // names there, prefixed here.
                        qualifiedInnerNames.insert(definition.name)
                    }
                }
            }
        }
        // A substitution value may bind or read a name the
        // inner definition also binds (German's
        // `cache <- [i \in NODE |-> cache[i].state]` under
        // the abstract `\A i, j \in NODE`): alpha-rename
        // the inner binders first, or the inserted value
        // is captured / reads as a rebinding.
        let substitutionNames = substitutions.reduce(
            into: Set<String>()
        ) { $0.formUnion(namesAppearing(in: $1.value)) }
        var freshCounter = 0
        for definition in inner.definitions {
            var taken = substitutionNames
                .union(namesAppearing(in: definition.body))
                .union(innerNames)
                .union(module.definitions.map(\.name))
                .union(module.variables)
                .union(module.constants)
            func freshName(_ name: String) -> String {
                var candidate: String
                repeat {
                    freshCounter += 1
                    candidate = "\(name)__inst\(freshCounter)"
                } while taken.contains(candidate)
                taken.insert(candidate)
                return candidate
            }
            // A parameter colliding with a substitution
            // binder (`SendReq(i)` receiving
            // `cache <- [i \in NODE |-> ...]`) is renamed
            // too: the inserted binder would otherwise
            // rebind it.
            var parameters = definition.parameters
            var parameterBody = definition.body
            for index in parameters.indices
            where substitutionNames.contains(parameters[index]) {
                let fresh = freshName(parameters[index])
                parameterBody = substituting(
                    parameterBody,
                    assignments: [(
                        name: parameters[index],
                        value: Expr(
                            .identifier(fresh),
                            line: definition.line))])
                parameters[index] = fresh
            }
            let renamedBody = alphaRenamingBinders(
                parameterBody, avoiding: substitutionNames,
                freshName: freshName)
            // Rename the inner module's own calls first:
            // substitution values are read in the outer
            // scope, so a call inside one (LockHS's
            // 3-argument pc_translation, where Peterson
            // defines a 1-argument operator of the same
            // name) must not be qualified.
            let callRenamed = renamingCalls(
                renamedBody,
                names: innerNames.union(qualifiedInnerNames),
                prefix: prefix)
            let body = substituting(
                callRenamed,
                assignments: substitutions
                    + innerNames.map {
                        (name: $0, value: Expr(
                            .identifier(prefix + $0),
                            line: definition.line))
                    }
                    + qualifiedInnerNames.map {
                        (name: $0, value: Expr(
                            .identifier(prefix + $0),
                            line: definition.line))
                    }
            )
            // Priming a substituted expression (`pc <-
            // IF pc = "inc" THEN "start" ELSE pc`, body
            // `pc' = "done"`) reads the substituted
            // expression in the after state: substitution
            // has already put the expression under the
            // prime, and the step-predicate reading
            // evaluates it there. This is the refinement
            // mapping shape. In Next, TLC cannot assign
            // through a primed substituted expression and
            // the evaluation fails; action extraction
            // traps for definitions recorded here.
            for substitution in substitutions
            where !isIdentifier(substitution.value) {
                if containsPrimedName(
                    definition.body, name: substitution.name) {
                    primedSubstitutedDefinitions.insert(
                        prefix + definition.name)
                }
            }
            var generated = TLAModule.Definition(
                name: prefix + definition.name,
                parameters: parameters,
                body: body, line: definition.line,
                operatorParameters: definition.operatorParameters
            )
            generated.operatorParameters = definition.operatorParameters
            module.definitions.append(generated)
        }
        for declaration in inner.recursiveDeclarations
        where !module.recursiveDeclarations.contains(
            where: { $0.name == prefix + declaration.name }) {
            module.recursiveDeclarations.append((
                name: prefix + declaration.name,
                arity: declaration.arity, line: declaration.line))
        }
        // The inner module's own instances, with their WITH
        // values rewritten into this instance's scope: a
        // value reading an inner parameter takes this
        // instance's substitution for it (`stage <- cycle`
        // under `cycle <- phase`), and a value naming an
        // inner definition is qualified by the prefix.
        for innerInstance in inner.instances {
            let nestedPrefix = prefix
                + (innerInstance.name.map { "\($0)!" } ?? "")
            // A WITH value is read in the inner scope:
            // qualify the inner module's definitions first,
            // then apply this instance's substitutions (the
            // inserted values are outer-scope and must not
            // be qualified).
            func rewritten(_ value: Expr) -> Expr {
                let qualified = substituting(
                    renamingCalls(
                        value, names: innerNames, prefix: prefix),
                    assignments: innerNames.map {
                        (name: $0, value: Expr(
                            .identifier(prefix + $0),
                            line: innerInstance.line))
                    })
                // The outer substitutions are inserted into
                // the WITH value: rename its binders that
                // would capture a name they read (LockHS's
                // nested `pc <- [p |-> pc_translation(pc[p])]`
                // receiving `pc <- [p |-> translate(p, ...)]`).
                let outerNames = substitutions.reduce(
                    into: Set<String>()
                ) { $0.formUnion(namesAppearing(in: $1.value)) }
                var taken = outerNames
                    .union(namesAppearing(in: qualified))
                    .union(innerNames)
                    .union(module.definitions.map(\.name))
                    .union(module.variables)
                    .union(module.constants)
                var counter = 0
                let renamed = alphaRenamingBinders(
                    qualified, avoiding: outerNames
                ) { name in
                    var candidate: String
                    repeat {
                        counter += 1
                        candidate = "\(name)__inst\(counter)"
                    } while taken.contains(candidate)
                    taken.insert(candidate)
                    return candidate
                }
                return substituting(
                    renamed, assignments: substitutions)
            }
            var composed = innerInstance.substitutions.map {
                substitution -> (name: String, value: Expr) in
                (name: substitution.name,
                 value: rewritten(substitution.value))
            }
            // A parameter the inner INSTANCE does not
            // substitute defaults to the same-named symbol
            // of the inner module, which then takes this
            // instance's substitution or qualification
            // (glowingRaccoon's clean dna defaults to
            // stages' dna, substituted by stagesInstance;
            // Paxos's C!chosen defaults to Voting's chosen
            // definition, qualified under V).
            if !tlaStandardModules.contains(innerInstance.module),
               let nestedLoaded = try? loadModule(
                   innerInstance.module) {
                let nested = module.innerModules[
                    innerInstance.module] ?? nestedLoaded
                let substitutedNames = Set(
                    innerInstance.substitutions.map(\.name))
                for parameter in nested.constants
                    + nested.variables
                where !substitutedNames.contains(parameter) {
                    composed.append((
                        name: parameter,
                        value: rewritten(Expr(
                            .identifier(parameter),
                            line: innerInstance.line))))
                }
            }
            try expandInstance(
                innerInstance, prefix: nestedPrefix,
                substitutions: composed,
                scopeNames: innerNames, depth: depth + 1)
        }
        _ = scopeNames
    }

    func isIdentifier(_ expression: Expr) -> Bool {
        if case .identifier = expression.kind { return true }
        return false
    }

    func containsPrimedName(_ expression: Expr, name: String) -> Bool {
        if case .prime(let inner) = expression.kind,
           case .identifier(let primed) = inner.kind, primed == name {
            return true
        }
        return children(of: expression).contains {
            containsPrimedName($0, name: name)
        }
    }

    mutating func lower() throws(TLAError) -> AnalyzedModel {
        try mergeExtends()
        try expandInstances()
        // INSTANCE of a sibling module may have brought in its
        // own EXTENDS; merge those too.
        try mergeExtends()
        var declared: Set<String> = []
        for name in module.variables + module.constants {
            guard declared.insert(name).inserted else {
                throw semanticError("'\(name)' is declared more than once")
            }
        }
        for definition in module.definitions {
            guard declared.insert(definition.name).inserted else {
                throw semanticError(
                    "'\(definition.name)' is declared more than once",
                    line: definition.line
                )
            }
            definitions[definition.name] = definition
        }
        resolveSubexpressionReferences()
        for declaration in module.recursiveDeclarations {
            guard let definition = definitions[declaration.name] else {
                throw semanticError(
                    "RECURSIVE declares '\(declaration.name)' but "
                        + "it is never defined",
                    line: declaration.line
                )
            }
            // A RECURSIVE declaration has only plain _ slots, so
            // an operator parameter anywhere in the definition is
            // an arity mismatch. (SANY's Generator overwrites its
            // paramsMatch flag per parameter and so accepts an
            // operator parameter before a plain last one; that is
            // a flagged SANY bug the corpus records a correct:
            // rejection for, not reproduced here.)
            if definition.parameters.contains(where: {
                definition.operatorParameters[$0] != nil
            }) {
                throw semanticError(
                    "RECURSIVE declares '\(declaration.name)' but "
                        + "its definition takes an operator parameter",
                    line: declaration.line
                )
            }
            if definition.parameters.count != declaration.arity {
                throw semanticError(
                    "RECURSIVE declares '\(declaration.name)' with "
                        + "arity \(declaration.arity) but it is defined "
                        + "with \(definition.parameters.count) parameter(s)",
                    line: declaration.line
                )
            }
        }
        try resolveConstants()
        if config == nil {
            // A constant used as a binder domain needs a .cfg set
            // assignment; as a bare model value it cannot be
            // enumerated. (Generated modules only use Null inside a
            // set literal, which is fine.)
            for definition in module.definitions {
                try checkConstantDomains(definition.body)
            }
        }
        // Module availability: AnySet.tla does not ship, and the
        // shipped Randomization.tla does not declare
        // RandomSubsetSet (a stub beside the module licenses it).
        if module.extends.contains("AnySet"),
           moduleSources["AnySet"] == nil {
            throw semanticError(
                "EXTENDS AnySet: no such module (AnySet.tla does "
                    + "not ship with TLC)")
        }
        for definition in module.definitions {
            try validate(
                definition.body,
                bound: Set(definition.parameters).subtracting(
                    definition.operatorParameters.keys
                ),
                boundOperators: definition.operatorParameters
            )
        }
        // SANY rejects recursion without a RECURSIVE declaration
        // (a function-constructor body is exempt: F[x \in S] ==
        // ... F[y] is the recursive-function form). A definition
        // that reaches itself through other definitions counts.
        let recursiveNames = Set(
            module.recursiveDeclarations.map(\.name))
        func calledDefinitions(
            _ expression: Expr, bound: Set<String> = []
        ) -> Set<String> {
            // A binder, LET name, or lambda parameter shadows a
            // definition of the same name (QueensPluscal's
            // nxtQ action binds nxtQ in a LET): occurrences
            // under it are not calls to the definition.
            switch expression.kind {
            case .quantified(_, let binders, let body),
                 .functionConstructor(let binders, let body):
                var names: Set<String> = []
                for binder in binders {
                    names.formUnion(calledDefinitions(
                        binder.domain, bound: bound))
                }
                names.formUnion(calledDefinitions(
                    body,
                    bound: bound.union(binders.flatMap(\.boundNames))))
                return names
            case .setBuilder(let element, let binders, let predicate):
                var names: Set<String> = []
                var inner = bound
                for binder in binders {
                    names.formUnion(calledDefinitions(
                        binder.domain, bound: inner))
                    inner.formUnion(binder.boundNames)
                }
                names.formUnion(calledDefinitions(element, bound: inner))
                if let predicate {
                    names.formUnion(calledDefinitions(
                        predicate, bound: inner))
                }
                return names
            case .choose(let binder, let body):
                return calledDefinitions(binder.domain, bound: bound)
                    .union(calledDefinitions(
                        body,
                        bound: bound.union(binder.boundNames)))
            case .letIn(let bindings, let body):
                let names = bound.union(bindings.map(\.name))
                var result: Set<String> = []
                for binding in bindings {
                    result.formUnion(calledDefinitions(
                        binding.value,
                        bound: names.union(binding.parameters)))
                }
                result.formUnion(calledDefinitions(body, bound: names))
                return result
            case .lambda(let parameters, let body):
                return calledDefinitions(
                    body, bound: bound.union(parameters))
            default:
                break
            }
            var names: Set<String> = []
            if case .functionCall(let name, _) = expression.kind,
               !bound.contains(name),
               definitions[name] != nil {
                names.insert(name)
            }
            if case .identifier(let name) = expression.kind,
               !bound.contains(name),
               let definition = definitions[name],
               definition.parameters.isEmpty {
                names.insert(name)
            }
            for child in children(of: expression) {
                names.formUnion(calledDefinitions(child, bound: bound))
            }
            return names
        }
        var callGraph: [String: Set<String>] = [:]
        for definition in module.definitions {
            if case .functionConstructor = definition.body.kind {
                continue
            }
            callGraph[definition.name] = calledDefinitions(
                definition.body,
                bound: Set(definition.parameters))
        }
        for definition in module.definitions
        where !recursiveNames.contains(definition.name) {
            var visited: Set<String> = []
            var stack = Array(callGraph[definition.name] ?? [])
            var reachesItself = false
            while let name = stack.popLast() {
                if name == definition.name {
                    reachesItself = true
                    break
                }
                guard visited.insert(name).inserted else { continue }
                stack += callGraph[name] ?? []
            }
            if reachesItself {
                throw semanticError(
                    "'\(definition.name)' is recursive but has no "
                        + "RECURSIVE declaration",
                    line: definition.line
                )
            }
        }
        for rawAssumption in module.assumptions {
            // MC_sums_even's `ASSUME T1`: a theorem name as
            // an assumption reads the theorem's statement.
            let assumption: Expr
            if case .identifier(let name) = rawAssumption.kind,
               definitions[name] == nil,
               let theorem = module.theorems.first(
                   where: { $0.name == name }),
               let goal = theorem.statement.goal {
                assumption = goal
            } else {
                assumption = rawAssumption
            }
            if containsEnabled(assumption) {
                throw semanticError(
                    "ENABLED in an ASSUME: an assumption must be "
                        + "constant level",
                    line: assumption.line)
            }
            try validate(assumption, bound: [])
            let value = try evaluate(
                assumption, environment: Environment(constantValues),
                operators: definitionOperators()
            )
            guard value == .bool(true) else {
                throw semanticError(
                    "an ASSUME is false under the .cfg constants: \(value)",
                    line: assumption.line
                )
            }
        }

        try resolveViewAndSymmetry()
        let (initExpr, nextExpr) = try resolveSpec()
        // An Init that is literally FALSE (or a definition whose
        // body is) is a constant-level initial predicate, a
        // config error in TLC, not zero initial states.
        if !module.variables.isEmpty {
            var initBody = initExpr
            if case .identifier(let name) = initExpr.kind,
               let definition = definitions[name] {
                initBody = definition.body
            }
            if case .literal(.bool(false)) = initBody.kind {
                throw semanticError(
                    "The initial state predicate cannot be a constant.",
                    line: initBody.line)
            }
        }
        let initialStates = try solveInit(initExpr)
        var actions: [AnalyzedAction]
        if case .trap(let marker) = nextExpr.kind, marker == "no-box-spec" {
            guard initialStates.isEmpty else {
                throw semanticError(
                    "the specification has no next-state relation "
                        + "(no [][Next]_vars conjunct)",
                    line: nextExpr.line)
            }
            actions = []
        } else if case .literal(.bool(false)) = nextExpr.kind {
            actions = []
        } else {
            actions = try extractActions(nextExpr)
        }
        try applyFairness(to: &actions)

        var invariants: [AnalyzedInvariant] = []
        var temporalProperties: [AnalyzedTemporalProperty] = []
        var constraints: [String] = []
        var actionConstraints: [String] = []
        var actionProperties: [String] = []
        var replacedOperators: [String: AnalyzedOperator] = [:]
        var syntheticOperators: [AnalyzedOperator] = []

        func addProperty(name: String, body: Expr) throws(TLAError) {
            // A conjunction of properties is several properties
            // ([][A]_x /\ [][B]_x, fairness conjuncts, ...), each
            // classified on its own, as TLC splits them.
            let conjuncts = try flatten(body, operator: .and)
            if conjuncts.count > 1 {
                for (index, conjunct) in conjuncts.enumerated() {
                    try addProperty(
                        name: index == 0 ? name : "\(name)!\(index + 1)",
                        body: conjunct)
                }
                return
            }
            // A quantified temporal property
            // (`\A n \in 1..12 : []<>(hr = n)`, the hour-clock
            // shape) is one property per binder value: expand
            // the finite domains and classify each instance.
            // Quantified fairness is classified as fairness
            // below, not expanded.
            let expandedBody = try expanded(body)
            if case .quantified(true, let binders, let inner)
                = expandedBody.kind,
               containsTemporal(inner),
               !isFairnessForm(inner) {
                var combinations: [[(name: String, value: Expr)]] = [[]]
                var earlier: [(
                    name: String, domain: [Value], domainGuard: Expr?
                )] = []
                for binder in binders {
                    let domain = try binderDomain(
                        binder, earlier: earlier).domain
                    earlier.append((binder.name, domain, nil))
                    combinations = combinations.flatMap { partial in
                        domain.map {
                            partial + [(
                                name: binder.name,
                                value: Expr(
                                    .literal($0), line: body.line))]
                        }
                    }
                }
                for (index, assignments) in combinations.enumerated() {
                    try addProperty(
                        name: index == 0
                            ? name : "\(name)!\(index + 1)",
                        body: substituting(
                            inner, assignments: assignments))
                }
                return
            }
            // An IF-then-temporal property (CoffeeCan's
            // TerminationHypothesis) splits on its condition,
            // read in the initial state:
            // (c => THEN) /\ (~c => ELSE).
            if case .conditional(
                let condition, let thenBody, let elseBody)
                = expandedBody.kind,
               !containsTemporal(condition),
               !containsPrime(condition) {
                let conjunction = Expr(
                    .binary(
                        .and,
                        Expr(
                            .binary(.implies, condition, thenBody),
                            line: body.line),
                        Expr(
                            .binary(
                                .implies,
                                Expr(
                                    .unary(.not, condition),
                                    line: body.line),
                                elseBody),
                            line: body.line)),
                    line: body.line)
                try addProperty(name: name, body: conjunction)
                return
            }
            switch try classifyProperty(name: name, body: body) {
            case .temporal(
                let kind, let predicate, let target, let initial,
                let stepAction, let stepSubscript, let stepRestricts):
                replacedOperators[name] = AnalyzedOperator(
                    name: name, kind: .temporal, parameters: [],
                    returnType: .int, expression: predicate, line: body.line
                )
                var targetName: String?
                if let target {
                    targetName = uniqueName(name + "Target")
                    syntheticOperators.append(AnalyzedOperator(
                        name: targetName!, kind: .temporal, parameters: [],
                        returnType: .int, expression: target, line: body.line
                    ))
                }
                var property = AnalyzedTemporalProperty(
                    name: name, kind: kind, targetName: targetName,
                    line: body.line
                )
                if let initial {
                    let initialName = uniqueName(name + "Initial")
                    syntheticOperators.append(AnalyzedOperator(
                        name: initialName, kind: .temporal,
                        parameters: [], returnType: .int,
                        expression: initial, line: body.line
                    ))
                    property.initialPredicateName = initialName
                }
                if let stepAction {
                    property.stepExpression = stepPredicate(stepAction)
                    property.stepSubscriptExpression = stepSubscript
                    property.stepPredicateRestricts = stepRestricts
                }
                temporalProperties.append(property)
            case .actionProperty(let predicate):
                var analyzed = AnalyzedOperator(
                    name: name, kind: .actionProperty, parameters: [],
                    returnType: .int,
                    expression: stepPredicate(predicate), line: body.line
                )
                analyzed.beforeParameterName = "before"
                replacedOperators[name] = analyzed
                actionProperties.append(name)
            case .invariant(let predicate, let initialOnly):
                var invariant = AnalyzedInvariant(
                    name: name, expression: predicate, line: body.line
                )
                invariant.initialOnly = initialOnly
                invariant.isProperty = true
                invariants.append(invariant)
            case .fairness(let isStrong, let action, let binders, let subscriptExpression):
                fairness.append((isStrong, action, binders, subscriptExpression))
            }
        }

        // `<>[][A]_e` Spec assumptions, one per quantified
        // instance: recorded for the liveness cycle
        // restriction, not classified as properties.
        func addSpecAssumption(body: Expr) throws(TLAError) {
            let expandedBody = try expanded(body)
            if case .quantified(true, let binders, let inner)
                = expandedBody.kind {
                var combinations: [[(name: String, value: Expr)]] = [[]]
                var earlier: [(
                    name: String, domain: [Value], domainGuard: Expr?
                )] = []
                for binder in binders {
                    let domain = try binderDomain(
                        binder, earlier: earlier).domain
                    earlier.append((binder.name, domain, nil))
                    combinations = combinations.flatMap { partial in
                        domain.map {
                            partial + [(
                                name: binder.name,
                                value: Expr(
                                    .literal($0), line: body.line))]
                        }
                    }
                }
                for assignments in combinations {
                    try addSpecAssumption(body: substituting(
                        inner, assignments: assignments))
                }
                return
            }
            guard case .eventually(let inner) = expandedBody.kind,
                  case .actionBox(
                      let action, let subscriptExpression, true)
                      = inner.kind
            else {
                throw semanticError(
                    "unsupported Spec temporal assumption",
                    line: body.line)
            }
            specStepAssumptions.append((
                step: stepPredicate(action),
                subscriptExpression: subscriptExpression))
        }
        for (_, body) in specAssumptions {
            try addSpecAssumption(body: body)
        }

        if let config {
            for name in config.invariants {
                invariants.append(try invariant(named: name))
            }
            for name in config.properties {
                guard let definition = definitions[name] else {
                    throw semanticError(
                        ".cfg PROPERTY '\(name)' is not defined in the module"
                    )
                }
                try addProperty(name: name, body: definition.body)
            }
            for (name, body) in specProperties {
                try addProperty(name: name, body: body)
            }
            for name in config.constraints {
                _ = try invariant(named: name)
                constraints.append(name)
            }
            for name in config.actionConstraints {
                guard let definition = definitions[name] else {
                    throw semanticError(
                        ".cfg ACTION_CONSTRAINT '\(name)' is not defined in the module"
                    )
                }
                guard definition.parameters.isEmpty else {
                    throw semanticError(
                        "The action constraint \(name) cannot take "
                            + "parameters.",
                        line: definition.line)
                }
                var analyzed = AnalyzedOperator(
                    name: name, kind: .actionConstraint, parameters: [],
                    returnType: .int,
                    expression: stepPredicate(definition.body),
                    line: definition.line
                )
                analyzed.beforeParameterName = "before"
                replacedOperators[name] = analyzed
                actionConstraints.append(name)
            }
        } else {
            let inferred = try inferChecks(
                initialStates: initialStates, actions: actions,
                addProperty: addProperty,
                constraints: &constraints,
                actionConstraints: &actionConstraints
            )
            invariants += inferred.invariants
            for (name, analyzed) in inferred.replacedOperators {
                replacedOperators[name] = analyzed
            }
        }

        // Fairness named in a PROPERTY is applied here, after every
        // property has been classified.
        try applyFairness(to: &actions)

        var allOperators: [AnalyzedOperator] = []
        for definition in module.definitions {
            if let replaced = replacedOperators[definition.name] {
                allOperators.append(replaced)
            } else {
                allOperators.append(AnalyzedOperator(
                    name: definition.name, kind: .helper,
                    parameters: definition.parameters.map {
                        AnalyzedParameter(
                            label: nil, name: $0, type: .int,
                            line: definition.line
                        )
                    },
                    returnType: .int, expression: definition.body,
                    line: definition.line,
                    operatorParameters: definition.operatorParameters
                ))
            }
        }
        for (name, analyzed) in replacedOperators
        where definitions[name] == nil {
            allOperators.append(analyzed)
        }
        allOperators += syntheticOperators

        var postconditions: [String] = []
        for name in config?.postconditions ?? [] {
            guard definitions[name] != nil
                || (name == "_JsonTrace" && module.extends.contains("_JsonTrace"))
            else {
                throw semanticError(
                    ".cfg POSTCONDITION '\(name)' is not defined in the module"
                )
            }
            // A constant-level postcondition is a config error in
            // TLC. State-level builtins (TLCGet, Trace, ...) exempt
            // a body that reads no variable syntactically.
            if let definition = definitions[name],
               name != "_TLCTrace",
               !readsVariable(definition.body),
               !containsStateBuiltin(definition.body) {
                throw semanticError(
                    "The post condition \(name) cannot be a constant.",
                    line: definition.line)
            }
            postconditions.append(name)
        }

        var model = AnalyzedModel(
            enums: [],
            variables: module.variables.map {
                VariableDecl(
                    name: $0, annotation: nil,
                    initial: Expr(.literal(.int(0)), line: 0), line: 0
                )
            },
            variableTypes: Dictionary(
                uniqueKeysWithValues: module.variables.map { ($0, ValueType.int) }
            ),
            initialStates: initialStates,
            constants: [],
            constantValues: constantValues,
            constantTypes: Dictionary(
                uniqueKeysWithValues: module.constants.map { ($0, ValueType.int) }
            ),
            actions: actions,
            invariants: invariants,
            temporalProperties: temporalProperties,
            constraints: constraints,
            actionProperties: actionProperties,
            actionConstraints: actionConstraints,
            operators: [],
            allOperators: allOperators
        )
        model.constantEnvironment = Environment(constantValues)
        model.variableIDs = module.variables.map {
            NameInterner.id(for: $0)
        }
        model.postconditions = postconditions
        for name in config?.possible ?? [] {
            guard let definition = definitions[name] else {
                throw semanticError(
                    ".cfg _POSSIBLE '\(name)' is not defined in the module"
                )
            }
            guard readsVariable(definition.body),
                  !containsTemporal(definition.body) else {
                throw semanticError(
                    "The possible \(name) cannot be a constant."
                )
            }
        }
        model.possiblePredicates = config?.possible ?? []
        model.rewardName = config?.reward
        if let aliasName = config?.alias {
            if let definition = definitions[aliasName],
               definition.parameters.isEmpty {
                model.aliasExpression = definition.body
            } else if module.constants.contains(aliasName) {
                // ALIAS naming a constant: TLC shows the state plus
                // _ALIASEvalError (corpus checker/alias).
                model.aliasExpression = Expr(
                    .trap("ALIAS '\(aliasName)' is not an operator"),
                    line: 0)
            } else {
                // An undefined ALIAS only matters when TLC prints a
                // trace; the verdict is unaffected (corpus
                // checker/alias/error_undefined*).
                model.aliasExpression = Expr(
                    .trap("ALIAS '\(aliasName)' is not defined"),
                    line: 0)
            }
        }
        model.viewName = viewName
        model.formulaFairness = formulaFairness
        model.specStepAssumptions = specStepAssumptions
        model.symmetryPermutations = symmetryPermutations
        model.assumeOnly = assumeOnly
        model.hasNextRelation = hasNextRelation
        model.specInitName = initName
        // Generated `@refines` modules carry a REFINES hint naming
        // the mapping operator and the abstract contract file;
        // resolve it against the sibling modules so the generated
        // module round-trips (a .cfg PROPERTY over the INSTANCE
        // is the TLC spelling, checked through classifyProperty).
        if config == nil {
            let refinementHints = module.hints.filter {
                $0.kind == "REFINES"
            }
            if !refinementHints.isEmpty {
                var files: [String: String] = [:]
                for (key, text) in moduleSources {
                    files[key.contains(".") ? key : key + ".tla"] = text
                }
                for hint in refinementHints {
                    let parts = (hint.argument ?? "")
                        .split(separator: " ")
                    guard parts.count == 1 || parts.count == 2,
                          let definition = definitions[hint.name],
                          case .dictionaryLiteral(let entries)
                            = definition.body.kind
                    else {
                        throw semanticError(
                            "REFINES hint for '\(hint.name)' does not "
                                + "name a mapping record and an "
                                + "abstract contract file",
                            line: definitions[hint.name]?.line)
                    }
                    var fields: [(
                        name: String, expression: Expr, type: ValueType?
                    )] = []
                    for entry in entries {
                        guard case .literal(.string(let field))
                            = entry.key.kind
                        else {
                            throw semanticError(
                                "REFINES mapping '\(hint.name)' keys "
                                    + "must be field names",
                                line: entry.key.line)
                        }
                        fields.append((
                            name: field, expression: entry.value,
                            type: nil))
                    }
                    model.refinements.append(AnalyzedRefinement(
                        name: hint.name, target: String(parts[0]),
                        specName: parts.count == 2
                            ? String(parts[1]) : nil,
                        fields: fields, line: definition.line))
                }
                try resolveRefinements(
                    in: &model, files: files, checkAbstract: true,
                    maxStates: 100_000)
            }
        }
        return model
    }

    /// VIEW and SYMMETRY, from the .cfg or (without one) the
    /// generated module's `\* VIEW` / `\* SYMMETRY` comments.
    /// Errors mirror TLC's config errors where the corpus pins
    /// them (undefined, arguments, a constant).
    mutating func resolveViewAndSymmetry() throws(TLAError) {
        let hinted = Dictionary(
            module.hints.map { ($0.kind, $0.name) },
            uniquingKeysWith: { first, _ in first }
        )
        if let name = config?.view ?? (config == nil ? hinted["VIEW"] : nil) {
            if module.constants.contains(name) {
                throw semanticError(
                    "the view function \(name) cannot be a constant"
                )
            }
            guard let definition = definitions[name] else {
                throw semanticError(
                    "the view function \(name) specified in the "
                        + "configuration file is not defined in the "
                        + "specification"
                )
            }
            guard definition.parameters.isEmpty else {
                throw semanticError(
                    "TLC requires view function not to take any "
                        + "argument, but one was given: \(name)",
                    line: definition.line
                )
            }
            viewName = name
        }
        // Several generated SYMMETRY hints (one per @symmetric
        // enum) compose, as the Swift frontend composed them;
        // the resulting set is closed under composition (the
        // German protocol's union of two Permutations sets
        // identifies up to both together).
        let symmetryNames: [String]
        if let config {
            symmetryNames = config.symmetry.map { [$0] } ?? []
        } else {
            symmetryNames = module.hints
                .filter { $0.kind == "SYMMETRY" }.map(\.name)
        }
        var composed: [Permutation] = [[]]
        for name in symmetryNames {
            let permutations = try symmetryPermutations(named: name)
            guard composed.count * permutations.count
                    <= symmetryPermutationLimit else {
                throw semanticError(
                    "the symmetry '\(name)' makes more than "
                        + "\(symmetryPermutationLimit) permutations; "
                        + "canonicalising every state over that many "
                        + "is not supported"
                )
            }
            composed = composed.flatMap { existing in
                permutations.map { existing + $0 }
            }
        }
        if symmetryNames.isEmpty {
            symmetryPermutations = []
        } else if let closure = symmetryGroupClosure(of: composed) {
            symmetryPermutations = closure
        } else {
            throw semanticError(
                "the symmetry makes more than "
                    + "\(symmetryPermutationLimit) permutations; "
                    + "canonicalising every state over that many "
                    + "is not supported"
            )
        }
    }

    /// The permutations a SYMMETRY name evaluates to, validated as
    /// TLC validates them: a set of functions whose domain and
    /// range are model values. Strings are also accepted, a
    /// documented deviation: generated modules print Swift enum
    /// cases as strings, and their `\* SYMMETRY` hint must round
    /// trip. Integers and other values are TLC's error.
    func symmetryPermutations(
        named name: String
    ) throws(TLAError) -> [Permutation] {
        if module.constants.contains(name) {
            throw semanticError(
                "the symmetry function \(name) must specify a set "
                    + "of permutations"
            )
        }
        guard let definition = definitions[name] else {
            throw semanticError(
                "the symmetry function \(name) specified in the "
                    + "configuration file is not defined in the "
                    + "specification"
            )
        }
        guard definition.parameters.isEmpty else {
            throw semanticError(
                "the symmetry function \(name) must specify a set "
                    + "of permutations",
                line: definition.line
            )
        }
        let value = try evaluate(
            definition.body, environment: Environment(constantValues),
            operators: definitionOperators()
        )
        guard case .set(let elements) = value else {
            throw semanticError(
                "the symmetry operator must specify a set of functions",
                line: definition.line
            )
        }
        guard !elements.isEmpty else {
            throw semanticError(
                "the symmetry operator must specify a set of functions",
                line: definition.line
            )
        }
        var permutations: [Permutation] = []
        for element in elements {
            guard case .dictionary(let entries) = element else {
                throw semanticError(
                    "the symmetry values must be function records",
                    line: definition.line
                )
            }
            for entry in entries {
                for value in [entry.key, entry.value] {
                    switch value {
                    case .modelValue, .string:
                        break
                    default:
                        throw semanticError(
                            "symmetry function must have model values "
                                + "as domain and range",
                            line: definition.line
                        )
                    }
                }
            }
            guard Set(entries.map(\.key)) == Set(entries.map(\.value)),
                  Set(entries.map(\.key)).count == entries.count else {
                throw semanticError(
                    "the symmetry values must be permutation functions "
                        + "(each value taken exactly once)",
                    line: definition.line
                )
            }
            permutations.append(entries)
        }
        return permutations
    }

    func uniqueName(_ base: String) -> String {
        var name = base
        while definitions[name] != nil || variableNames.contains(name) {
            name += "Property"
        }
        return name
    }

    func definitionOperators() -> OperatorTable {
        let constantNames = Set(constantValues.keys)
        if let table = definitionOperatorsCache.table,
           definitionOperatorsCache.definitions
               == module.definitions,
           definitionOperatorsCache.constantNames
               == constantNames {
            return table
        }
        var table = OperatorTable(module.definitions.map { definition in
            AnalyzedOperator(
                name: definition.name, kind: .helper,
                parameters: definition.parameters.map {
                    AnalyzedParameter(
                        label: nil, name: $0, type: .int, line: definition.line
                    )
                },
                returnType: .int, expression: definition.body,
                line: definition.line,
                operatorParameters: definition.operatorParameters
            )
        })
        table.constantNames = constantNames
        table.constantValues = constantValues
        definitionOperatorsCache.definitions = module.definitions
        definitionOperatorsCache.constantNames = constantNames
        definitionOperatorsCache.table = table
        return table
    }

    /// Resolves subexpression references the parser could
    /// not: `C!Spec` where C is an INSTANCE defined in an
    /// EXTENDed module (PaxosHow's MCVoting EXTENDS Voting,
    /// which defines `C == INSTANCE Consensus`) parses as a
    /// subexpression, not a qualified name; and `Name!:`
    /// reads a theorem's statement (Paxos's
    /// `QuorumNonEmpty!:`) or a definition's whole body.
    mutating func resolveSubexpressionReferences() {
        func resolve(_ expression: Expr, bound: Set<String>) -> Expr {
            switch expression.kind {
            case .subexpression(let base, let selector):
                // A nested INSTANCE chain
                // (`EWD998Chan!EWD998!TD!Safe`) parses as
                // nested subexpressions; the whole chain is
                // one qualified name when INSTANCE
                // expansion generated that definition.
                var selectors = [selector]
                var chainBase = base
                while case .subexpression(
                    let inner, let innerSelector) = chainBase.kind {
                    selectors.insert(innerSelector, at: 0)
                    chainBase = inner
                }
                if selectors.count > 1,
                   case .identifier(let name) = chainBase.kind,
                   !bound.contains(name),
                   selectors.allSatisfy({ !$0.isEmpty }) {
                    let joined = ([name] + selectors)
                        .joined(separator: "!")
                    if definitions[joined] != nil {
                        return Expr(
                            .identifier(joined),
                            line: expression.line,
                            column: expression.column)
                    }
                }
                if case .identifier(let name) = base.kind,
                   !bound.contains(name) {
                    if selector.isEmpty {
                        if let theorem = module.theorems.first(
                            where: { $0.name == name }),
                           let goal = theorem.statement.goal {
                            return resolve(goal, bound: bound)
                        }
                        if definitions[name] != nil {
                            return Expr(
                                .identifier(name),
                                line: expression.line,
                                column: expression.column)
                        }
                    } else if definitions["\(name)!\(selector)"] != nil {
                        return Expr(
                            .identifier("\(name)!\(selector)"),
                            line: expression.line,
                            column: expression.column)
                    } else if definitions[name] == nil,
                              let theorem = module.theorems.first(
                                where: { $0.name == name }),
                              let goal = theorem.statement.goal {
                        // `SafeLemma!2`: select from the
                        // theorem's statement, as `Name!:`
                        // reads the whole statement.
                        return Expr(
                            .subexpression(
                                base: resolve(goal, bound: bound),
                                selector: selector),
                            line: expression.line,
                            column: expression.column)
                    }
                }
                return Expr(
                    .subexpression(
                        base: resolve(base, bound: bound),
                        selector: selector),
                    line: expression.line, column: expression.column)
            case .subexpressionApply(let base, let arguments):
                // `SafeAtProp!(b, v)`: a theorem name as
                // the base reads its statement, as
                // `Name!:` does; a nested INSTANCE chain
                // base resolves to the qualified name.
                var resolvedBase = resolve(base, bound: bound)
                if case .identifier(let name) = base.kind,
                   !bound.contains(name),
                   definitions[name] == nil,
                   let theorem = module.theorems.first(
                       where: { $0.name == name }),
                   let goal = theorem.statement.goal {
                    resolvedBase = resolve(goal, bound: bound)
                }
                return Expr(
                    .subexpressionApply(
                        base: resolvedBase,
                        arguments: arguments.map {
                            resolve($0, bound: bound)
                        }),
                    line: expression.line, column: expression.column)
            case .quantified(let isUniversal, let binders, let body):
                let inner = bound.union(binders.flatMap(\.boundNames))
                return Expr(
                    .quantified(
                        isUniversal: isUniversal,
                        binders: binders.map {
                            TLABinder(
                                name: $0.name,
                                domain: resolve($0.domain, bound: bound),
                                tupleNames: $0.tupleNames)
                        },
                        body: resolve(body, bound: inner)),
                    line: expression.line, column: expression.column)
            case .functionConstructor(let binders, let body):
                let inner = bound.union(binders.flatMap(\.boundNames))
                return Expr(
                    .functionConstructor(
                        binders: binders.map {
                            TLABinder(
                                name: $0.name,
                                domain: resolve($0.domain, bound: bound),
                                tupleNames: $0.tupleNames)
                        },
                        body: resolve(body, bound: inner)),
                    line: expression.line, column: expression.column)
            case .setBuilder(let element, let binders, let predicate):
                let inner = bound.union(binders.flatMap(\.boundNames))
                return Expr(
                    .setBuilder(
                        element: resolve(element, bound: inner),
                        binders: binders.map {
                            TLABinder(
                                name: $0.name,
                                domain: resolve($0.domain, bound: bound),
                                tupleNames: $0.tupleNames)
                        },
                        predicate: predicate.map {
                            resolve($0, bound: inner)
                        }),
                    line: expression.line, column: expression.column)
            case .choose(let binder, let body):
                return Expr(
                    .choose(
                        binder: TLABinder(
                            name: binder.name,
                            domain: resolve(binder.domain, bound: bound),
                            tupleNames: binder.tupleNames),
                        body: resolve(
                            body,
                            bound: bound.union(binder.boundNames))),
                    line: expression.line, column: expression.column)
            case .letIn(let bindings, let body):
                let names = bound.union(bindings.map(\.name))
                return Expr(
                    .letIn(
                        bindings: bindings.map { binding in
                            var copy = TLALetBinding(
                                name: binding.name,
                                parameters: binding.parameters,
                                value: resolve(
                                    binding.value,
                                    bound: names.union(
                                        binding.parameters)))
                            copy.operatorParameters =
                                binding.operatorParameters
                            return copy
                        },
                        body: resolve(body, bound: names)),
                    line: expression.line, column: expression.column)
            case .lambda(let parameters, let body):
                return Expr(
                    .lambda(
                        parameters: parameters,
                        body: resolve(
                            body, bound: bound.union(parameters))),
                    line: expression.line, column: expression.column)
            case .actionBox(let body, let subscriptExpression,
                            let isAlways):
                // MCPaxos's `[][V!Next]_<<votes, maxBal>>`.
                return Expr(
                    .actionBox(
                        body: resolve(body, bound: bound),
                        subscript: resolve(
                            subscriptExpression, bound: bound),
                        isAlways: isAlways),
                    line: expression.line, column: expression.column)
            case .actionDiamond(let body, let subscriptExpression):
                return Expr(
                    .actionDiamond(
                        body: resolve(body, bound: bound),
                        subscript: resolve(
                            subscriptExpression, bound: bound)),
                    line: expression.line, column: expression.column)
            case .fairness(let isStrong, let subscriptExpression,
                           let action):
                return Expr(
                    .fairness(
                        isStrong: isStrong,
                        subscript: resolve(
                            subscriptExpression, bound: bound),
                        action: resolve(action, bound: bound)),
                    line: expression.line, column: expression.column)
            case .label(let name, let body):
                return Expr(
                    .label(
                        name: name,
                        body: resolve(body, bound: bound)),
                    line: expression.line, column: expression.column)
            default:
                return rebuildingExpression(expression) {
                    resolve($0, bound: bound)
                }
            }
        }
        for index in module.definitions.indices {
            let definition = module.definitions[index]
            let body = resolve(
                definition.body, bound: Set(definition.parameters))
            if body != definition.body {
                let copy = TLAModule.Definition(
                    name: definition.name,
                    parameters: definition.parameters,
                    body: body, line: definition.line,
                    operatorParameters: definition.operatorParameters)
                module.definitions[index] = copy
                definitions[definition.name] = copy
            }
        }
        module.assumptions = module.assumptions.map {
            resolve($0, bound: [])
        }
    }

    mutating func resolveConstants() throws(TLAError) {
        guard let config else {
            // Without a .cfg every constant is its own model value,
            // so `CONSTANTS Null` works as generated. A constant
            // meant as a number needs a .cfg assignment.
            for name in module.constants {
                constantValues[name] = .modelValue(name)
            }
            return
        }
        // Assignments and substitutions can depend on each
        // other (`Peers <- peers` where `peers == {A, B}` and
        // A, B are assigned in the same .cfg; a constant whose
        // value reads a substituted definition), and the .cfg
        // parser does not preserve entry order, so resolve in
        // rounds: defer an entry whose evaluation fails and
        // retry it after the others, until a round makes no
        // progress.
        var pendingOverrides = config.overrides
        var pendingScopedOverrides = config.scopedOverrides
        var pendingConstants = config.constants
        var lastError: TLAError?
        while !pendingOverrides.isEmpty || !pendingConstants.isEmpty
            || !pendingScopedOverrides.isEmpty {
            var progress = false
            var remainingOverrides: [(name: String, value: Expr)] = []
            for (name, value) in pendingOverrides {
                do {
            // A substitution replaces the definition's body (the
            // _TETrace pattern); a declared constant is assigned.
            if let index = module.definitions.firstIndex(
                where: { $0.name == name }) {
                let old = module.definitions[index]
                let replaced = TLAModule.Definition(
                    name: old.name, parameters: old.parameters,
                    body: value, line: old.line,
                    operatorParameters: old.operatorParameters)
                module.definitions[index] = replaced
                definitions[name] = replaced
            } else if module.constants.contains(name) {
                // An operator constant substituted by a
                // definition (`Reply <- MCReply`, where
                // MCReply is parameterized, in
                // CachingMemory's .cfg) or a LAMBDA: the
                // constant becomes that operator. A plain
                // value is assigned as before.
                let substituted: TLAModule.Definition?
                switch value.kind {
                case .identifier(let target):
                    if let definition = definitions[target] {
                        substituted = TLAModule.Definition(
                            name: name,
                            parameters: definition.parameters,
                            body: definition.body,
                            line: definition.line,
                            operatorParameters:
                                definition.operatorParameters)
                    } else {
                        substituted = nil
                    }
                case .lambda(let parameters, let body):
                    substituted = TLAModule.Definition(
                        name: name, parameters: parameters,
                        body: body, line: value.line)
                default:
                    substituted = nil
                }
                if let substituted {
                    module.constants.removeAll { $0 == name }
                    module.definitions.append(substituted)
                    definitions[name] = substituted
                } else {
                    constantValues[name] = try evaluate(
                        value,
                        environment: Environment(constantValues),
                        operators: definitionOperators())
                }
            } else if ["Nat", "Int", "STRING", "Seq"].contains(name),
                      case .identifier(let target) = value.kind,
                      let definition = definitions[target] {
                // Overriding a standard operator
                // (LearnProofs' `Nat <- MCNat`,
                // `Seq <- MCSeq`): the name becomes that
                // definition, shadowing the builtin.
                let substituted = TLAModule.Definition(
                    name: name,
                    parameters: definition.parameters,
                    body: definition.body,
                    line: definition.line,
                    operatorParameters:
                        definition.operatorParameters)
                module.definitions.append(substituted)
                definitions[name] = substituted
            } else {
                throw semanticError(
                    ".cfg overrides '\(name)', which the module "
                        + "does not define")
            }
                    progress = true
                } catch {
                    remainingOverrides.append(
                        (name: name, value: value))
                    lastError = error as? TLAError
                }
            }
            pendingOverrides = remainingOverrides
            var remainingScoped: [(
                name: String, module: String, value: Expr
            )] = []
            for scoped in pendingScopedOverrides {
                // `Ballot <-[Voting] MCBallot`: replace the
                // definition as instantiated from Voting
                // (`V!Ballot`), leaving the main module's
                // own Ballot to its own override.
                let targets = module.definitions.indices.filter {
                    let definitionName = module.definitions[$0].name
                    return definitionName.hasSuffix("!\(scoped.name)")
                        || (module.name == scoped.module
                            && definitionName == scoped.name)
                }
                if targets.isEmpty {
                    // `Nat <- [ZSequences]ZSeqNat`
                    // (LeastCircularSubstring): the scoped
                    // module was merged by EXTENDS and the
                    // name is a standard operator (or a
                    // plain merged definition) with no
                    // `!name` instantiation to replace, so
                    // the override applies unscoped, as the
                    // plain `Nat <- MCNat` form does. This
                    // is broader than TLC's scoping; here
                    // only the EXTENDed module reads Nat in
                    // a checked expression.
                    if mergedExtends.contains(scoped.module),
                       ["Nat", "Int", "STRING", "Seq"]
                        .contains(scoped.name)
                        || definitions[scoped.name] != nil {
                        pendingOverrides.append((
                            name: scoped.name, value: scoped.value))
                        progress = true
                        continue
                    }
                    remainingScoped.append(scoped)
                    lastError = semanticError(
                        ".cfg overrides '\(scoped.name)' in module "
                            + "'\(scoped.module)', which is not "
                            + "instantiated here")
                    continue
                }
                for index in targets {
                    let old = module.definitions[index]
                    let replaced = TLAModule.Definition(
                        name: old.name, parameters: old.parameters,
                        body: scoped.value, line: old.line,
                        operatorParameters: old.operatorParameters)
                    module.definitions[index] = replaced
                    definitions[old.name] = replaced
                }
                progress = true
            }
            pendingScopedOverrides = remainingScoped
            var remainingConstants: [(name: String, value: Expr)] = []
            for (name, value) in pendingConstants {
                do {
            // `X = expr` where X is a definition overrides the
            // definition, as TLC does: `Sentinel = Sentinel`
            // replaces a CHOOSE definition with an uninterpreted
            // model value (the RHS name is the model value, not
            // a recursive reference), and `NoVal = NoVal` is the
            // same idiom. Evaluate the RHS now, with undeclared
            // names as model values, and pin the definition to
            // the resulting literal.
            if !module.constants.contains(name),
               let index = module.definitions.firstIndex(
                   where: { $0.name == name }) {
                let old = module.definitions[index]
                var environment = Environment(constantValues)
                var calls: Set<String> = []
                var identifiers: Set<String> = []
                collectNames(
                    in: value, calls: &calls, identifiers: &identifiers)
                for identifier in identifiers
                where environment[identifier] == nil
                    && (definitions[identifier] == nil
                        || identifier == name)
                    && !tlaBuiltinIdentifiers.contains(identifier) {
                    environment[identifier] = .modelValue(identifier)
                }
                let body: Expr
                if old.parameters.isEmpty {
                    body = Expr(
                        .literal(try evaluate(
                            value, environment: environment,
                            operators: definitionOperators())),
                        line: old.line)
                } else {
                    body = value
                }
                let replaced = TLAModule.Definition(
                    name: old.name, parameters: old.parameters,
                    body: body, line: old.line,
                    operatorParameters: old.operatorParameters)
                module.definitions[index] = replaced
                definitions[name] = replaced
                progress = true
                continue
            }
            // _JsonTrace's file constants are declared by the
            // standard module, not the user's module.
            guard module.constants.contains(name)
                || name == "_JsonTraceFile"
                || name == "_JsonTraceInputFile"
                || name == "_TLCTraceFile"
                || name == "_TLCTraceInputFile" else {
                // TLC proceeds when the .cfg assigns a
                // constant no module declares
                // (ACP_NB_WRONG_TLC's `timeout = timeout`,
                // left over from the Toolbox model): the
                // assignment is simply unused.
                progress = true
                continue
            }
            var environment = Environment(constantValues)
            var calls: Set<String> = []
            var identifiers: Set<String> = []
            collectNames(in: value, calls: &calls, identifiers: &identifiers)
            for identifier in identifiers
            where environment[identifier] == nil
                && definitions[identifier] == nil
                && !tlaBuiltinIdentifiers.contains(identifier) {
                // An undeclared name in a .cfg value is a model value:
                // RM = {rm1, rm2}, Null = Null.
                environment[identifier] = .modelValue(identifier)
            }
            constantValues[name] = try evaluate(
                value, environment: environment,
                operators: definitionOperators()
            )
                    progress = true
                } catch {
                    remainingConstants.append(
                        (name: name, value: value))
                    lastError = error
                }
            }
            pendingConstants = remainingConstants
            guard progress else {
                throw lastError ?? semanticError(
                    "the .cfg constants could not be resolved")
            }
        }
        let missing = module.constants.filter { constantValues[$0] == nil }
        guard missing.isEmpty else {
            throw semanticError(
                "the .cfg does not assign constant(s) "
                    + missing.joined(separator: ", ")
                    + "; add CONSTANTS \(missing[0]) = ... to the .cfg"
            )
        }
    }

    func checkConstantDomains(_ expression: Expr) throws(TLAError) {
        let binders: [TLABinder]
        switch expression.kind {
        case .quantified(_, let found, _),
             .functionConstructor(let found, _):
            binders = found
        case .setBuilder(_, let found, _):
            binders = found
        case .choose(let binder, _):
            binders = [binder]
        default:
            binders = []
        }
        for binder in binders {
            if case .identifier(let name) = binder.domain.kind,
               module.constants.contains(name) {
                throw semanticError(
                    "the domain of '\(binder.name)' is the constant "
                        + "'\(name)', which needs a .cfg assignment "
                        + "(CONSTANTS \(name) = {...})",
                    line: binder.domain.line
                )
            }
        }
        for child in children(of: expression) {
            try checkConstantDomains(child)
        }
    }

    // MARK: Scope validation

    func validate(
        _ expression: Expr, bound: Set<String>,
        rebindable: Set<String> = [],
        boundOperators: [String: Int] = [:]
    ) throws(TLAError) {
        func checkRebinding(
            _ names: [String], line: Int, column: Int = 0
        ) throws(TLAError) {
            // SANY rejects rebinding an enclosing name; silently
            // shadowing it would miscompile the inner body.
            var seen: Set<String> = []
            for name in names {
                guard seen.insert(name).inserted,
                      !bound.contains(name)
                        || rebindable.contains(name),
                      boundOperators[name] == nil
                        || rebindable.contains(name) else {
                    throw semanticError(
                        "'\(name)' is already bound in an enclosing "
                            + "scope; TLA+ does not allow rebinding it",
                        line: line, column: column
                    )
                }
            }
        }
        switch expression.kind {
        case .identifier(let name):
            guard bound.contains(name) || boundOperators[name] != nil
                || variableNames.contains(name)
                || module.constants.contains(name)
                || definitions[name] != nil
                || tlaBuiltinIdentifiers.contains(name)
                || tlaBuiltinIdentifiers.contains(
                    String(name.split(separator: "!").last ?? ""))
                || name == "@" else {
                throw semanticError(
                    "unknown name '\(name)'", line: expression.line, column: expression.column
                )
            }
        case .functionCall(let name, let arguments):
            if let arity = boundOperators[name] {
                guard arity == arguments.count else {
                    throw semanticError(
                        "'\(name)' takes \(arity) argument(s), "
                            + "found \(arguments.count)",
                        line: expression.line, column: expression.column
                    )
                }
            } else if let definition = definitions[name] {
                guard definition.parameters.count == arguments.count else {
                    throw semanticError(
                        "'\(name)' takes \(definition.parameters.count) "
                            + "argument(s), found \(arguments.count)",
                        line: expression.line, column: expression.column
                    )
                }
            } else if let arity = tlaBuiltinOperators[name]
                ?? tlaBuiltinOperators[
                    String(name.split(separator: "!").last ?? "")]
                ?? (["+", "-", "*", "\\div", "%", "^", ".."]
                    .contains(String(
                        name.split(separator: "!").last ?? ""))
                    ? 2...2 : nil) {
                guard arity.contains(arguments.count) else {
                    throw semanticError(
                        "'\(name)' takes \(arity.lowerBound) argument(s), "
                            + "found \(arguments.count)",
                        line: expression.line, column: expression.column
                    )
                }
            } else if bound.contains(name) {
                throw semanticError(
                    "calling the bound name '\(name)' as an operator is "
                        + "not supported yet",
                    line: expression.line, column: expression.column
                )
            } else {
                throw semanticError(
                    "unknown operator '\(name)'", line: expression.line, column: expression.column
                )
            }
            if name == "RandomSubsetSet",
               moduleSources["Randomization"] == nil,
               definitions[name] == nil {
                throw semanticError(
                    "unknown operator 'RandomSubsetSet' (the "
                        + "shipped Randomization.tla does not "
                        + "declare it)",
                    line: expression.line, column: expression.column)
            }
            if let definition = definitions[name] {
                // SANY rejects an expression where an operator is
                // required, and a LAMBDA of the wrong arity.
                for (parameter, argument) in zip(
                    definition.parameters, arguments
                ) {
                    if definition.operatorParameters[parameter] == nil,
                       case .identifier(let argumentName)
                           = argument.value.kind,
                       let passed = definitions[argumentName],
                       !passed.parameters.isEmpty {
                        throw semanticError(
                            "an operator appears where an expression "
                                + "is required",
                            line: argument.value.line)
                    }
                    guard let arity = definition
                        .operatorParameters[parameter] else { continue }
                    switch argument.value.kind {
                    case .lambda(let parameters, _):
                        guard parameters.count == arity else {
                            throw semanticError(
                                "LAMBDA with arity \(parameters.count) "
                                    + "used where an operator of arity "
                                    + "\(arity) is required",
                                line: argument.value.line
                            )
                        }
                    case .identifier(let argumentName):
                        guard definitions[argumentName] != nil
                            || bound.contains(argumentName)
                            || boundOperators[argumentName] != nil
                            || tlaBuiltinOperators[argumentName] != nil
                        else {
                            throw semanticError(
                                "an expression appears where an operator "
                                    + "is required",
                                line: argument.value.line
                            )
                        }
                    default:
                        throw semanticError(
                            "an expression appears where an operator "
                                + "is required",
                            line: argument.value.line
                        )
                    }
                }
            }
            for argument in arguments {
                if case .lambda(let parameters, let body)
                    = argument.value.kind {
                    // An operator argument: the LAMBDA body is
                    // validated with its parameters bound.
                    try validate(
                        body, bound: bound.union(parameters),
                        rebindable: rebindable, boundOperators: boundOperators
                    )
                } else {
                    try validate(
                        argument.value, bound: bound,
                        rebindable: rebindable, boundOperators: boundOperators
                    )
                }
            }
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            try checkRebinding(
                binders.flatMap(\.boundNames), line: expression.line, column: expression.column
            )
            // A binder domain in the same quantifier cannot use
            // an earlier binder of that quantifier (separate
            // quantifiers can): \E x \in S, y \in 1..x is a
            // parse error in SANY. Set builders differ, below.
            for binder in binders {
                try validate(
                    binder.domain, bound: bound,
                    rebindable: rebindable, boundOperators: boundOperators
                )
            }
            var inner = bound
            for binder in binders {
                inner.formUnion(binder.boundNames)
            }
            try validate(
                body, bound: inner,
                rebindable: rebindable.subtracting(
                    binders.flatMap(\.boundNames)),
                boundOperators: boundOperators
            )
        case .setBuilder(let element, let binders, let predicate):
            try checkRebinding(
                binders.flatMap(\.boundNames), line: expression.line, column: expression.column
            )
            var inner = bound
            for binder in binders {
                try validate(
                    binder.domain, bound: inner,
                    rebindable: rebindable, boundOperators: boundOperators
                )
                inner.formUnion(binder.boundNames)
            }
            let innerRebindable = rebindable.subtracting(
                binders.flatMap(\.boundNames))
            try validate(
                element, bound: inner, rebindable: innerRebindable,
                boundOperators: boundOperators
            )
            if let predicate {
                try validate(
                    predicate, bound: inner,
                    rebindable: innerRebindable,
                    boundOperators: boundOperators
                )
            }
        case .choose(let binder, let body):
            try checkRebinding(binder.boundNames, line: expression.line, column: expression.column)
            try validate(
                binder.domain, bound: bound,
                rebindable: rebindable, boundOperators: boundOperators
            )
            try validate(
                body, bound: bound.union(binder.boundNames),
                rebindable: rebindable.subtracting(binder.boundNames),
                boundOperators: boundOperators
            )
        case .label(_, let body):
            try validate(
                body, bound: bound, rebindable: rebindable, boundOperators: boundOperators)
        case .subexpression(let base, _):
            try validate(
                base, bound: bound, rebindable: rebindable, boundOperators: boundOperators)
        case .lambda:
            // A LAMBDA is only an operator argument; reaching
            // validate means it sits in a value position (the
            // functionCall case validates operator arguments
            // through validateOperatorArgument instead).
            throw semanticError(
                "LAMBDA used as a value; it is only an operator "
                    + "argument",
                line: expression.line, column: expression.column
            )
        case .letIn(let bindings, let body):
            try checkRebinding(bindings.map(\.name), line: expression.line, column: expression.column)
            // LET scope is sequential: a definition may refer to
            // earlier definitions (and itself, when recursive),
            // never to a later one.
            var names = bound
            var letOperators = boundOperators
            for binding in bindings {
                if !binding.parameters.isEmpty {
                    letOperators[binding.name] =
                        binding.parameters.count
                }
                try validate(
                    binding.value,
                    bound: names.union([binding.name])
                        .union(binding.parameters).subtracting(
                            binding.operatorParameters.keys
                        ),
                    // The LET name is a definition, not a bound
                    // variable: a binder inside its own value
                    // may reuse it (`LET x == CHOOSE x \in S`).
                    rebindable: rebindable.union([binding.name]),
                    boundOperators: letOperators.merging(
                        binding.operatorParameters
                    ) { _, new in new }
                )
                names.insert(binding.name)
            }
            try validate(body, bound: names, rebindable: rebindable, boundOperators: letOperators)
        case .enabled(let action):
            switch action.kind {
            case .always, .eventually, .leadsTo, .fairness:
                throw semanticError(
                    "ENABLED takes an action, not a temporal formula",
                    line: expression.line, column: expression.column
                )
            default:
                try validate(
                    action, bound: bound, rebindable: rebindable, boundOperators: boundOperators)
            }
        case .except(let base, let updates):
            try validate(base, bound: bound, rebindable: rebindable, boundOperators: boundOperators)
            for update in updates {
                for component in update.path {
                    if case .key(let key) = component {
                        try validate(key, bound: bound)
                    }
                }
                try validate(
                    update.value, bound: bound.union(["@"]),
                    rebindable: rebindable, boundOperators: boundOperators
                )
            }
        case .unary(.negate, let inner):
            // Naturals does not define unary minus; Integers does.
            if !module.extends.contains("Integers"),
               definitions["-."] == nil {
                throw semanticError(
                    "unary minus is not defined (EXTENDS Integers "
                        + "for it)",
                    line: expression.line, column: expression.column)
            }
            try validate(
                inner, bound: bound, rebindable: rebindable, boundOperators: boundOperators)
        default:
            for child in children(of: expression) {
                try validate(
                    child, bound: bound, rebindable: rebindable, boundOperators: boundOperators
                )
            }
        }
    }

    func children(of expression: Expr) -> [Expr] {
        switch expression.kind {
        case .literal, .identifier, .memberAccess, .nilLiteral, .trap:
            return []
        case .unary(_, let inner), .unwrap(let inner), .tail(let inner),
             .prime(let inner), .unchanged(let inner), .always(let inner),
             .eventually(let inner), .enabled(let inner):
            return [inner]
        case .binary(_, let left, let right), .coalesce(let left, let right),
             .leadsTo(let left, let right):
            return [left, right]
        case .dictionaryLiteral(let entries):
            return entries.flatMap { [$0.key, $0.value] }
        case .arrayLiteral(let elements), .setLiteral(let elements):
            return elements
        case .tupleLiteral(let elements):
            return elements.map(\.value)
        case .index(let base, let key), .tlaIndex(let base, let key),
             .append(let base, let key), .setInsert(let base, let key),
             .setRemove(let base, let key):
            return [base, key]
        case .dictionaryUpdate(let base, let key, let value),
             .arrayUpdate(let base, let key, let value):
            return [base, key, value]
        case .member(let base, _):
            return [base]
        case .call(let base, _, let arguments):
            return [base] + arguments
        case .allSatisfy(let base, let predicate):
            return [base, predicate]
        case .conditional(let condition, let thenExpr, let elseExpr):
            return [condition, thenExpr, elseExpr]
        case .functionCall(_, let arguments):
            return arguments.map(\.value)
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            return binders.map(\.domain) + [body]
        case .setBuilder(let element, let binders, let predicate):
            return [element] + binders.map(\.domain)
                + (predicate.map { [$0] } ?? [])
        case .functionSet(let domain, let codomain):
            return [domain, codomain]
        case .recordSet(let fields):
            return fields.map(\.domain)
        case .except(let base, let updates):
            return [base] + updates.flatMap { update in
                update.path.compactMap { component in
                    if case .key(let key) = component { return key }
                    return nil
                } + [update.value]
            }
        case .choose(let binder, let body):
            return [binder.domain, body]
        case .letIn(let bindings, let body):
            return bindings.map(\.value) + [body]
        case .actionBox(let body, let subscriptExpression, _),
             .actionDiamond(let body, let subscriptExpression):
            return [body, subscriptExpression]
        case .fairness(_, let subscriptExpression, let action):
            return [subscriptExpression, action]
        case .lambda(_, let body), .label(_, let body),
             .subexpression(let body, _):
            return [body]
        case .subexpressionApply(let base, let arguments):
            return [base] + arguments
        case .actionCompose(let left, let right):
            return [left, right]
        case .enumCase(_, _, let arguments):
            return arguments.map(\.value)
        case .enumPayload(let base, _, _),
             .enumCaseMatch(let base, _, _):
            return [base]
        }
    }

    func containsPrime(_ expression: Expr) -> Bool {
        if case .prime = expression.kind { return true }
        // Primes inside ENABLED are bound by its existential; the
        // ENABLED itself is a state predicate.
        if case .enabled = expression.kind { return false }
        return children(of: expression).contains(where: containsPrime)
    }

    func containsEnabled(_ expression: Expr) -> Bool {
        if case .enabled = expression.kind { return true }
        return children(of: expression).contains(where: containsEnabled)
    }

    func isFairnessForm(_ expression: Expr) -> Bool {
        if case .fairness = expression.kind { return true }
        return false
    }

    func containsTemporal(_ expression: Expr) -> Bool {
        switch expression.kind {
        case .always, .eventually, .leadsTo, .actionBox, .actionDiamond,
             .fairness:
            return true
        case .enabled:
            // ENABLED binds its action; a diamond inside it is
            // part of the action, not a temporal property.
            return false
        default:
            return children(of: expression).contains(where: containsTemporal)
        }
    }

    /// Whether an expression reads a state variable, expanding
    /// operator definitions. A `_POSSIBLE` predicate that does
    /// not is a constant, which TLC rejects as a config error.
    func readsVariable(
        _ expression: Expr, seen: Set<String> = []
    ) -> Bool {
        if case .identifier(let name) = expression.kind {
            if module.variables.contains(name) { return true }
            if let definition = definitions[name],
               !seen.contains(name) {
                return readsVariable(
                    definition.body, seen: seen.union([name]))
            }
            return false
        }
        if case .functionCall(let name, _) = expression.kind,
           let definition = definitions[name], !seen.contains(name),
           readsVariable(definition.body, seen: seen.union([name])) {
            return true
        }
        return children(of: expression).contains {
            readsVariable($0, seen: seen)
        }
    }

    /// Whether an expression mentions a state-level builtin
    /// (registers, Trace, CounterExample, ...), expanding
    /// operator definitions. Such a POSTCONDITION is not
    /// constant-level even when it reads no variable.
    func containsStateBuiltin(
        _ expression: Expr, seen: Set<String> = []
    ) -> Bool {
        let builtins: Set<String> = [
            "TLCGet", "TLCSet", "TLCGetOrDefault", "TLCGetAndSet",
            "Trace", "CounterExample", "ToTrace", "PickSuccessor",
            "_JsonTrace", "_Possible", "_Counts", "_CheckName",
            "_Track", "_PrintCounts", "TLCCache", "_TLCTrace",
        ]
        switch expression.kind {
        case .identifier(let name):
            if builtins.contains(name) { return true }
            if let definition = definitions[name],
               !seen.contains(name) {
                return containsStateBuiltin(
                    definition.body, seen: seen.union([name]))
            }
        case .functionCall(let name, _):
            if builtins.contains(name) { return true }
            if let definition = definitions[name],
               !seen.contains(name),
               containsStateBuiltin(
                   definition.body, seen: seen.union([name])) {
                return true
            }
        default:
            break
        }
        return children(of: expression).contains {
            containsStateBuiltin($0, seen: seen)
        }
    }

    // MARK: Definition expansion

    /// Expands a top-level definition reference or call, and LET
    /// bindings, one layer. Helper calls inside an expression are
    /// not expanded; they evaluate through the operator table.
    func expanded(_ expression: Expr, depth: Int = 0) throws(TLAError) -> Expr {
        guard depth < 100 else {
            throw semanticError(
                "definition expansion is too deep (recursive definition?)",
                line: expression.line, column: expression.column
            )
        }
        switch expression.kind {
        case .identifier(let name):
            if let definition = definitions[name],
               definition.parameters.isEmpty {
                return try expanded(definition.body, depth: depth + 1)
            }
            return expression
        case .functionCall(let name, let arguments):
            if let definition = definitions[name],
               definition.parameters.count == arguments.count {
                // An operator parameter (Stuttering's
                // `decr(_)`) receiving a LAMBDA or an
                // operator name: calls to it in the body
                // beta-reduce / rename, they do not stay
                // as calls to the parameter name.
                var assignments: [(name: String, value: Expr)] = []
                var operatorBindings: [TLALetBinding] = []
                for (parameter, argument) in zip(
                    definition.parameters, arguments
                ) {
                    if let arity = definition
                        .operatorParameters[parameter] {
                        switch argument.value.kind {
                        case .lambda(let parameters, let body):
                            var binding = TLALetBinding(
                                name: parameter,
                                parameters: parameters, value: body)
                            binding.operatorParameters = [:]
                            operatorBindings.append(binding)
                        case .identifier(let operatorName):
                            let placeholders = (0..<arity).map {
                                "_op_arg_\($0)"
                            }
                            var binding = TLALetBinding(
                                name: parameter,
                                parameters: placeholders,
                                value: Expr(
                                    .functionCall(
                                        name: operatorName,
                                        arguments: placeholders.map {
                                            CallArgument(
                                                label: nil,
                                                value: Expr(
                                                    .identifier($0),
                                                    line: argument
                                                        .value.line))
                                        }),
                                    line: argument.value.line))
                            binding.operatorParameters = [:]
                            operatorBindings.append(binding)
                        default:
                            assignments.append(
                                (name: parameter,
                                 value: argument.value))
                        }
                    } else {
                        assignments.append(
                            (name: parameter, value: argument.value))
                    }
                }
                var body = substituting(
                    definition.body, assignments: assignments)
                if !operatorBindings.isEmpty {
                    body = substitutingCalls(
                        body, bindings: operatorBindings)
                }
                return try expanded(body, depth: depth + 1)
            }
            return expression
        case .letIn(let bindings, let body):
            // A recursive binding (VoteProof's
            // `LET SA[bb \in Ballot] == ... SA[c] ...`)
            // cannot substitute into the body: the inner
            // SA references would be unbound. Keep it as
            // a LET around the expanded body; the
            // evaluator registers it and applies it on
            // demand.
            let bindingNames = Set(bindings.map(\.name))
            let recursive = bindings.filter {
                letBindingIsRecursive($0, among: bindingNames)
            }
            let parameterless = bindings.filter {
                $0.parameters.isEmpty
                    && !letBindingIsRecursive(
                        $0, among: bindingNames)
            }
            var result = substitutingLetBindings(
                body, bindings: parameterless)
            // A parameterized value may read a parameterless
            // binding (YoYo's senders reads downMsgs): fold
            // those in before inlining its call sites.
            let parameterized = bindings
                .filter {
                    !$0.parameters.isEmpty
                        && !letBindingIsRecursive(
                            $0, among: bindingNames)
                }
                .map { binding in
                    var copy = TLALetBinding(
                        name: binding.name,
                        parameters: binding.parameters,
                        value: substitutingLetBindings(
                            binding.value, bindings: parameterless))
                    copy.operatorParameters = binding.operatorParameters
                    return copy
                }
            if !parameterized.isEmpty {
                result = substitutingCalls(result, bindings: parameterized)
            }
            let expandedResult = try expanded(
                result, depth: depth + 1)
            guard !recursive.isEmpty else { return expandedResult }
            let kept = recursive.map { binding in
                var copy = TLALetBinding(
                    name: binding.name,
                    parameters: binding.parameters,
                    value: substitutingLetBindings(
                        binding.value, bindings: parameterless))
                copy.operatorParameters = binding.operatorParameters
                return copy
            }
            return Expr(
                .letIn(bindings: kept, body: expandedResult),
                line: expression.line, column: expression.column)
        case .label(_, let body):
            return try expanded(body, depth: depth + 1)
        case .subexpression(let base, let selector):
            let operators = definitionOperators()
            let selected = try selectSubexpression(
                base: base, selector: selector, operators: operators)
            return try expanded(selected, depth: depth + 1)
        case .subexpressionApply(let base, let arguments):
            let operators = definitionOperators()
            let instantiated = try instantiateSubexpression(
                base: base, arguments: arguments, operators: operators)
            return try expanded(instantiated, depth: depth + 1)
        default:
            return expression
        }
    }

    /// Expands references to definitions whose body mentions a
    /// prime, wherever they sit in an action conjunct: `V = 1`
    /// with `V == x'` assigns x' (TLC's getPrimedVar sees the
    /// prime in the body), and `F(x) = x + 1` with `F(a) == a'`
    /// reads the next state through the lazy argument. Ordinary
    /// helper references stay calls, as before.
    func isKnownOutsideDomain(_ key: Expr, domain: Expr) -> Bool {
        guard let keyValue = try? evaluate(
            key, environment: Environment(constantValues),
            operators: definitionOperators()),
              let member = try? isMember(
                keyValue, ofSetExpression: domain,
                environment: Environment(constantValues),
                operators: definitionOperators(), depth: 0)
        else { return false }
        return !member
    }

    func expandPrimedReferences(
        _ expression: Expr, bound: Set<String> = [], depth: Int = 0
    ) -> Expr {
        guard depth < 100 else { return expression }
        func expand(_ expr: Expr, bound: Set<String> = []) -> Expr {
            expandPrimedReferences(
                expr, bound: bound, depth: depth + 1)
        }
        switch expression.kind {
        case .identifier(let name):
            if !bound.contains(name),
               let definition = definitions[name],
               definition.parameters.isEmpty,
               containsPrime(definition.body) {
                return expand(definition.body)
            }
            return expression
        case .functionCall(let name, let arguments):
            let expandedArguments = arguments.map {
                CallArgument(
                    label: $0.label,
                    value: expand($0.value, bound: bound))
            }
            if !bound.contains(name),
               let definition = definitions[name],
               definition.parameters.count == arguments.count,
               definition.operatorParameters.isEmpty,
               containsPrime(definition.body) {
                let assignments = zip(
                    definition.parameters,
                    expandedArguments.map(\.value)
                ).map { (name: $0.0, value: $0.1) }
                return expand(substituting(
                    definition.body, assignments: assignments))
            }
            return Expr(
                .functionCall(name: name, arguments: expandedArguments),
                line: expression.line, column: expression.column)
        case .tlaIndex(let base, let key):
            if case .identifier(let name) = base.kind,
               !bound.contains(name),
               let definition = definitions[name],
               case .functionConstructor(let binders, let body)
                   = definition.body.kind,
               binders.count == 1,
               containsPrime(body),
               // A key known to be outside the lambda domain
               // stays unexpanded so the domain check downstream
               // fails it, as in TLC's getFcnContext.
               !isKnownOutsideDomain(key, domain: binders[0].domain) {
                return expand(substituting(body, assignments: [
                    (name: binders[0].name,
                     value: expand(key, bound: bound)),
                ]))
            }
            return Expr(
                .tlaIndex(
                    base: expand(base, bound: bound),
                    key: expand(key, bound: bound)),
                line: expression.line, column: expression.column)
        case .binary(let binaryOperator, let left, let right):
            return Expr(
                .binary(
                    binaryOperator,
                    expand(left, bound: bound),
                    expand(right, bound: bound)),
                line: expression.line, column: expression.column)
        case .unary(let unaryOperator, let inner):
            return Expr(
                .unary(unaryOperator, expand(inner, bound: bound)),
                line: expression.line, column: expression.column)
        case .conditional(let condition, let thenExpr, let elseExpr):
            return Expr(
                .conditional(
                    condition: expand(condition, bound: bound),
                    then: expand(thenExpr, bound: bound),
                    else: expand(elseExpr, bound: bound)),
                line: expression.line, column: expression.column)
        case .quantified(let isUniversal, let binders, let body):
            let inner = bound.union(binders.flatMap(\.boundNames))
            return Expr(
                .quantified(
                    isUniversal: isUniversal,
                    binders: binders.map {
                        TLABinder(
                            name: $0.name,
                            domain: expand($0.domain, bound: bound),
                            tupleNames: $0.tupleNames)
                    },
                    body: expand(body, bound: inner)),
                line: expression.line, column: expression.column)
        case .functionConstructor(let binders, let body):
            let inner = bound.union(binders.flatMap(\.boundNames))
            return Expr(
                .functionConstructor(
                    binders: binders.map {
                        TLABinder(
                            name: $0.name,
                            domain: expand($0.domain, bound: bound),
                            tupleNames: $0.tupleNames)
                    },
                    body: expand(body, bound: inner)),
                line: expression.line, column: expression.column)
        case .setBuilder(let element, let binders, let predicate):
            let inner = bound.union(binders.flatMap(\.boundNames))
            return Expr(
                .setBuilder(
                    element: expand(element, bound: inner),
                    binders: binders.map {
                        TLABinder(
                            name: $0.name,
                            domain: expand($0.domain, bound: bound),
                            tupleNames: $0.tupleNames)
                    },
                    predicate: predicate.map {
                        expand($0, bound: inner)
                    }),
                line: expression.line, column: expression.column)
        case .choose(let binder, let body):
            return Expr(
                .choose(
                    binder: TLABinder(
                        name: binder.name,
                        domain: expand(binder.domain, bound: bound),
                        tupleNames: binder.tupleNames),
                    body: expand(
                        body,
                        bound: bound.union(binder.boundNames))),
                line: expression.line, column: expression.column)
        case .letIn(let bindings, let body):
            let shadow = bound.union(bindings.map(\.name))
            return Expr(
                .letIn(
                    bindings: bindings.map {
                        TLALetBinding(
                            name: $0.name,
                            parameters: $0.parameters,
                            value: expand(
                                $0.value,
                                bound: shadow.union($0.parameters)),
                            operatorParameters: $0.operatorParameters)
                    },
                    body: expand(body, bound: shadow)),
                line: expression.line, column: expression.column)
        case .except(let base, let updates):
            return Expr(
                .except(
                    base: expand(base, bound: bound),
                    updates: updates.map { update in
                        TLAExceptUpdate(
                            path: update.path.map { component in
                                switch component {
                                case .key(let key):
                                    return .key(expand(
                                        key, bound: bound))
                                case .field:
                                    return component
                                }
                            },
                            value: expand(
                                update.value,
                                bound: bound.union(["@"])))
                    }),
                line: expression.line, column: expression.column)
        case .label(let name, let body):
            return Expr(
                .label(name: name, body: expand(body, bound: bound)),
                line: expression.line, column: expression.column)
        default:
            return expression
        }
    }

    /// Inlines calls to parameterized LET bindings wherever
    /// they sit, including binder domains and set-builder
    /// predicates (YoYo's `senders(v)` inside the keep
    /// existential's domain). A binder or inner LET of the
    /// same name shadows the binding.
    func substitutingCalls(
        _ expression: Expr, bindings: [TLALetBinding]
    ) -> Expr {
        func walk(
            _ expr: Expr, _ active: [TLALetBinding], depth: Int = 0
        ) -> Expr {
            if case .functionCall(let name, let arguments) = expr.kind,
               let binding = active.first(where: { $0.name == name }),
               binding.parameters.count == arguments.count {
                let assignments = zip(
                    binding.parameters, arguments.map(\.value)
                ).map { (name: $0.0, value: $0.1) }
                // A recursive LET operator keeps its inner
                // call; evaluate() registers it instead.
                guard depth < 100 else { return expr }
                return walk(
                    substituting(binding.value, assignments: assignments),
                    active, depth: depth + 1)
            }
            let line = expr.line
            let column = expr.column
            func shadowed(_ names: [String]) -> [TLALetBinding] {
                active.filter { !names.contains($0.name) }
            }
            switch expr.kind {
            case .quantified(let isUniversal, let binders, let body):
                var earlier: [String] = []
                let newBinders = binders.map { binder -> TLABinder in
                    let domain = walk(binder.domain, shadowed(earlier))
                    earlier += binder.boundNames
                    var copy = TLABinder(
                        name: binder.name, domain: domain)
                    copy.tupleNames = binder.tupleNames
                    return copy
                }
                return Expr(.quantified(
                    isUniversal: isUniversal, binders: newBinders,
                    body: walk(body, shadowed(earlier))),
                    line: line, column: column)
            case .functionConstructor(let binders, let body):
                var earlier: [String] = []
                let newBinders = binders.map { binder -> TLABinder in
                    let domain = walk(binder.domain, shadowed(earlier))
                    earlier += binder.boundNames
                    var copy = TLABinder(
                        name: binder.name, domain: domain)
                    copy.tupleNames = binder.tupleNames
                    return copy
                }
                return Expr(.functionConstructor(
                    binders: newBinders,
                    body: walk(body, shadowed(earlier))),
                    line: line, column: column)
            case .setBuilder(let element, let binders, let predicate):
                var earlier: [String] = []
                let newBinders = binders.map { binder -> TLABinder in
                    let domain = walk(binder.domain, shadowed(earlier))
                    earlier += binder.boundNames
                    var copy = TLABinder(
                        name: binder.name, domain: domain)
                    copy.tupleNames = binder.tupleNames
                    return copy
                }
                return Expr(.setBuilder(
                    element: walk(element, shadowed(earlier)),
                    binders: newBinders,
                    predicate: predicate.map {
                        walk($0, shadowed(earlier))
                    }),
                    line: line, column: column)
            case .choose(let binder, let body):
                var copy = TLABinder(
                    name: binder.name,
                    domain: walk(binder.domain, active))
                copy.tupleNames = binder.tupleNames
                return Expr(.choose(
                    binder: copy,
                    body: walk(body, shadowed(binder.boundNames))),
                    line: line, column: column)
            case .letIn(let inner, let body):
                let names = inner.map(\.name)
                return Expr(.letIn(
                    bindings: inner.map { binding in
                        var copy = TLALetBinding(
                            name: binding.name,
                            parameters: binding.parameters,
                            value: walk(
                                binding.value,
                                shadowed(names + binding.parameters)))
                        copy.operatorParameters =
                            binding.operatorParameters
                        return copy
                    },
                    body: walk(body, shadowed(names))),
                    line: line, column: column)
            case .lambda(let parameters, let body):
                return Expr(.lambda(
                    parameters: parameters,
                    body: walk(body, shadowed(parameters))),
                    line: line, column: column)
            case .actionBox(let body, let subscriptExpression, let isAlways):
                return Expr(.actionBox(
                    body: walk(body, active),
                    subscript: walk(subscriptExpression, active),
                    isAlways: isAlways), line: line, column: column)
            case .actionDiamond(let body, let subscriptExpression):
                return Expr(.actionDiamond(
                    body: walk(body, active),
                    subscript: walk(subscriptExpression, active)),
                    line: line, column: column)
            case .fairness(let isStrong, let subscriptExpression, let action):
                return Expr(.fairness(
                    isStrong: isStrong,
                    subscript: walk(subscriptExpression, active),
                    action: walk(action, active)),
                    line: line, column: column)
            case .label(let name, let body):
                return Expr(.label(name: name, body: walk(body, active)),
                            line: line, column: column)
            case .subexpression(let base, let selector):
                return Expr(.subexpression(
                    base: walk(base, active), selector: selector),
                    line: line, column: column)
            default:
                return rebuildingExpression(expr) { walk($0, active) }
            }
        }
        return walk(expression, bindings)
    }

    func flatten(
        _ expression: Expr, operator binaryOperator: BinaryOperator
    ) throws(TLAError) -> [Expr] {
        let expanded = try expanded(expression)
        if case .binary(let op, let left, let right) = expanded.kind,
           op == binaryOperator {
            return try flatten(left, operator: binaryOperator)
                + flatten(right, operator: binaryOperator)
        }
        return [expanded]
    }

    // MARK: Spec, Init, Next

    /// `<>[][A]_e`: eventually every step is an A step
    /// or leaves e unchanged (FiniteMonotonic's
    /// FairSpec). As a Spec conjunct it restricts the
    /// fair cycles, like fairness.
    func isEventuallyAlwaysAction(_ expression: Expr) -> Bool {
        guard let expanded = try? expanded(expression)
        else { return false }
        if case .quantified(true, _, let inner) = expanded.kind {
            return isEventuallyAlwaysAction(inner)
        }
        guard case .eventually(let inner) = expanded.kind,
              case .actionBox(_, _, true) = inner.kind
        else { return false }
        return true
    }

    mutating func resolveSpec() throws(TLAError) -> (init: Expr, next: Expr) {
        if let config, let initName = config.initName,
           let nextName = config.nextName {
            self.initName = initName
            self.nextName = nextName
            guard let initDefinition = definitions[initName] else {
                throw semanticError(".cfg INIT '\(initName)' is not defined")
            }
            guard let nextDefinition = definitions[nextName] else {
                throw semanticError(".cfg NEXT '\(nextName)' is not defined")
            }
            return (initDefinition.body, nextDefinition.body)
        }
        let specDefinition: TLAModule.Definition?
        if let name = config?.specification {
            specName = name
            guard let definition = definitions[name] else {
                throw semanticError(
                    ".cfg SPECIFICATION '\(name)' is not defined in the module"
                )
            }
            specDefinition = definition
        } else {
            specDefinition = definitions["Spec"]
            if specDefinition != nil { specName = "Spec" }
        }
        guard let specDefinition else {
            // INIT without NEXT (or the reverse) in the .cfg, and
            // an ASSUME-only module, are complete runs in TLC: the
            // missing half is TRUE / FALSE.
            let falseExpr = Expr(.literal(.bool(false)), line: 0)
            let trueExpr = Expr(.literal(.bool(true)), line: 0)
            if let config, let name = config.initName {
                guard let definition = definitions[name] else {
                    throw semanticError(
                        ".cfg INIT '\(name)' is not defined")
                }
                initName = name
                hasNextRelation = false
                return (definition.body, falseExpr)
            }
            if let config, let name = config.nextName {
                guard let definition = definitions[name] else {
                    throw semanticError(
                        ".cfg NEXT '\(name)' is not defined")
                }
                nextName = name
                return (trueExpr, definition.body)
            }
            guard let initDefinition = definitions["Init"],
                  let nextDefinition = definitions["Next"] else {
                if !module.assumptions.isEmpty
                    || !module.theorems.isEmpty {
                    // ASSUME-only and THEOREM-only modules have
                    // no state graph; theorems are discharged
                    // by `proveTheoremsTLA`, not the checker.
                    assumeOnly = true
                    hasNextRelation = false
                    return (trueExpr, falseExpr)
                }
                throw semanticError(
                    "no Spec, Init, or Next definition to check; add a "
                        + "SPECIFICATION to the .cfg or define Spec"
                )
            }
            initName = "Init"
            nextName = "Next"
            return (initDefinition.body, nextDefinition.body)
        }
        var initExpr: Expr?
        var nextExpr: Expr?
        var initConjuncts: [Expr] = []
        for conjunct in try flatten(specDefinition.body, operator: .and) {
            switch conjunct.kind {
            case .actionBox(let body, let subscriptExpression, _):
                try validateSubscript(subscriptExpression, line: conjunct.line)
                nextExpr = body
                if case .identifier(let name) = body.kind { nextName = name }
            case .fairness(let isStrong, let subscriptExpression, let action):
                try validateSubscript(subscriptExpression, line: conjunct.line)
                fairness.append((
                    isStrong, action, [], subscriptExpression
                ))
            case .quantified(true, let binders, let body):
                if case .fairness(let isStrong, let subscriptExpression, let action)
                    = body.kind {
                    try validateSubscript(
                        subscriptExpression, line: conjunct.line
                    )
                    fairness.append((
                        isStrong, action, binders, subscriptExpression
                    ))
                } else if isEventuallyAlwaysAction(body) {
                    specAssumptions.append((
                        name: uniqueName("SpecAssumption"),
                        body: conjunct
                    ))
                } else {
                    specProperties.append((
                        name: uniqueName("SpecProperty"), body: conjunct
                    ))
                }
            case .always, .eventually, .leadsTo:
                if isEventuallyAlwaysAction(conjunct) {
                    specAssumptions.append((
                        name: uniqueName("SpecAssumption"),
                        body: conjunct
                    ))
                    continue
                }
                if containsPrime(conjunct) {
                    throw semanticError(
                        "a temporal conjunct in Spec mentions primed "
                            + "variables outside an [A]_vars form",
                        line: conjunct.line)
                }
                specProperties.append((
                    name: uniqueName("SpecProperty"), body: conjunct
                ))
            case .identifier(let name) where definitions[name] != nil:
                if initExpr == nil {
                    initExpr = conjunct
                    initName = name
                } else {
                    specProperties.append((name: name, body: conjunct))
                }
            default:
                // An inline Init conjunct, e.g. Spec == x = 0 /\ ...
                initConjuncts.append(conjunct)
            }
        }
        if initExpr == nil, !initConjuncts.isEmpty {
            initExpr = initConjuncts.dropFirst().reduce(initConjuncts[0]) {
                Expr(.binary(.and, $0, $1), line: $1.line)
            }
        }
        guard let initExpr else {
            throw semanticError(
                "Spec must have the shape Init /\\ [][Next]_vars "
                    + "(fairness and temporal conjuncts aside)",
                line: specDefinition.line
            )
        }
        // A Spec with no box: TLC computes initial states first
        // (none means success with an empty queue), then refuses
        // the missing next-state relation as a config error.
        if nextExpr == nil { hasNextRelation = false }
        return (initExpr, nextExpr
            ?? Expr(.trap("no-box-spec"), line: specDefinition.line))
    }

    /// The variables a subscript lists: `vars`, one variable,
    /// or a tuple of variables, possibly a proper subset
    /// (`WF_cat_box`, `[][Next]_x`). A general expression
    /// subscript throws; callers that can read one (fairness,
    /// `[][A]_e` properties) fall back to the expression form.
    @discardableResult
    func validateSubscript(
        _ expression: Expr, line: Int
    ) throws(TLAError) -> [String] {
        // SDP's vars == <<user_vars, sdpsvr_vars, ...>>
        // where each component is itself a tuple of
        // variables: flatten nested tuples (through
        // definitions) into the variable list.
        func flatten(_ expr: Expr, depth: Int) throws(TLAError)
            -> [String]
        {
            guard depth < 100 else {
                throw semanticError(
                    "the _vars subscript must be vars or a tuple "
                        + "of variables", line: line)
            }
            let expanded = try expanded(expr)
            switch expanded.kind {
            case .arrayLiteral(let elements):
                var names: [String] = []
                for element in elements {
                    names += try flatten(element, depth: depth + 1)
                }
                return names
            case .identifier(let name):
                return [name]
            default:
                throw semanticError(
                    "the _vars subscript must be vars or a tuple "
                        + "of variables", line: line)
            }
        }
        let names = try flatten(expression, depth: 0)
        guard Set(names).isSubset(of: variableNames),
              Set(names).count == names.count else {
            throw semanticError(
                "the subscript (\(names.joined(separator: ", "))) "
                    + "must list distinct variables of the module",
                line: line
            )
        }
        return names
    }

    /// Every initial state Init determines, in domain order.
    /// Init is solved as a predicate over the plain variables
    /// (see PredicateSolver): membership, disjunction,
    /// quantification, CASE, and two-sided bounds enumerate;
    /// an unconstrained or infinitely-ranging variable is a
    /// clear semantic error.
    /// Definitions that are just a variable under another name
    /// (`V == x`, chains included): TLC's getVar looks through
    /// them, so `V = 1` in Init assigns x and `B' \in S` in Next
    /// constrains x'.
    func variableAliases() -> [(name: String, value: Expr)] {
        var aliases: [(name: String, value: Expr)] = []
        for definition in module.definitions
        where definition.parameters.isEmpty {
            var current = definition.body
            var seen: Set<String> = [definition.name]
            while case .identifier(let name) = current.kind {
                if variableNames.contains(name) {
                    aliases.append((
                        name: definition.name,
                        value: Expr(.identifier(name), line: definition.line)
                    ))
                    break
                }
                guard seen.insert(name).inserted,
                      let next = definitions[name],
                      next.parameters.isEmpty else { break }
                current = next.body
            }
        }
        return aliases
    }

    func solveInit(_ initExpr: Expr) throws(TLAError) -> [[Value]] {
        let initExpr = substituting(
            initExpr, assignments: variableAliases())
        if containsPrime(initExpr) {
            throw semanticError(
                "Init must not mention primed variables",
                line: initExpr.line
            )
        }
        var solver = PredicateSolver(
            variables: module.variables,
            operators: definitionOperators(), primed: false
        )
        let solutions: [[String: Value]]
        do throws(TLAError) {
            solutions = try solver.solve(
                initExpr, environment: Environment(constantValues), bound: [],
                assignment: [:], domains: [:], depth: 0
            )
        } catch {
            // Domain failures are specification errors (the spec
            // does not determine finitely many initial states);
            // other evaluation failures keep their kind.
            if case .evaluation(let message) = error,
               message.contains("finite domain")
                || message.contains("infinite set")
                || message.contains("too large") {
                throw semanticError(message, line: initExpr.line)
            }
            throw error
        }
        // An unsatisfiable Init is not an error in TLC: the search
        // succeeds with zero initial states (corpus checker/init).
        var states: [[Value]] = []
        var seen: Set<[Value]> = []
        for solution in solutions {
            let missing = module.variables.filter { solution[$0] == nil }
            guard missing.isEmpty else {
                throw semanticError(
                    "Init does not determine an initial value for "
                        + missing.joined(separator: ", ")
                        + " (constrain each variable with an equality, "
                        + "a finite membership, or two-sided bounds)",
                    line: initExpr.line
                )
            }
            let state = module.variables.map { solution[$0]! }
            if seen.insert(state).inserted { states.append(state) }
        }
        return states
    }

    // MARK: Actions

    func extractActions(_ nextExpr: Expr) throws(TLAError) -> [AnalyzedAction] {
        let disjuncts = try nextDisjuncts(nextExpr)
        var actions: [AnalyzedAction] = []
        for (index, disjunct) in disjuncts.enumerated() {
            actions += try extractAction(
                disjunct, binders: [],
                inlineName: disjuncts.count == 1 ? "Next" : "Next\(index + 1)"
            )
        }
        return actions
    }

    /// The finite domain a `\E` binder ranges over. A domain may
    /// depend on earlier binders (`\E seat \in Seats : \E fork \in
    /// {Left(seat), Right(seat)} : ...`, the philosophers shape):
    /// the parameter then ranges over the union of its domains and
    /// a membership guard restores the exact domain for each
    /// combination of the earlier binders.
    func binderDomain(
        _ binder: TLABinder,
        earlier: [(name: String, domain: [Value], domainGuard: Expr?)]
    ) throws(TLAError) -> (domain: [Value], domainGuard: Expr?) {
        var calls: Set<String> = []
        var identifiers: Set<String> = []
        collectNames(in: binder.domain, calls: &calls, identifiers: &identifiers)
        let stateDependent = identifiers.intersection(variableNames)
        guard stateDependent.isEmpty else {
            throw semanticError(
                "the domain of '\(binder.name)' depends on state "
                    + "(\(stateDependent.sorted().joined(separator: ", "))); "
                    + "state-dependent action domains are not supported yet",
                line: binder.domain.line
            )
        }
        let earlierNames = Set(earlier.map(\.name))
        guard !identifiers.intersection(earlierNames).isEmpty else {
            do {
                return (try setElements(
                    of: evaluate(
                        binder.domain, environment: Environment(constantValues),
                        operators: definitionOperators()
                    ),
                    context: "domain of '\(binder.name)'"
                ), nil)
            } catch {
                let constantNames = identifiers.intersection(module.constants)
                guard !constantNames.isEmpty, config == nil else { throw error }
                throw semanticError(
                    "the domain of '\(binder.name)' depends on constant(s) "
                        + constantNames.sorted().joined(separator: ", ")
                        + ", which need a .cfg assignment "
                        + "(CONSTANTS \(constantNames.sorted()[0]) = {...})",
                    line: binder.domain.line
                )
            }
        }
        var combinations: [[(name: String, value: Value)]] = [[]]
        for earlierBinder in earlier {
            combinations = combinations.flatMap { combination in
                earlierBinder.domain.map {
                    combination + [(name: earlierBinder.name, value: $0)]
                }
            }
            guard combinations.count <= 1_000_000 else {
                throw semanticError(
                    "the domain of '\(binder.name)' depends on earlier "
                        + "binders with over 1,000,000 combinations",
                    line: binder.domain.line
                )
            }
        }
        var domain: [Value] = []
        var seen: Set<Value> = []
        for combination in combinations {
            var environment = Environment(constantValues)
            for entry in combination {
                environment[entry.name] = entry.value
            }
            let elements = try setElements(
                of: evaluate(
                    binder.domain, environment: environment,
                    operators: definitionOperators()
                ),
                context: "domain of '\(binder.name)'"
            )
            for element in elements where seen.insert(element).inserted {
                domain.append(element)
            }
        }
        let domainGuard = Expr(
            .binary(
                .membership,
                Expr(.identifier(binder.name), line: binder.domain.line),
                binder.domain
            ),
            line: binder.domain.line
        )
        return (domain, domainGuard)
    }

    /// The disjuncts of Next, preserving action references so traces
    /// name the action (`increment`, not `Next`). A definition that
    /// expands to a disjunction is split; anything else is one
    /// disjunct as written.
    func nextDisjuncts(_ expression: Expr) throws(TLAError) -> [Expr] {
        let expanded = try expanded(expression)
        if case .binary(.or, let left, let right) = expanded.kind {
            return try nextDisjuncts(left) + nextDisjuncts(right)
        }
        // Next == increment: follow the reference so the action
        // keeps its own name. An action definition whose body is a
        // conjunction is not followed; it is the disjunct.
        if case .identifier(let name) = expression.kind,
           let definition = definitions[name] {
            switch definition.body.kind {
            case .identifier, .functionCall, .quantified, .letIn:
                return try nextDisjuncts(definition.body)
            default:
                break
            }
        }
        return [expression]
    }

    func extractAction(
        _ expression: Expr,
        binders: [(name: String, domain: [Value], domainGuard: Expr?)],
        inlineName: String
    ) throws(TLAError) -> [AnalyzedAction] {
        // A primed substituted expression in Next does not
        // assign in TLC; the evaluation fails. (In a PROPERTY
        // the same definition reads the after state and is
        // fine -- the refinement mapping shape.)
        var referencedCalls: Set<String> = []
        var referencedNames: Set<String> = []
        collectNames(
            in: expression, calls: &referencedCalls,
            identifiers: &referencedNames)
        if let primed = referencedCalls.union(referencedNames)
            .intersection(primedSubstitutedDefinitions).first {
            return [try makeAction(
                name: inlineName,
                body: Expr(
                    .trap(
                        "primed substituted expression in Next "
                            + "('\(primed)') does not assign"),
                    line: expression.line),
                binders: binders, line: expression.line,
                alreadyExpanded: true
            )]
        }
        // A named action keeps its name for traces and fairness;
        // expanding it first would lose it.
        if case .identifier(let name) = expression.kind,
           let definition = definitions[name] {
            return [try makeAction(
                name: name, body: definition.body,
                binders: binders, line: expression.line
            )]
        }
        if case .functionCall(let name, _) = expression.kind,
           definitions[name] != nil {
            return [try makeAction(
                name: name, body: try expanded(expression),
                binders: binders, line: expression.line,
                alreadyExpanded: true
            )]
        }
        let expanded = try expanded(expression)
        switch expanded.kind {
        case .quantified(false, let quantifiedBinders, let body):
            // A binder domain may read a variable through a
            // definition (SpanTreeTest's `\E m \in Nbrs(n)`
            // where Nbrs reads Edges): collect names
            // transitively through definition bodies.
            var domainNames: Set<String> = []
            var visitedDefinitions: Set<String> = []
            func collectDomainNames(_ expr: Expr) {
                var calls: Set<String> = []
                var identifiers: Set<String> = []
                collectNames(
                    in: expr, calls: &calls,
                    identifiers: &identifiers)
                domainNames.formUnion(identifiers)
                for name in calls.union(identifiers) {
                    if let definition = definitions[name],
                       visitedDefinitions.insert(name).inserted {
                        collectDomainNames(definition.body)
                    }
                }
            }
            for binder in quantifiedBinders {
                collectDomainNames(binder.domain)
            }
            if !domainNames.intersection(variableNames).isEmpty
                || quantifiedBinders.contains(
                    where: { containsPrime($0.domain) }) {
                return [try makeAction(
                    name: inlineName, body: expanded, binders: binders,
                    line: expanded.line, alreadyExpanded: true
                )]
            }
            var allBinders = binders
            var tupleGuards: [Expr] = []
            for binder in quantifiedBinders {
                if let tupleNames = binder.tupleNames {
                    // \E <<i, j>> \in {<<1, 2>>} : A(i + j):
                    // component binders over the projected domains,
                    // with a membership guard restoring the tuple.
                    let domain = try setElements(
                        of: evaluate(
                            binder.domain,
                            environment: Environment(constantValues),
                            operators: definitionOperators()),
                        context: "domain of '\(binder.name)'")
                    var components: [[Value]] =
                        Array(repeating: [], count: tupleNames.count)
                    for element in domain {
                        guard let parts = sequenceElements(of: element),
                              parts.count == tupleNames.count else {
                            throw semanticError(
                                "tuple binder '\(binder.name)' cannot "
                                    + "destructure \(element)",
                                line: binder.domain.line)
                        }
                        for (index, part) in parts.enumerated()
                        where !components[index].contains(where: {
                            valuesEqual($0, part)
                        }) {
                            components[index].append(part)
                        }
                    }
                    for (name, values) in zip(tupleNames, components) {
                        allBinders.append((name, values, nil))
                    }
                    tupleGuards.append(Expr(
                        .binary(
                            .membership,
                            Expr(.arrayLiteral(tupleNames.map {
                                Expr(.identifier($0), line: binder.domain.line)
                            }), line: binder.domain.line),
                            binder.domain),
                        line: binder.domain.line))
                    continue
                }
                guard !variableNames.contains(binder.name),
                      !module.constants.contains(binder.name),
                      definitions[binder.name] == nil else {
                    throw semanticError(
                        "binder '\(binder.name)' shadows a declared name; "
                            + "rename the binder",
                        line: binder.domain.line
                    )
                }
                let resolved = try binderDomain(binder, earlier: allBinders)
                allBinders.append((binder.name, resolved.domain, resolved.domainGuard))
            }
            var guardedBody = body
            for guardExpr in tupleGuards {
                guardedBody = Expr(
                    .binary(.and, guardExpr, guardedBody),
                    line: body.line)
            }
            return try extractAction(
                guardedBody, binders: allBinders, inlineName: inlineName
            )
        case .identifier(let name) where definitions[name] != nil:
            return [try makeAction(
                name: name, body: definitions[name]!.body,
                binders: binders, line: expanded.line
            )]
        case .functionCall(let name, _) where definitions[name] != nil:
            // expanded() already substituted the call arguments.
            return [try makeAction(
                name: name, body: expanded, binders: binders,
                line: expanded.line, alreadyExpanded: true
            )]
        case .binary(.or, _, _):
            // A disjunction under Next's binders distributes over
            // them: `\E seat \in Seats : Hunger(seat) \/ Eat(seat)`
            // is two actions, each quantified over seat. This also
            // lets a later binder's domain depend on an earlier one
            // (`\E fork \in {Left(seat), Right(seat)} : Pick(...)`).
            // Split without expanding the leaves: flatten
            // expands each disjunct, which would lose a named
            // action call's name (`Inc(p)` under `\E p`), and
            // fairness names it.
            func disjuncts(of expr: Expr) -> [Expr] {
                if case .binary(.or, let left, let right) = expr.kind {
                    return disjuncts(of: left) + disjuncts(of: right)
                }
                return [expr]
            }
            var actions: [AnalyzedAction] = []
            for (index, disjunct) in disjuncts(of: expanded)
                .enumerated() {
                actions += try extractAction(
                    disjunct, binders: binders,
                    inlineName: "\(inlineName)_\(index + 1)"
                )
            }
            return actions
        default:
            return [try makeAction(
                name: inlineName, body: expanded, binders: binders,
                line: expanded.line, alreadyExpanded: true
            )]
        }
    }

    func makeAction(
        name: String,
        body: Expr,
        binders: [(name: String, domain: [Value], domainGuard: Expr?)],
        line: Int,
        alreadyExpanded: Bool = false
    ) throws(TLAError) -> AnalyzedAction {
        let combinations = binders.reduce(1) { $0 * $1.domain.count }
        guard combinations <= 1_000_000 else {
            throw semanticError(
                "action '\(name)' has \(combinations) argument "
                    + "combinations, over the 1,000,000 cap",
                line: line
            )
        }
        var paths = try extractPaths(body)
        // A binder whose domain depends on an earlier binder ranges
        // over the union of its domains here; the membership guard
        // restores the exact dependent domain per combination.
        let domainGuards = binders.compactMap(\.domainGuard)
        if !domainGuards.isEmpty {
            for index in paths.indices {
                paths[index].guards = domainGuards + paths[index].guards
            }
        }
        return AnalyzedAction(
            name: name,
            parameters: binders.map { binder in
                var parameter = AnalyzedParameter(
                    label: nil, name: binder.name, type: .int, line: line
                )
                parameter.domainOverride = binder.domain
                return parameter
            },
            paths: paths,
            line: line
        )
    }

    struct PathBuilder {
        var guards: [Expr] = []
        var assignments: [String: Expr] = [:]
        var unchanged: Set<String> = []
        var primeConstraints: [Expr] = []
    }

    func extractPaths(_ body: Expr) throws(TLAError) -> [ActionPath] {
        var builders: [PathBuilder] = []
        for disjunct in try flatten(body, operator: .or) {
            builders += try processConjuncts(
                try flatten(disjunct, operator: .and), into: [PathBuilder()]
            )
        }
        guard builders.count <= 1024 else {
            throw semanticError(
                "an action expands to \(builders.count) paths, over the cap",
                line: body.line
            )
        }
        return try builders.map { (builder) throws(TLAError) in
            let mentioned = builder.primeConstraints.reduce(
                into: Set<String>()
            ) { $0.formUnion(primedVariablesMentioned(in: $1)) }
            let unconstrained = module.variables.filter {
                builder.assignments[$0] == nil
                    && !builder.unchanged.contains($0)
                    && !mentioned.contains($0)
            }
            guard unconstrained.isEmpty else {
                throw semanticError(
                    "an action does not constrain "
                        + unconstrained.map { "\($0)'" }.joined(separator: ", ")
                        + "; add an assignment or UNCHANGED (an "
                        + "unconstrained next value cannot be enumerated)",
                    line: body.line
                )
            }
            // A relational variable needs a finite domain the
            // solver can enumerate (see PredicateSolver): an
            // equality, a finite membership, UNCHANGED, or
            // two-sided bounds. Anything else is infinite or
            // undetermined, and is rejected here rather than
            // guessed at run time.
            let determined = determinedVariables(
                in: builder.primeConstraints
            )
            let undetermined = module.variables.filter {
                builder.assignments[$0] == nil
                    && !builder.unchanged.contains($0)
                    && !determined.contains($0)
            }
            guard undetermined.isEmpty else {
                throw semanticError(
                    "cannot determine a finite domain for "
                        + undetermined.map { "'\($0)'" }
                            .joined(separator: ", ")
                        + "; constrain it with an equality, "
                        + "'\(undetermined[0])' \\in S' for a finite "
                        + "set S, UNCHANGED, or two-sided bounds",
                    line: body.line
                )
            }
            try checkFiniteDomains(
                in: builder.primeConstraints,
                assigned: Set(builder.assignments.keys))
            // Assigning and leaving UNCHANGED the same variable is
            // not an error in TLC (it warns): the UNCHANGED filters
            // the successors to those where the assigned value
            // equals the current one. Route it through the solver
            // as a prime constraint.
            let conflicting = builder.unchanged.filter {
                builder.assignments[$0] != nil
            }
            var path = ActionPath()
            path.guards = builder.guards
            path.assignments = module.variables.compactMap { name in
                builder.assignments[name].map {
                    (name: name,
                     value: factoringRepeatedSubexpressions($0))
                }
            }
            path.primeConstraints = builder.primeConstraints
            if !conflicting.isEmpty {
                let operand = conflicting.count == 1
                    ? Expr(.identifier(conflicting.first!), line: body.line)
                    : Expr(.arrayLiteral(conflicting.sorted().map {
                        Expr(.identifier($0), line: body.line)
                    }), line: body.line)
                path.primeConstraints.append(
                    Expr(.unchanged(operand), line: body.line))
            }
            path.unchangedNames = module.variables.filter {
                builder.unchanged.contains($0) && !conflicting.contains($0)
            }
            return path
        }
    }

    func containsUnchanged(_ expression: Expr) -> Bool {
        if case .unchanged = expression.kind { return true }
        return children(of: expression).contains {
            containsUnchanged($0)
        }
    }

    /// Whether a binder domain reads anything but constants,
    /// definitions, and builtins (state, an action
    /// parameter, an earlier binder): such a domain cannot
    /// be enumerated at lowering time. Names are collected
    /// transitively through definition bodies: a domain
    /// that is a definition filtering a state variable
    /// (`\E m \in p1aMessages`, SimplifiedFastPaxos;
    /// `\E sq \in PermSeqs(toSchedule)`, allocator) reads
    /// state even though only the definition's name is
    /// syntactically in the domain. A definition's
    /// parameters are bound inside its body, so they do
    /// not count; the arguments at the call site do.
    func binderDomainReadsNonConstant(
        _ binders: [TLABinder]
    ) -> Bool {
        var earlier: Set<String> = []
        for binder in binders {
            var calls: Set<String> = []
            var identifiers: Set<String> = []
            var visited: Set<String> = []
            func collect(_ expression: Expr) {
                var localCalls: Set<String> = []
                var localIdentifiers: Set<String> = []
                collectNames(
                    in: expression, calls: &localCalls,
                    identifiers: &localIdentifiers)
                calls.formUnion(localCalls)
                identifiers.formUnion(localIdentifiers)
                for name in localCalls.union(localIdentifiers) {
                    guard let definition = definitions[name],
                          visited.insert(name).inserted else {
                        continue
                    }
                    var bodyCalls: Set<String> = []
                    var bodyIdentifiers: Set<String> = []
                    collectNames(
                        in: definition.body, calls: &bodyCalls,
                        identifiers: &bodyIdentifiers)
                    let parameters = Set(definition.parameters)
                    calls.formUnion(bodyCalls.subtracting(parameters))
                    identifiers.formUnion(
                        bodyIdentifiers.subtracting(parameters))
                    for inner in bodyCalls.union(bodyIdentifiers)
                        .subtracting(parameters) {
                        if let innerDefinition = definitions[inner],
                           visited.insert(inner).inserted {
                            collect(innerDefinition.body)
                        }
                    }
                }
            }
            collect(binder.domain)
            let known = Set(module.constants)
                .union(definitions.keys)
                .union(tlaBuiltinIdentifiers)
            if !identifiers.subtracting(known).isEmpty
                || !calls.subtracting(known).isEmpty
                || !identifiers.intersection(earlier).isEmpty
                || !calls.intersection(earlier).isEmpty {
                return true
            }
            earlier.formUnion(binder.boundNames)
        }
        return false
    }

    func processConjuncts(
        _ conjuncts: [Expr], into builders: [PathBuilder]
    ) throws(TLAError) -> [PathBuilder] {
        var builders = builders
        for conjunct in conjuncts {
            builders = try processConjunct(conjunct, into: builders)
            guard builders.count <= 1024 else {
                throw semanticError(
                    "an action expands to too many paths", line: conjunct.line
                )
            }
        }
        return builders
    }

    func processConjunct(
        _ conjunct: Expr, into builders: [PathBuilder]
    ) throws(TLAError) -> [PathBuilder] {
        var expanded = expandPrimedReferences(substituting(
            try expanded(conjunct), assignments: variableAliases()))
        // F[2] where F is a function constructor whose body
        // assigns primed variables: applying it is the generator.
        if case .tlaIndex(let base, let key) = expanded.kind,
           case .identifier(let name) = base.kind,
           let definition = definitions[name],
           case .functionConstructor(let binders, let body)
               = definition.body.kind,
           binders.count == 1 {
            if let keyValue = try? evaluate(
                key, environment: Environment(constantValues),
                operators: definitionOperators()),
               let member = try? isMember(
                keyValue, ofSetExpression: binders[0].domain,
                environment: Environment(constantValues),
                operators: definitionOperators(), depth: 0),
               !member {
                throw semanticError(
                    "function applied outside its domain at \(keyValue)",
                    line: conjunct.line)
            }
            expanded = substituting(body, assignments: [
                (name: binders[0].name, value: key),
            ])
        }
        switch expanded.kind {
        case .binary(.and, _, _):
            return try processConjuncts(
                try flatten(expanded, operator: .and), into: builders
            )
        case .binary(.or, _, _):
            var result: [PathBuilder] = []
            for disjunct in try flatten(expanded, operator: .or) {
                result += try processConjuncts(
                    try flatten(disjunct, operator: .and), into: builders
                )
            }
            return result
        case .quantified(false, let binders, let body):
            // A bound that reads state (or a primed variable an
            // earlier conjunct assigned) cannot be enumerated at
            // lowering time: the whole \E is one relational
            // constraint, as in TLC.
            if binderDomainReadsNonConstant(binders)
                || binders.contains(where: { containsPrime($0.domain) }) {
                return addingPrimeConstraint(expanded, to: builders)
            }
            var result: [PathBuilder] = []
            for combination in try binderCombinations(
                binders, environment: Environment(constantValues),
                operators: definitionOperators(), depth: 0
            ) {
                let assignments = combination.map {
                    (name: $0.name, value: Expr(.literal($0.value), line: conjunct.line))
                }
                result += try processConjuncts(
                    try flatten(
                        substituting(body, assignments: assignments),
                        operator: .and
                    ),
                    into: builders
                )
            }
            return result
        case .conditional(let condition, let thenExpr, let elseExpr):
            if containsPrime(condition) {
                return addingPrimeConstraint(expanded, to: builders)
            }
            // CASE without OTHER desugars to a trap else-arm: no
            // matching arm means no successor, not an unconstrained
            // one.
            if case .trap = elseExpr.kind {
                let matched = try processConjuncts(
                    [condition] + flatten(thenExpr, operator: .and),
                    into: builders
                )
                // No true guard is an evaluation failure at that
                // state, with the trace leading there.
                let crashed = builders.map { builder in
                    var builder = builder
                    builder.guards.append(negated(condition))
                    builder.unchanged.formUnion(module.variables)
                    builder.primeConstraints.append(elseExpr)
                    return builder
                }
                return matched + crashed
            }
            if case .trap = thenExpr.kind {
                let matched = try processConjuncts(
                    [negated(condition)]
                        + flatten(elseExpr, operator: .and),
                    into: builders
                )
                let crashed = builders.map { builder in
                    var builder = builder
                    builder.guards.append(condition)
                    builder.unchanged.formUnion(module.variables)
                    builder.primeConstraints.append(thenExpr)
                    return builder
                }
                return matched + crashed
            }
            let thenBuilders = try processConjuncts(
                [condition] + flatten(thenExpr, operator: .and),
                into: builders
            )
            let elseBuilders = try processConjuncts(
                [negated(condition)] + flatten(elseExpr, operator: .and),
                into: builders
            )
            return thenBuilders + elseBuilders
        case .unchanged(let inner):
            if let names = try? unchangedNames(inner, line: conjunct.line) {
                return builders.map { builder in
                    var builder = builder
                    builder.unchanged.formUnion(names)
                    return builder
                }
            }
            // UNCHANGED e for a general e is e' = e, a relational
            // constraint the predicate solver filters successors by
            // (UNCHANGED 1 is vacuous; UNCHANGED Id(x) drops the
            // successors where x changed).
            return addingPrimeConstraint(expanded, to: builders)
        case .quantified(true, let binders, let body):
            // A universal conjunct with no primed variable is
            // a guard (VoteFor's `\A vt \in votes[a] : ...`,
            // whose domain reads state and cannot be
            // enumerated at lowering time). With primes over
            // a finite constant domain it is the conjunction
            // of its instances (\A i \in 1..2 : UNCHANGED x);
            // with primes over a state-reading domain it is
            // one relational constraint.
            if !containsPrime(expanded),
               !containsUnchanged(expanded) {
                return addingGuard(expanded, to: builders)
            }
            if binderDomainReadsNonConstant(binders)
                || binders.contains(where: { containsPrime($0.domain) }) {
                return addingPrimeConstraint(expanded, to: builders)
            }
            var result = builders
            for combination in try binderCombinations(
                binders, environment: Environment(constantValues),
                operators: definitionOperators(), depth: 0
            ) {
                let assignments = combination.map {
                    (name: $0.name, value: Expr(.literal($0.value), line: conjunct.line))
                }
                result = try processConjuncts(
                    try flatten(
                        substituting(body, assignments: assignments),
                        operator: .and
                    ),
                    into: result
                )
            }
            return result
        case .binary(.equal, let left, let right):
            if let assignment = primedAssignment(left: left, right: right) {
                return try addingAssignment(assignment, to: builders, line: conjunct.line)
            }
            if let assignment = primedAssignment(left: right, right: left) {
                return try addingAssignment(assignment, to: builders, line: conjunct.line)
            }
            if containsPrime(expanded) {
                return addingPrimeConstraint(expanded, to: builders)
            }
            return addingGuard(expanded, to: builders)
        case .literal(.bool(true)):
            return builders
        case .actionCompose(let left, let right):
            return try composeActionPaths(
                left: left, right: right, whole: expanded,
                into: builders, line: conjunct.line)
        case .actionDiamond, .actionBox(_, _, false):
            return addingPrimeConstraint(expanded, to: builders)
        default:
            if containsTemporal(expanded) {
                throw relationalError(conjunct)
            }
            if containsPrime(expanded) {
                return addingPrimeConstraint(expanded, to: builders)
            }
            return addingGuard(expanded, to: builders)
        }
    }

    /// `A \cdot B` as a Next conjunct: compose the two
    /// actions' paths. The left path's assignments are
    /// the intermediate state, substituted for the
    /// unprimed variable reads in the right path's
    /// guards, assignment right-hand sides, and prime
    /// constraints (primed reads are the final state and
    /// stay). A right UNCHANGED x becomes the assignment
    /// x' = (intermediate x). Shapes substitution cannot
    /// express -- a relational left action, a right read
    /// of a variable the left action does not assign, a
    /// definition mixing primes with unprimed reads --
    /// stay one prime constraint for the solver, whose
    /// composition case solves the two actions in turn.
    func composeActionPaths(
        left: Expr, right: Expr, whole: Expr,
        into builders: [PathBuilder], line: Int
    ) throws(TLAError) -> [PathBuilder] {
        func actionPaths(
            _ action: Expr
        ) throws(TLAError) -> [PathBuilder] {
            var result: [PathBuilder] = []
            for disjunct in try flatten(action, operator: .or) {
                result += try processConjuncts(
                    try flatten(disjunct, operator: .and),
                    into: [PathBuilder()])
            }
            return result
        }
        let leftPaths = try actionPaths(left)
        let rightPaths = try actionPaths(right)
        let operators = definitionOperators()
        guard leftPaths.allSatisfy({ $0.primeConstraints.isEmpty })
        else {
            return addingPrimeConstraint(whole, to: builders)
        }
        var result: [PathBuilder] = []
        for builder in builders {
            for leftPath in leftPaths {
                for rightPath in rightPaths {
                    guard let combined = try combinedPath(
                        builder: builder, left: leftPath,
                        right: rightPath, operators: operators,
                        line: line)
                    else {
                        return addingPrimeConstraint(whole, to: builders)
                    }
                    result.append(combined)
                }
            }
        }
        return result
    }

    /// Factors a repeated subexpression of a composed
    /// assignment into a LET binding, evaluated once
    /// (LET bindings memoise their first value):
    /// MCCRDT's Reduction substitutes the intermediate
    /// counter into Min's set-builder and into every
    /// entry of the result function, and without
    /// factoring Min and the intermediate EXCEPT are
    /// recomputed per entry per successor.
    private func factoringRepeatedSubexpressions(
        _ expression: Expr
    ) -> Expr {
        func normalized(_ expr: Expr) -> Expr {
            switch expr.kind {
            case .quantified(
                let isUniversal, let binders, let body):
                return Expr(
                    .quantified(
                        isUniversal: isUniversal,
                        binders: binders.map { binder in
                            TLABinder(
                                name: binder.name,
                                domain: normalized(binder.domain),
                                tupleNames: binder.tupleNames)
                        },
                        body: normalized(body)),
                    line: 0)
            case .functionConstructor(let binders, let body):
                return Expr(
                    .functionConstructor(
                        binders: binders.map { binder in
                            TLABinder(
                                name: binder.name,
                                domain: normalized(binder.domain),
                                tupleNames: binder.tupleNames)
                        },
                        body: normalized(body)),
                    line: 0)
            case .setBuilder(let element, let binders, let predicate):
                return Expr(
                    .setBuilder(
                        element: normalized(element),
                        binders: binders.map { binder in
                            TLABinder(
                                name: binder.name,
                                domain: normalized(binder.domain),
                                tupleNames: binder.tupleNames)
                        },
                        predicate: predicate.map(normalized)),
                    line: 0)
            case .choose(let binder, let body):
                return Expr(
                    .choose(
                        binder: TLABinder(
                            name: binder.name,
                            domain: normalized(binder.domain),
                            tupleNames: binder.tupleNames),
                        body: normalized(body)),
                    line: 0)
            case .letIn(let bindings, let body):
                return Expr(
                    .letIn(
                        bindings: bindings.map { binding in
                            var copy = TLALetBinding(
                                name: binding.name,
                                parameters: binding.parameters,
                                value: normalized(binding.value))
                            copy.operatorParameters =
                                binding.operatorParameters
                            return copy
                        },
                        body: normalized(body)),
                    line: 0)
            case .lambda(let parameters, let body):
                return Expr(
                    .lambda(
                        parameters: parameters,
                        body: normalized(body)),
                    line: 0)
            default:
                return Expr(
                    rebuildingExpression(expr) { normalized($0) }
                        .kind,
                    line: 0)
            }
        }
        func nodeCount(_ expr: Expr) -> Int {
            1 + expressionChildren(of: expr).reduce(0) {
                $0 + nodeCount($1)
            }
        }
        func binderNames(of expr: Expr) -> Set<String> {
            switch expr.kind {
            case .quantified(_, let binders, _),
                 .functionConstructor(let binders, _),
                 .setBuilder(_, let binders, _):
                return Set(binders.flatMap(\.boundNames))
            case .choose(let binder, _):
                return Set(binder.boundNames)
            case .letIn(let bindings, _):
                return Set(bindings.map(\.name))
                    .union(bindings.flatMap(\.parameters))
            case .lambda(let parameters, _):
                return Set(parameters)
            default:
                return []
            }
        }
        func eligible(_ expr: Expr) -> Bool {
            switch expr.kind {
            case .prime, .unchanged, .enabled, .always,
                 .eventually, .leadsTo, .actionBox,
                 .actionDiamond, .fairness, .trap, .lambda,
                 .subexpression, .subexpressionApply,
                 .actionCompose, .literal, .identifier:
                return false
            case .functionCall(let name, _):
                let plain = name.split(separator: "!").last
                    .map(String.init) ?? name
                if [
                    "PrintT", "Print", "TLCGet", "TLCSet",
                    "Assert", "RandomElement", "PickSuccessor",
                    "Trace",
                ].contains(plain) {
                    return false
                }
            default:
                break
            }
            return expressionChildren(of: expr).allSatisfy {
                eligible($0)
            }
        }
        var result = expression
        for round in 0..<3 {
            var occurrences: [Expr: [(expr: Expr, bound: Set<String>)]] = [:]
            func walk(_ expr: Expr, bound: Set<String>) {
                occurrences[normalized(expr), default: []]
                    .append((expr, bound))
                let inner = bound.union(binderNames(of: expr))
                for child in expressionChildren(of: expr) {
                    walk(child, bound: inner)
                }
            }
            walk(result, bound: [])
            let candidate = occurrences
                .filter { key, sites in
                    (sites.count >= 3 && nodeCount(key) >= 6
                        || sites.count >= 2
                            && key.kind.isFunctionCall)
                        && eligible(key)
                        && sites.allSatisfy { site in
                            site.bound.intersection(
                                namesAppearing(in: key)
                                    .subtracting(
                                        binderNames(of: key))
                            ).isEmpty
                        }
                }
                .max {
                    nodeCount($0.key) * $0.value.count
                        < nodeCount($1.key) * $1.value.count
                }
            guard let candidate else { break }
            let taken = namesAppearing(in: result)
            var fresh = "__cse\(round)"
            while taken.contains(fresh) { fresh += "_" }
            func replace(_ expr: Expr, bound: Set<String>) -> Expr {
                if normalized(expr) == candidate.key,
                   bound.intersection(
                       namesAppearing(in: candidate.key)
                           .subtracting(
                               binderNames(of: candidate.key))
                   ).isEmpty {
                    return Expr(
                        .identifier(fresh), line: expr.line)
                }
                switch expr.kind {
                case .quantified(
                    let isUniversal, let binders, let body):
                    return Expr(
                        .quantified(
                            isUniversal: isUniversal,
                            binders: binders.map { binder in
                                TLABinder(
                                    name: binder.name,
                                    domain: replace(
                                        binder.domain,
                                        bound: bound),
                                    tupleNames: binder.tupleNames)
                            },
                            body: replace(
                                body,
                                bound: bound.union(
                                    binders.flatMap(
                                        \.boundNames)))),
                        line: expr.line, column: expr.column)
                case .functionConstructor(let binders, let body):
                    return Expr(
                        .functionConstructor(
                            binders: binders.map { binder in
                                TLABinder(
                                    name: binder.name,
                                    domain: replace(
                                        binder.domain,
                                        bound: bound),
                                    tupleNames: binder.tupleNames)
                            },
                            body: replace(
                                body,
                                bound: bound.union(
                                    binders.flatMap(
                                        \.boundNames)))),
                        line: expr.line, column: expr.column)
                case .setBuilder(
                    let element, let binders, let predicate):
                    let inner = bound.union(
                        binders.flatMap(\.boundNames))
                    return Expr(
                        .setBuilder(
                            element: replace(element, bound: inner),
                            binders: binders.map { binder in
                                TLABinder(
                                    name: binder.name,
                                    domain: replace(
                                        binder.domain,
                                        bound: bound),
                                    tupleNames: binder.tupleNames)
                            },
                            predicate: predicate.map {
                                replace($0, bound: inner)
                            }),
                        line: expr.line, column: expr.column)
                case .choose(let binder, let body):
                    return Expr(
                        .choose(
                            binder: TLABinder(
                                name: binder.name,
                                domain: replace(
                                    binder.domain, bound: bound),
                                tupleNames: binder.tupleNames),
                            body: replace(
                                body,
                                bound: bound.union(
                                    binder.boundNames))),
                        line: expr.line, column: expr.column)
                case .letIn(let bindings, let body):
                    let names = bound.union(bindings.map(\.name))
                    return Expr(
                        .letIn(
                            bindings: bindings.map { binding in
                                var copy = TLALetBinding(
                                    name: binding.name,
                                    parameters: binding.parameters,
                                    value: replace(
                                        binding.value,
                                        bound: names.union(
                                            binding.parameters)))
                                copy.operatorParameters =
                                    binding.operatorParameters
                                return copy
                            },
                            body: replace(body, bound: names)),
                        line: expr.line, column: expr.column)
                case .lambda(let parameters, let body):
                    return Expr(
                        .lambda(
                            parameters: parameters,
                            body: replace(
                                body,
                                bound: bound.union(parameters))),
                        line: expr.line, column: expr.column)
                default:
                    return rebuildingExpression(expr) {
                        replace($0, bound: bound)
                    }
                }
            }
            result = Expr(
                .letIn(
                    bindings: [TLALetBinding(
                        name: fresh, parameters: [],
                        value: candidate.value[0].expr)],
                    body: replace(result, bound: [])),
                line: result.line, column: result.column)
        }
        return result
    }

    private func combinedPath(
        builder: PathBuilder, left: PathBuilder, right: PathBuilder,
        operators: OperatorTable, line: Int
    ) throws(TLAError) -> PathBuilder? {
        let rightReads = (right.guards
            + right.assignments.values
            + right.primeConstraints
        ).reduce(into: Set(right.unchanged)) {
            $0.formUnion(unprimedVariablesRead(
                in: $1, operators: operators,
                variables: module.variables))
        }
        let intermediateKnown = Set(left.assignments.keys)
            .union(left.unchanged)
        guard rightReads.isSubset(of: intermediateKnown) else {
            return nil
        }
        // The left assignments' free names (an action
        // parameter n in `executed' = [executed EXCEPT
        // ![n] = @ + 1]`) must not be captured by a
        // binder of the right action they are substituted
        // under (Reduction's `[n \in Node |-> ...]`):
        // rename such right binders first.
        let leftNames = left.assignments.values.reduce(
            into: Set<String>()
        ) { $0.formUnion(namesAppearing(in: $1)) }
        func substitute(_ expr: Expr) -> Expr? {
            var taken = leftNames.union(namesAppearing(in: expr))
            var counter = 0
            let renamed = alphaRenamingBinders(
                expr, avoiding: leftNames
            ) { binder in
                var candidate: String
                repeat {
                    counter += 1
                    candidate = "\(binder)__compose\(counter)"
                } while taken.contains(candidate)
                taken.insert(candidate)
                return candidate
            }
            return substitutingIntermediate(
                renamed, left: left, bound: [], visited: [],
                operators: operators)
        }
        var guards = builder.guards + left.guards
        for guardExpr in right.guards {
            guard let substituted = substitute(guardExpr) else {
                return nil
            }
            guards.append(substituted)
        }
        var primeConstraints = builder.primeConstraints
        for constraint in right.primeConstraints {
            guard let substituted = substitute(constraint) else {
                return nil
            }
            primeConstraints.append(substituted)
        }
        var combined = PathBuilder()
        combined.guards = guards
        combined.assignments = builder.assignments
        combined.unchanged = builder.unchanged
        combined.primeConstraints = primeConstraints
        var finalAssignments: [(name: String, value: Expr)] = []
        for (name, value) in right.assignments {
            guard let substituted = substitute(value) else {
                return nil
            }
            finalAssignments.append((
                name,
                factoringRepeatedSubexpressions(substituted)))
        }
        for name in right.unchanged.sorted() {
            if let intermediate = left.assignments[name] {
                finalAssignments.append((name, intermediate))
            } else {
                // Unchanged by both actions: unchanged
                // from the current state.
                combined.unchanged.insert(name)
            }
        }
        return try addingAssignment(
            finalAssignments, to: [combined], line: line).first
    }

    private func substitutedBinders(
        _ binders: [TLABinder], body: Expr, bound: Set<String>,
        visited: Set<String>,
        recurse: (Expr, Set<String>, Set<String>) -> Expr?
    ) -> ([TLABinder], Expr)? {
        var newBinders: [TLABinder] = []
        for binder in binders {
            guard let domain = recurse(binder.domain, bound, visited)
            else { return nil }
            newBinders.append(TLABinder(
                name: binder.name, domain: domain,
                tupleNames: binder.tupleNames))
        }
        guard let newBody = recurse(
            body, bound.union(binders.flatMap(\.boundNames)), visited)
        else { return nil }
        return (newBinders, newBody)
    }

    /// Replace unprimed state-variable reads with the
    /// left action's intermediate expressions, expanding
    /// definitions that read state unprimed (their bodies
    /// are where the reads are). Primed reads are the
    /// final state and are left alone, as are bound
    /// names. Returns nil for a shape substitution
    /// cannot express, which the caller routes to the
    /// solver as a whole-composition prime constraint.
    private func substitutingIntermediate(
        _ expr: Expr, left: PathBuilder, bound: Set<String>,
        visited: Set<String>, operators: OperatorTable
    ) -> Expr? {
        func recurse(
            _ child: Expr, bound: Set<String> = bound,
            visited: Set<String> = visited
        ) -> Expr? {
            substitutingIntermediate(
                child, left: left, bound: bound, visited: visited,
                operators: operators)
        }
        switch expr.kind {
        case .prime:
            return expr
        case .unchanged(let inner):
            // UNCHANGED e in the right action is
            // e' = e(intermediate), not UNCHANGED of the
            // substituted e.
            guard let substituted = recurse(inner) else { return nil }
            return Expr(
                .binary(
                    .equal,
                    Expr(.prime(inner), line: expr.line), substituted),
                line: expr.line, column: expr.column)
        case .identifier(let name):
            if bound.contains(name) { return expr }
            if variableNames.contains(name) {
                if let intermediate = left.assignments[name] {
                    return intermediate
                }
                return left.unchanged.contains(name) ? expr : nil
            }
            guard let definition = definitions[name],
                  definition.parameters.isEmpty else { return expr }
            let reads = unprimedVariablesRead(
                in: definition.body, operators: operators,
                variables: module.variables)
            guard !reads.isEmpty else { return expr }
            guard !containsPrime(definition.body),
                  !visited.contains(name) else { return nil }
            // Binders in the expanded body must not
            // capture the left assignments' free names
            // substituted under them.
            let leftNames = left.assignments.values.reduce(
                into: Set<String>()
            ) { $0.formUnion(namesAppearing(in: $1)) }
            var taken = leftNames.union(
                namesAppearing(in: definition.body))
            var counter = 0
            let renamed = alphaRenamingBinders(
                definition.body, avoiding: leftNames
            ) { binder in
                var candidate: String
                repeat {
                    counter += 1
                    candidate = "\(binder)__compose\(counter)"
                } while taken.contains(candidate)
                taken.insert(candidate)
                return candidate
            }
            return recurse(
                renamed, visited: visited.union([name]))
        case .functionCall(let name, let arguments):
            var substitutedArguments: [CallArgument] = []
            for argument in arguments {
                guard let substituted = recurse(argument.value)
                else { return nil }
                substitutedArguments.append(CallArgument(
                    label: argument.label, value: substituted))
            }
            let rebuilt = Expr(
                .functionCall(name: name, arguments: substitutedArguments),
                line: expr.line, column: expr.column)
            guard !bound.contains(name),
                  let definition = definitions[name],
                  definition.parameters.count == arguments.count
            else { return rebuilt }
            let reads = unprimedVariablesRead(
                in: definition.body, operators: operators,
                variables: module.variables
            ).subtracting(definition.parameters)
            guard !reads.isEmpty else { return rebuilt }
            guard !containsPrime(definition.body),
                  !visited.contains(name) else { return nil }
            let argumentNames = substitutedArguments.reduce(
                into: Set<String>()
            ) { $0.formUnion(namesAppearing(in: $1.value)) }
            // Also avoid capturing the left assignments'
            // free names, substituted into the expanded
            // body under its binders.
            let leftNames = left.assignments.values.reduce(
                into: Set<String>()
            ) { $0.formUnion(namesAppearing(in: $1)) }
            var taken = argumentNames.union(leftNames)
                .union(namesAppearing(in: definition.body))
            var counter = 0
            let renamed = alphaRenamingBinders(
                definition.body,
                avoiding: argumentNames.union(leftNames)
            ) { binder in
                var candidate: String
                repeat {
                    counter += 1
                    candidate = "\(binder)__compose\(counter)"
                } while taken.contains(candidate)
                taken.insert(candidate)
                return candidate
            }
            let expanded = substituting(
                renamed,
                assignments: zip(
                    definition.parameters, substitutedArguments
                ).map { parameter, argument in
                    (name: parameter, value: argument.value)
                })
            return recurse(
                expanded, visited: visited.union([name]))
        case .quantified(let isUniversal, let binders, let body):
            guard let (newBinders, newBody) = substitutedBinders(
                binders, body: body, bound: bound, visited: visited,
                recurse: recurse)
            else { return nil }
            return Expr(
                .quantified(
                    isUniversal: isUniversal, binders: newBinders,
                    body: newBody),
                line: expr.line, column: expr.column)
        case .functionConstructor(let binders, let body):
            guard let (newBinders, newBody) = substitutedBinders(
                binders, body: body, bound: bound, visited: visited,
                recurse: recurse)
            else { return nil }
            return Expr(
                .functionConstructor(
                    binders: newBinders, body: newBody),
                line: expr.line, column: expr.column)
        case .setBuilder(let element, let binders, let predicate):
            var inner = bound
            var newBinders: [TLABinder] = []
            for binder in binders {
                guard let domain = recurse(binder.domain, bound: inner)
                else { return nil }
                newBinders.append(TLABinder(
                    name: binder.name, domain: domain,
                    tupleNames: binder.tupleNames))
                inner.formUnion(binder.boundNames)
            }
            guard let newElement = recurse(element, bound: inner)
            else { return nil }
            var newPredicate: Expr?
            if let predicate {
                guard let substituted = recurse(predicate, bound: inner)
                else { return nil }
                newPredicate = substituted
            }
            return Expr(
                .setBuilder(
                    element: newElement, binders: newBinders,
                    predicate: newPredicate),
                line: expr.line, column: expr.column)
        case .choose(let binder, let body):
            guard let domain = recurse(binder.domain),
                  let newBody = recurse(
                    body, bound: bound.union(binder.boundNames))
            else { return nil }
            return Expr(
                .choose(
                    binder: TLABinder(
                        name: binder.name, domain: domain,
                        tupleNames: binder.tupleNames),
                    body: newBody),
                line: expr.line, column: expr.column)
        case .letIn(let bindings, let body):
            var names = bound
            var newBindings: [TLALetBinding] = []
            for binding in bindings {
                guard let value = recurse(
                    binding.value,
                    bound: names.union(binding.parameters))
                else { return nil }
                var copy = TLALetBinding(
                    name: binding.name,
                    parameters: binding.parameters, value: value)
                copy.operatorParameters = binding.operatorParameters
                newBindings.append(copy)
                names.insert(binding.name)
            }
            guard let newBody = recurse(body, bound: names) else {
                return nil
            }
            return Expr(
                .letIn(bindings: newBindings, body: newBody),
                line: expr.line, column: expr.column)
        case .lambda(let parameters, let body):
            guard let newBody = recurse(
                body, bound: bound.union(parameters)) else { return nil }
            return Expr(
                .lambda(parameters: parameters, body: newBody),
                line: expr.line, column: expr.column)
        default:
            var failed = false
            let rebuilt = rebuildingExpression(expr) { child in
                guard let substituted = recurse(child) else {
                    failed = true
                    return child
                }
                return substituted
            }
            return failed ? nil : rebuilt
        }
    }

    func relationalError(_ conjunct: Expr) -> TLAError {
        semanticError(
            "this Next conjunct is a temporal formula, so successors "
                + "cannot be constructed from it",
            line: conjunct.line
        )
    }

    func addingPrimeConstraint(
        _ constraint: Expr, to builders: [PathBuilder]
    ) -> [PathBuilder] {
        builders.map { builder in
            var builder = builder
            builder.primeConstraints.append(constraint)
            return builder
        }
    }

    /// The definition an identifier/call references, for
    /// the expansion walks below: a recursive definition
    /// (NanoBlockchain's BalanceAt/ValueOfSendBlock pair)
    /// is expanded once along a path, not once per
    /// recursive call -- the second expansion's body is
    /// the same, and exploring both branches of every
    /// recursive call is exponential in the depth cap.
    func referencedDefinitionName(of expression: Expr) -> String? {
        switch expression.kind {
        case .identifier(let name), .functionCall(let name, _):
            return definitions[name] != nil ? name : nil
        default:
            return nil
        }
    }

    /// Primed variables an expression mentions, expanding
    /// definitions. Primes inside ENABLED are bound there.
    func primedVariablesMentioned(
        in expression: Expr, depth: Int = 0,
        visitedDefinitions: Set<String> = []
    ) -> Set<String> {
        guard depth < 100 else { return [] }
        if case .enabled = expression.kind { return [] }
        if case .prime(let inner) = expression.kind,
           case .identifier(let name) = inner.kind,
           variableNames.contains(name) {
            return [name]
        }
        if case .unchanged(let inner) = expression.kind {
            // UNCHANGED e determines the variables e mentions
            // (e' = e), as far as successor construction cares.
            // A definition naming a tuple of variables
            // (`UNCHANGED user_vars`, SDP_Attack_Spec) expands
            // to its variables, as in determinedVariables.
            if let names = try? unchangedNames(
                inner, line: expression.line,
                column: expression.column) {
                return Set(names)
            }
            var calls: Set<String> = []
            var identifiers: Set<String> = []
            collectNames(in: inner, calls: &calls, identifiers: &identifiers)
            return identifiers.intersection(variableNames)
        }
        if case .actionCompose(_, let right) = expression.kind {
            // Only the right action's primes are the
            // final state; the left action's are the
            // intermediate state.
            return primedVariablesMentioned(
                in: right, depth: depth + 1,
                visitedDefinitions: visitedDefinitions)
        }
        if let name = referencedDefinitionName(of: expression),
           !visitedDefinitions.contains(name),
           let expanded = try? expanded(expression),
           expanded != expression {
            return primedVariablesMentioned(
                in: expanded, depth: depth + 1,
                visitedDefinitions: visitedDefinitions.union([name]))
        }
        if referencedDefinitionName(of: expression) == nil,
           let expanded = try? expanded(expression),
           expanded != expression {
            // A LET/label/subexpression expansion: no
            // definition name to mark visited.
            return primedVariablesMentioned(
                in: expanded, depth: depth + 1,
                visitedDefinitions: visitedDefinitions)
        }
        return children(of: expression).reduce(into: Set<String>()) {
            $0.formUnion(primedVariablesMentioned(
                in: $1, depth: depth + 1,
                visitedDefinitions: visitedDefinitions))
        }
    }

    /// Variables whose next value a relational predicate
    /// determines finitely: assigned by an equality, enumerated
    /// by a membership or subset constraint, UNCHANGED, or
    /// bounded on both sides along the conjunction spine.
    func determinedVariables(in constraints: [Expr]) -> Set<String> {
        var determined: Set<String> = []
        var lowerBounded: Set<String> = []
        var upperBounded: Set<String> = []

        func primeTarget(_ expr: Expr) -> String? {
            guard case .prime(let inner) = expr.kind,
                  case .identifier(let name) = inner.kind,
                  variableNames.contains(name) else { return nil }
            return name
        }
        func walk(
            _ expr: Expr, spine: Bool, depth: Int,
            visitedDefinitions: Set<String> = []
        ) {
            guard depth < 100 else { return }
            if case .enabled = expr.kind { return }
            let definitionName = referencedDefinitionName(of: expr)
            let expandedExpr: Expr
            var visited = visitedDefinitions
            if let definitionName,
               visitedDefinitions.contains(definitionName) {
                expandedExpr = expr
            } else {
                expandedExpr = (try? expanded(expr)) ?? expr
                if let definitionName {
                    visited.insert(definitionName)
                }
            }
            func recurse(_ child: Expr, spine: Bool) {
                walk(
                    child, spine: spine, depth: depth + 1,
                    visitedDefinitions: visited)
            }
            switch expandedExpr.kind {
            case .binary(.and, let left, let right):
                recurse(left, spine: spine)
                recurse(right, spine: spine)
            case .binary(.or, let left, let right):
                recurse(left, spine: false)
                recurse(right, spine: false)
            case .binary(.equal, let left, let right):
                if let name = primeTarget(left) { determined.insert(name) }
                if let name = primeTarget(right) { determined.insert(name) }
                if case .arrayLiteral(let elements) = left.kind {
                    for element in elements {
                        if let name = primeTarget(element) {
                            determined.insert(name)
                        }
                    }
                }
                if case .arrayLiteral(let elements) = right.kind {
                    for element in elements {
                        if let name = primeTarget(element) {
                            determined.insert(name)
                        }
                    }
                }
            case .binary(.membership, let left, _),
                 .binary(.subsetEq, let left, _):
                if let name = primeTarget(left) { determined.insert(name) }
            case .binary(let binaryOperator, let left, let right)
            where [.less, .lessOrEqual, .greater, .greaterOrEqual]
                .contains(binaryOperator):
                guard spine else { return }
                if let name = primeTarget(left) {
                    if binaryOperator == .greater
                        || binaryOperator == .greaterOrEqual {
                        lowerBounded.insert(name)
                    } else {
                        upperBounded.insert(name)
                    }
                }
                if let name = primeTarget(right) {
                    if binaryOperator == .less
                        || binaryOperator == .lessOrEqual {
                        lowerBounded.insert(name)
                    } else {
                        upperBounded.insert(name)
                    }
                }
            case .unchanged(let inner):
                if let names = try? unchangedNames(inner, line: expr.line, column: expr.column) {
                    determined.formUnion(names)
                } else {
                    var calls: Set<String> = []
                    var identifiers: Set<String> = []
                    collectNames(
                        in: inner, calls: &calls, identifiers: &identifiers)
                    determined.formUnion(
                        identifiers.intersection(variableNames))
                }
            case .quantified(_, _, let body):
                recurse(body, spine: false)
            case .conditional(_, let thenExpr, let elseExpr):
                recurse(thenExpr, spine: false)
                recurse(elseExpr, spine: false)
            case .actionDiamond(let body, _), .actionBox(let body, _, _):
                recurse(body, spine: spine)
            case .actionCompose(_, let right):
                // The final state's determined variables
                // are the right action's; the left
                // action determines the intermediate state.
                recurse(right, spine: spine)
            case .unary(.not, _):
                return
            default:
                for child in children(of: expandedExpr) {
                    recurse(child, spine: false)
                }
            }
        }
        for constraint in constraints {
            walk(constraint, spine: true, depth: 0)
        }
        return determined.union(lowerBounded.intersection(upperBounded))
    }

    /// A membership domain that is visibly infinite (`Nat`, `Int`,
    /// `STRING`, `Seq(S)`) is rejected at lowering time.
    func checkFiniteDomains(
        in constraints: [Expr], assigned: Set<String> = []
    ) throws(TLAError) {
        func walk(
            _ expr: Expr, depth: Int,
            visitedDefinitions: Set<String> = []
        ) throws(TLAError) {
            guard depth < 100 else { return }
            if case .enabled = expr.kind { return }
            let definitionName = referencedDefinitionName(of: expr)
            let expandedExpr: Expr
            var visited = visitedDefinitions
            if let definitionName,
               visitedDefinitions.contains(definitionName) {
                expandedExpr = expr
            } else {
                expandedExpr = (try? expanded(expr)) ?? expr
                if let definitionName {
                    visited.insert(definitionName)
                }
            }
            if case .binary(.membership, let left, let right)
                = expandedExpr.kind,
               case .prime(let inner) = left.kind,
               case .identifier(let name) = inner.kind,
               variableNames.contains(name),
               !assigned.contains(name) {
                if case .identifier(let setName) = right.kind,
                   ["Nat", "Int", "STRING"].contains(setName),
                   definitions[setName] == nil,
                   !module.constants.contains(setName) {
                    throw semanticError(
                        "cannot determine a finite domain for "
                            + "'\(name)': \(setName) is infinite; "
                            + "bound it with a finite set",
                        line: expr.line, column: expr.column
                    )
                }
                if case .functionCall(let setName, _) = right.kind,
                   setName == "Seq", definitions[setName] == nil {
                    throw semanticError(
                        "cannot determine a finite domain for "
                            + "'\(name)': Seq(S) is infinite; "
                            + "bound it with a finite set",
                        line: expr.line, column: expr.column
                    )
                }
            }
            for child in children(of: expandedExpr) {
                try walk(
                    child, depth: depth + 1,
                    visitedDefinitions: visited)
            }
        }
        for constraint in constraints {
            try walk(constraint, depth: 0)
        }
    }

    /// The variable a name denotes, expanding parameterless
    /// definitions (`V == x`, so `V'` assigns x).
    func resolveVariableName(_ name: String, depth: Int = 0) -> String? {
        if variableNames.contains(name) { return name }
        guard depth < 100,
              let definition = definitions[name],
              definition.parameters.isEmpty,
              case .identifier(let inner) = definition.body.kind
        else { return nil }
        return resolveVariableName(inner, depth: depth + 1)
    }

    func primedAssignment(
        left: Expr, right: Expr
    ) -> [(name: String, value: Expr)]? {
        guard case .prime(let primed) = left.kind,
              !containsPrime(right) else { return nil }
        if case .identifier(let name) = primed.kind,
           let variable = resolveVariableName(name) {
            return [(variable, right)]
        }
        if case .arrayLiteral(let primedElements) = primed.kind,
           case .arrayLiteral(let values) = right.kind,
           primedElements.count == values.count {
            var assignments: [(name: String, value: Expr)] = []
            for (element, value) in zip(primedElements, values) {
                guard case .identifier(let name) = element.kind,
                      let variable = resolveVariableName(name),
                      !containsPrime(value) else { return nil }
                assignments.append((variable, value))
            }
            return assignments
        }
        return nil
    }

    func addingAssignment(
        _ assignments: [(name: String, value: Expr)],
        to builders: [PathBuilder],
        line: Int
    ) throws(TLAError) -> [PathBuilder] {
        try builders.map { (builder) throws(TLAError) in
            var builder = builder
            for assignment in assignments {
                if let existing = builder.assignments[assignment.name],
                   existing != assignment.value {
                    // Assigning twice with different values is a
                    // filter, not an error: \A v \in {1, 2} :
                    // x' = v has no successor (deadlock in TLC).
                    builder.primeConstraints.append(Expr(
                        .binary(
                            .equal,
                            Expr(
                                .prime(Expr(
                                    .identifier(assignment.name),
                                    line: line)),
                                line: line),
                            assignment.value
                        ),
                        line: line
                    ))
                    continue
                }
                builder.assignments[assignment.name] = assignment.value
            }
            return builder
        }
    }

    func addingGuard(
        _ guardExpression: Expr, to builders: [PathBuilder]
    ) -> [PathBuilder] {
        builders.map { builder in
            var builder = builder
            builder.guards.append(guardExpression)
            return builder
        }
    }

    /// The variables an UNCHANGED operand lists, expanding
    /// definitions recursively (`UNCHANGED c` where
    /// `c == <<a, y>>` and `a == x`). Throws for a general
    /// expression, which the caller treats as `e' = e`.
    func unchangedNames(_ expression: Expr, line: Int, column: Int = 0) throws(TLAError) -> [String] {
        let expanded = try expanded(expression)
        switch expanded.kind {
        case .identifier(let name) where variableNames.contains(name):
            return [name]
        case .arrayLiteral(let elements):
            var names: [String] = []
            for element in elements {
                names += try unchangedNames(element, line: line)
            }
            return names
        default:
            throw semanticError("UNCHANGED must list variables", line: line)
        }
    }

    /// One disjunct of a fairness target: an action from Next
    /// with substitutions for some or all of its parameters
    /// (literals from an existential expansion, or identifiers
    /// naming the combined action's parameters under a
    /// `\A`-quantified fairness).
    struct FairnessDisjunct {
        var action: AnalyzedAction
        var substitutions: [(name: String, value: Expr)] = []
    }

    /// Expands a fairness target expression into its action
    /// disjuncts: a single action, a disjunction of actions
    /// (`SF_vars(Take(p) \/ Release(p))`), an existential over
    /// instances (`WF_vars(\E p \in Peers : Close(p))`, expanded
    /// over the binder domains), a definition naming such a
    /// disjunction (`WF_vars(System)`), or Next itself
    /// (`WF_vars(Next)`, every action in Next). Fairness on
    /// the expansion is fairness on the combined action,
    /// weaker than fairness on each disjunct or instance
    /// separately, which is what the spec says.
    func fairnessDisjuncts(
        _ expression: Expr, actions: [AnalyzedAction],
        visited: Set<String> = []
    ) throws(TLAError) -> [FairnessDisjunct] {
        switch expression.kind {
        case .binary(.or, let left, let right):
            return try fairnessDisjuncts(
                left, actions: actions, visited: visited)
                + fairnessDisjuncts(
                    right, actions: actions, visited: visited)
        case .quantified(false, let binders, let body):
            let inner = try fairnessDisjuncts(
                body, actions: actions, visited: visited)
            var earlier: [(
                name: String, domain: [Value], domainGuard: Expr?
            )] = []
            var combinations: [[(name: String, value: Expr)]] = [[]]
            for binder in binders {
                let domain = try binderDomain(
                    binder, earlier: earlier).domain
                earlier.append((binder.name, domain, nil))
                combinations = combinations.flatMap { combination in
                    domain.map {
                        combination + [(
                            name: binder.name,
                            value: Expr(
                                .literal($0), line: expression.line))]
                    }
                }
            }
            return combinations.flatMap { combination in
                inner.map { disjunct in
                    var expanded = disjunct
                    expanded.substitutions = disjunct.substitutions.map {
                        (name: $0.name, value: substituting(
                            $0.value, assignments: combination))
                    }
                    return expanded
                }
            }
        case .identifier(let name):
            if let action = actions.first(where: { $0.name == name }) {
                return [FairnessDisjunct(action: action)]
            }
            if name == nextName {
                return actions.map { FairnessDisjunct(action: $0) }
            }
            if let definition = definitions[name],
               definition.parameters.isEmpty,
               !visited.contains(name) {
                return try fairnessDisjuncts(
                    definition.body, actions: actions,
                    visited: visited.union([name]))
            }
            throw semanticError(
                "fairness names '\(name)', which is not "
                    + "an action in Next",
                line: expression.line)
        case .functionCall(let name, let arguments):
            guard let action = actions.first(
                where: { $0.name == name }) else {
                // A parameterized definition naming a
                // disjunction of actions (EWD998ChanID's
                // WF_vars(System(n)), System(n) ==
                // InitiateProbe(n) \/ PassToken(n)):
                // expand it and read the disjuncts.
                if let definition = definitions[name],
                   definition.parameters.count
                       == arguments.count,
                   definition.operatorParameters.isEmpty,
                   !visited.contains(name) {
                    let body = substituting(
                        definition.body,
                        assignments: zip(
                            definition.parameters, arguments
                        ).map {
                            (name: $0.0, value: $0.1.value)
                        })
                    return try fairnessDisjuncts(
                        body, actions: actions,
                        visited: visited.union([name]))
                }
                throw semanticError(
                    "fairness names '\(name)', which is not "
                        + "an action in Next",
                    line: expression.line)
            }
            guard arguments.count == action.parameters.count else {
                throw semanticError(
                    "fairness for '\(name)' takes "
                        + "\(arguments.count) argument(s) but the "
                        + "action takes \(action.parameters.count)",
                    line: expression.line)
            }
            for argument in arguments {
                switch argument.value.kind {
                case .identifier, .literal:
                    break
                default:
                    throw semanticError(
                        "fairness for a single argument instance "
                            + "('\(name)(...)') is not supported yet; "
                            + "quantify over the argument instead",
                        line: expression.line)
                }
            }
            return [FairnessDisjunct(
                action: action,
                substitutions: zip(action.parameters, arguments).map {
                    (name: $0.name, value: $1.value)
                })]
        default:
            throw semanticError(
                "fairness must name an action, as in WF_vars(Next)",
                line: expression.line)
        }
    }

    /// An action's paths with parameter substitutions applied.
    func substitutedPaths(
        _ disjunct: FairnessDisjunct
    ) -> [ActionPath] {
        disjunct.action.paths.map { path in
            var substituted = path
            substituted.guards = path.guards.map {
                substituting($0, assignments: disjunct.substitutions)
            }
            substituted.assignments = path.assignments.map {
                (name: $0.name, value: substituting(
                    $0.value, assignments: disjunct.substitutions))
            }
            substituted.bindings = path.bindings.map {
                (name: $0.name, value: substituting(
                    $0.value, assignments: disjunct.substitutions))
            }
            substituted.primeConstraints = path.primeConstraints.map {
                substituting($0, assignments: disjunct.substitutions)
            }
            return substituted
        }
    }

    mutating func applyFairness(
        to actions: inout [AnalyzedAction]
    ) throws(TLAError) {
        // Only entries not yet applied: Spec fairness is
        // applied before properties are classified, PROPERTY
        // fairness after, and re-applying the first batch
        // would duplicate formula fairness.
        let pending = Array(fairness.dropFirst(appliedFairnessCount))
        appliedFairnessCount = fairness.count
        for entry in pending {
            // Fairness over every variable naming Next
            // disjuncts attaches to actions (the combined
            // action below). A subset subscript (`WF_cat_box`,
            // `WF_op(...)`) or a general action formula (a
            // conjunction, an existential over one, an IF) is
            // formula fairness: enabled and taken are read
            // from the formula itself, as TLC reads them.
            let subscriptNames = try? validateSubscript(
                entry.subscriptExpression, line: entry.action.line)
            let fullSubscript = subscriptNames.map {
                Set($0) == variableNames
            } ?? false
            let disjuncts: [FairnessDisjunct]
            if fullSubscript,
               let found = try? fairnessDisjuncts(
                   entry.action, actions: actions),
               !found.isEmpty {
                disjuncts = found
            } else {
                try addFormulaFairness(entry)
                continue
            }
            guard let first = disjuncts.first else {
                throw semanticError(
                    "fairness ranges over no action",
                    line: entry.action.line)
            }
            // A single parameterless action takes the fairness
            // directly, as before.
            if disjuncts.count == 1, entry.binders.isEmpty,
               first.action.parameters.isEmpty,
               first.substitutions.isEmpty {
                for index in actions.indices
                where actions[index].name == first.action.name {
                    actions[index].fairness =
                        entry.isStrong ? .strong : .weak
                }
                continue
            }
            // The combined action: a synthetic action whose
            // paths are the disjuncts' paths, explored alongside
            // them (same successors, so the state graph is
            // unchanged; the fairness instance is enabled
            // exactly when a disjunct is, and taken exactly on
            // a disjunct's step).
            let combinedName: String
            let combinedParameters: [AnalyzedParameter]
            var combinedPaths: [ActionPath] = []
            if entry.binders.isEmpty {
                // Unquantified fairness is one instance over
                // every disjunct instance: expand parameters
                // the target did not substitute over their
                // domains, so the combined action is
                // parameterless. (Attaching fairness to a
                // parameterised action instead would be
                // per-instance fairness, stronger than
                // WF_vars(Next) or WF_vars(\E p : A(p)) says.)
                combinedName = disjuncts
                    .map(\.action.name)
                    .reduce(into: [String]()) {
                        if !$0.contains($1) { $0.append($1) }
                    }
                    .joined(separator: "\\/")
                combinedParameters = []
                for disjunct in disjuncts {
                    let substituted = Set(
                        disjunct.substitutions.map(\.name))
                    let remaining = disjunct.action.parameters
                        .filter { !substituted.contains($0.name) }
                    var combinations: [[(name: String, value: Expr)]]
                        = [[]]
                    for parameter in remaining {
                        combinations = combinations.flatMap {
                            combination in
                            parameter.domain.map {
                                combination + [(
                                    name: parameter.name,
                                    value: Expr(
                                        .literal($0),
                                        line: disjunct.action.line))]
                            }
                        }
                    }
                    for combination in combinations {
                        var expanded = disjunct
                        expanded.substitutions += combination
                        combinedPaths += substitutedPaths(expanded)
                    }
                }
            } else {
                // \A amount \in D : WF_vars(deposit(amount)):
                // per-instance fairness, so the combined action
                // keeps the first disjunct's parameters and the
                // binders must quantify over exactly their
                // domains.
                combinedName = disjuncts
                    .map(\.action.name)
                    .reduce(into: [String]()) {
                        if !$0.contains($1) { $0.append($1) }
                    }
                    .joined(separator: "\\/")
                combinedParameters = first.action.parameters
                guard entry.binders.count == combinedParameters.count
                else {
                    // acp's `\A i : WF_vars(\E j :
                    // parProgNB(i, j))`: the fairness formula
                    // binds the remaining argument itself, so
                    // it is formula fairness, read from the
                    // formula as TLC reads it.
                    try addFormulaFairness(entry)
                    continue
                }
                var earlier: [(
                    name: String, domain: [Value], domainGuard: Expr?
                )] = []
                for (binder, parameter) in zip(
                    entry.binders, combinedParameters
                ) {
                    let domain = try binderDomain(
                        binder, earlier: earlier).domain
                    earlier.append((binder.name, domain, nil))
                    guard Set(domain) == Set(parameter.domain) else {
                        throw semanticError(
                            "fairness for '\(combinedName)' ranges "
                                + "over a different domain than "
                                + "the action")
                    }
                }
                for disjunct in disjuncts {
                    guard disjunct.action.parameters.count
                            == combinedParameters.count else {
                        throw semanticError(
                            "fairness over a disjunction needs "
                                + "actions of the same arity "
                                + "('\(disjunct.action.name)' differs)")
                    }
                    // Rename this disjunct's parameters to the
                    // combined action's, so its paths read the
                    // combined bindings. A disjunct that already
                    // substitutes its parameters (the call
                    // arguments) keeps those substitutions,
                    // which name the binders.
                    var expanded = disjunct
                    if expanded.substitutions.isEmpty {
                        expanded.substitutions = zip(
                            disjunct.action.parameters,
                            combinedParameters
                        ).map {
                            (name: $0.name, value: Expr(
                                .identifier($1.name),
                                line: disjunct.action.line))
                        }
                    }
                    combinedPaths += substitutedPaths(expanded)
                }
            }
            // A synthetic combined action that differs from
            // the existing action of the same name (the
            // parameterless expansion of a parameterised
            // action) needs its own name, or attaching the
            // fairness would land on the per-instance action.
            // The same holds between synthetic actions: a
            // quantified conjunction of fairness
            // (MCLiveWriteThroughCache's
            // `\A p : /\ WF_vars(Rsp(p) \/ DoRd(p)) /\ ...`)
            // expands to one entry per instance, each
            // combining the same action names over a
            // different instance, and reusing the first
            // entry's action would drop the other
            // instances' fairness entirely. Only an
            // identical combined action (same parameters
            // and paths) is reused.
            if let index = actions.firstIndex(where: {
                $0.parameters == combinedParameters
                    && $0.paths == combinedPaths
                    && ($0.name == combinedName
                        || $0.name.hasPrefix(combinedName + " ("))
            }) {
                actions[index].fairness =
                    entry.isStrong ? .strong : .weak
                continue
            }
            var syntheticName = combinedName
            if let existing = actions.first(
                where: { $0.name == combinedName }),
               existing.parameters.count
                   != combinedParameters.count {
                syntheticName = combinedName + " (all instances)"
            }
            if actions.contains(where: { $0.name == syntheticName }) {
                var suffix = 2
                while actions.contains(where: {
                    $0.name == "\(syntheticName) (\(suffix))"
                }) {
                    suffix += 1
                }
                syntheticName = "\(syntheticName) (\(suffix))"
            }
            actions.append(AnalyzedAction(
                name: syntheticName,
                parameters: combinedParameters,
                paths: combinedPaths,
                line: first.action.line,
                fairness: entry.isStrong ? .strong : .weak))
        }
    }

    /// Expands definition references throughout an
    /// expression (for the refinement-fairness enabled
    /// form, where primed mapped expressions hide inside
    /// the abstract Next's disjunct definitions).
    /// Recursive definitions stay as calls. Nil when the
    /// expansion grows past a node budget, in which case
    /// the caller keeps the original form.
    func expandDefinitionsForFairness(
        _ expression: Expr, forceTopLevel: Bool = false
    ) -> Expr? {
        var budget = 200_000
        // Only definitions that (transitively) contain a
        // prime or UNCHANGED can hide a primed mapped
        // expression; expanding the rest (SuccessorsOf,
        // SeqToSet, Initiator) only bloats the enabled
        // formula the solver walks per state.
        func containsPrimeOrUnchanged(
            _ expr: Expr, visited: Set<String>
        ) -> Bool {
            switch expr.kind {
            case .prime, .unchanged:
                return true
            case .identifier(let name),
                 .functionCall(let name, _):
                if !visited.contains(name),
                   let definition = definitions[name],
                   containsPrimeOrUnchanged(
                       definition.body,
                       visited: visited.union([name])) {
                    return true
                }
                return expressionChildren(of: expr).contains {
                    containsPrimeOrUnchanged($0, visited: visited)
                }
            default:
                return expressionChildren(of: expr).contains {
                    containsPrimeOrUnchanged($0, visited: visited)
                }
            }
        }
        func expand(
            _ expr: Expr, bound: Set<String>,
            visited: Set<String>, topLevel: Bool = false
        ) -> Expr? {
            budget -= 1
            guard budget > 0 else { return nil }
            switch expr.kind {
            case .identifier(let name):
                guard !bound.contains(name),
                      !visited.contains(name),
                      let definition = definitions[name],
                      definition.parameters.isEmpty,
                      topLevel || containsPrimeOrUnchanged(
                          definition.body, visited: [name])
                else { return expr }
                return expand(
                    definition.body, bound: bound,
                    visited: visited.union([name]))
            case .functionCall(let name, let arguments):
                var expandedArguments: [CallArgument] = []
                for argument in arguments {
                    guard let expanded = expand(
                        argument.value, bound: bound,
                        visited: visited)
                    else { return nil }
                    expandedArguments.append(CallArgument(
                        label: argument.label, value: expanded))
                }
                guard !bound.contains(name),
                      !visited.contains(name),
                      let definition = definitions[name],
                      definition.parameters.count
                          == arguments.count,
                      definition.operatorParameters.isEmpty,
                      topLevel || containsPrimeOrUnchanged(
                          definition.body, visited: [name])
                else {
                    return Expr(
                        .functionCall(
                            name: name,
                            arguments: expandedArguments),
                        line: expr.line, column: expr.column)
                }
                let body = substituting(
                    definition.body,
                    assignments: zip(
                        definition.parameters, expandedArguments
                    ).map {
                        (name: $0.0, value: $0.1.value)
                    })
                return expand(
                    body, bound: bound,
                    visited: visited.union([name]))
            case .quantified(
                let isUniversal, let binders, let body):
                var newBinders: [TLABinder] = []
                for binder in binders {
                    guard let domain = expand(
                        binder.domain, bound: bound,
                        visited: visited)
                    else { return nil }
                    newBinders.append(TLABinder(
                        name: binder.name, domain: domain,
                        tupleNames: binder.tupleNames))
                }
                guard let newBody = expand(
                    body,
                    bound: bound.union(
                        binders.flatMap(\.boundNames)),
                    visited: visited)
                else { return nil }
                return Expr(
                    .quantified(
                        isUniversal: isUniversal,
                        binders: newBinders, body: newBody),
                    line: expr.line, column: expr.column)
            case .functionConstructor(let binders, let body):
                var newBinders: [TLABinder] = []
                for binder in binders {
                    guard let domain = expand(
                        binder.domain, bound: bound,
                        visited: visited)
                    else { return nil }
                    newBinders.append(TLABinder(
                        name: binder.name, domain: domain,
                        tupleNames: binder.tupleNames))
                }
                guard let newBody = expand(
                    body,
                    bound: bound.union(
                        binders.flatMap(\.boundNames)),
                    visited: visited)
                else { return nil }
                return Expr(
                    .functionConstructor(
                        binders: newBinders, body: newBody),
                    line: expr.line, column: expr.column)
            case .setBuilder(let element, let binders, let predicate):
                let inner = bound.union(
                    binders.flatMap(\.boundNames))
                var newBinders: [TLABinder] = []
                for binder in binders {
                    guard let domain = expand(
                        binder.domain, bound: bound,
                        visited: visited)
                    else { return nil }
                    newBinders.append(TLABinder(
                        name: binder.name, domain: domain,
                        tupleNames: binder.tupleNames))
                }
                guard let newElement = expand(
                    element, bound: inner, visited: visited)
                else { return nil }
                var newPredicate: Expr?
                if let predicate {
                    guard let expanded = expand(
                        predicate, bound: inner,
                        visited: visited)
                    else { return nil }
                    newPredicate = expanded
                }
                return Expr(
                    .setBuilder(
                        element: newElement, binders: newBinders,
                        predicate: newPredicate),
                    line: expr.line, column: expr.column)
            case .choose(let binder, let body):
                guard let domain = expand(
                    binder.domain, bound: bound, visited: visited),
                      let newBody = expand(
                        body,
                        bound: bound.union(binder.boundNames),
                        visited: visited)
                else { return nil }
                return Expr(
                    .choose(
                        binder: TLABinder(
                            name: binder.name, domain: domain,
                            tupleNames: binder.tupleNames),
                        body: newBody),
                    line: expr.line, column: expr.column)
            case .letIn(let bindings, let body):
                let names = bound.union(bindings.map(\.name))
                var newBindings: [TLALetBinding] = []
                for binding in bindings {
                    guard let value = expand(
                        binding.value,
                        bound: names.union(binding.parameters),
                        visited: visited)
                    else { return nil }
                    var copy = TLALetBinding(
                        name: binding.name,
                        parameters: binding.parameters,
                        value: value)
                    copy.operatorParameters =
                        binding.operatorParameters
                    newBindings.append(copy)
                }
                guard let newBody = expand(
                    body, bound: names, visited: visited)
                else { return nil }
                return Expr(
                    .letIn(bindings: newBindings, body: newBody),
                    line: expr.line, column: expr.column)
            case .lambda(let parameters, let body):
                guard let newBody = expand(
                    body, bound: bound.union(parameters),
                    visited: visited)
                else { return nil }
                return Expr(
                    .lambda(parameters: parameters, body: newBody),
                    line: expr.line, column: expr.column)
            default:
                var failed = false
                let rebuilt = rebuildingExpression(expr) { child in
                    guard let expanded = expand(
                        child, bound: bound, visited: visited)
                    else {
                        failed = true
                        return child
                    }
                    return expanded
                }
                return failed ? nil : rebuilt
            }
        }
        return expand(
            expression, bound: [], visited: [],
            topLevel: forceTopLevel)
    }

    /// Records one fairness entry as formula fairness: one
    /// instance per quantified binder combination, the action
    /// formula kept in primed form (enabled, via the solver)
    /// and step form (taken, via evaluation).
    mutating func addFormulaFairness(
        _ entry: (
            isStrong: Bool, action: Expr, binders: [TLABinder],
            subscriptExpression: Expr)
    ) throws(TLAError) {
        var earlier: [(
            name: String, domain: [Value], domainGuard: Expr?
        )] = []
        var combinations: [[(name: String, value: Value)]] = [[]]
        for binder in entry.binders {
            let domain = try binderDomain(binder, earlier: earlier).domain
            earlier.append((binder.name, domain, nil))
            combinations = combinations.flatMap { partial in
                domain.map { partial + [(name: binder.name, value: $0)] }
            }
        }
        let instances = combinations.map { combination in
            let assignments = combination.map {
                (name: $0.name,
                 value: Expr(.literal($0.value), line: entry.action.line))
            }
            let action = substituting(
                entry.action, assignments: assignments)
            let subscriptExpression = substituting(
                entry.subscriptExpression, assignments: assignments)
            var instance = FormulaFairness.Instance(
                arguments: combination.map(\.value),
                action: action,
                step: stepPredicate(action),
                subscriptExpression: subscriptExpression)
            // A refinement's abstract fairness (TestGraphs'
            // MCR!Spec, S <- SeqToSet(S)): the action's
            // primed mapped expressions `(SeqToSet(S))'`
            // are abstract next values. Solving them by
            // distributing the prime onto the concrete S'
            // asks for a finite domain for S' that the
            // abstract action does not determine; instead
            // each distinct mapped expression becomes a
            // fresh primed unknown, as TLC reads the
            // abstract action's enabledness over the
            // mapped state. Taken steps still read the
            // original action and subscript.
            if let expandedAction = expandDefinitionsForFairness(
                   action),
               let expandedSubscript =
                   expandDefinitionsForFairness(
                       subscriptExpression, forceTopLevel: true) {
                var mapped: [(expr: Expr, name: String)] = []
                let taken = namesAppearing(in: expandedAction)
                    .union(namesAppearing(in: expandedSubscript))
                    .union(variableNames)
                // Mapped identity ignores source position:
                // `(clock[Initiator])'` written at two
                // lines is one abstract value, not two
                // unknowns (EWD998's System fairness).
                func normalized(_ expr: Expr) -> Expr {
                    switch expr.kind {
                    case .quantified(
                        let isUniversal, let binders, let body):
                        return Expr(
                            .quantified(
                                isUniversal: isUniversal,
                                binders: binders.map { binder in
                                    TLABinder(
                                        name: binder.name,
                                        domain: normalized(
                                            binder.domain),
                                        tupleNames:
                                            binder.tupleNames)
                                },
                                body: normalized(body)),
                            line: 0)
                    case .functionConstructor(
                        let binders, let body):
                        return Expr(
                            .functionConstructor(
                                binders: binders.map { binder in
                                    TLABinder(
                                        name: binder.name,
                                        domain: normalized(
                                            binder.domain),
                                        tupleNames:
                                            binder.tupleNames)
                                },
                                body: normalized(body)),
                            line: 0)
                    case .setBuilder(
                        let element, let binders, let predicate):
                        return Expr(
                            .setBuilder(
                                element: normalized(element),
                                binders: binders.map { binder in
                                    TLABinder(
                                        name: binder.name,
                                        domain: normalized(
                                            binder.domain),
                                        tupleNames:
                                            binder.tupleNames)
                                },
                                predicate: predicate.map(
                                    normalized)),
                            line: 0)
                    case .choose(let binder, let body):
                        return Expr(
                            .choose(
                                binder: TLABinder(
                                    name: binder.name,
                                    domain: normalized(
                                        binder.domain),
                                    tupleNames: binder.tupleNames),
                                body: normalized(body)),
                            line: 0)
                    case .letIn(let bindings, let body):
                        return Expr(
                            .letIn(
                                bindings: bindings.map { binding in
                                    var copy = TLALetBinding(
                                        name: binding.name,
                                        parameters:
                                            binding.parameters,
                                        value: normalized(
                                            binding.value))
                                    copy.operatorParameters =
                                        binding.operatorParameters
                                    return copy
                                },
                                body: normalized(body)),
                            line: 0)
                    case .lambda(let parameters, let body):
                        return Expr(
                            .lambda(
                                parameters: parameters,
                                body: normalized(body)),
                            line: 0)
                    default:
                        return Expr(
                            rebuildingExpression(expr) {
                                normalized($0)
                            }.kind,
                            line: 0)
                    }
                }
                func freshName(for expr: Expr) -> String {
                    let key = normalized(expr)
                    if let existing = mapped.first(where: {
                        $0.expr == key
                    }) {
                        return existing.name
                    }
                    var candidate = "__mapped\(mapped.count)"
                    while taken.contains(candidate)
                        || mapped.contains(where: {
                            $0.name == candidate
                        }) {
                        candidate += "_"
                    }
                    mapped.append((key, candidate))
                    return candidate
                }
                func isMapped(_ expr: Expr, bound: Set<String>)
                    -> Bool
                {
                    if case .identifier(let name) = expr.kind {
                        return !variableNames.contains(name)
                            && !bound.contains(name)
                            && definitions[name] == nil
                            && !module.constants.contains(name)
                    }
                    return namesAppearing(in: expr)
                        .intersection(bound).isEmpty
                        && !namesAppearing(in: expr)
                            .intersection(variableNames).isEmpty
                }
                // Only a primed mapped expression in a
                // direct position -- an assignment or
                // membership side, a conjunct -- is an
                // abstract unknown. Nested inside a larger
                // expression (`vc |-> clock[n]'` in an
                // assignment's right-hand side) it reads
                // the concrete next state, and the solver's
                // prime distribution decides it.
                func transform(
                    _ expr: Expr, bound: Set<String>,
                    direct: Bool = false
                ) -> Expr {
                    switch expr.kind {
                    case .prime(let inner):
                        if direct, isMapped(inner, bound: bound) {
                            return Expr(
                                .prime(Expr(
                                    .identifier(
                                        freshName(for: inner)),
                                    line: expr.line)),
                                line: expr.line,
                                column: expr.column)
                        }
                        return expr
                    case .unchanged(let inner):
                        // UNCHANGED of a mapped expression
                        // (or tuple of them) assigns the
                        // abstract next value its current
                        // mapped value. The tuple may hide
                        // behind a definition (UNCHANGED vars,
                        // where vars is the mapped tuple).
                        var expandedInner = inner
                        if case .identifier(let name) = inner.kind,
                           !bound.contains(name),
                           let definition = definitions[name],
                           definition.parameters.isEmpty {
                            expandedInner = definition.body
                        } else if case .functionCall(
                            let name, let arguments) = inner.kind,
                            !bound.contains(name),
                            let definition = definitions[name],
                            definition.parameters.count
                                == arguments.count {
                            expandedInner = substituting(
                                definition.body,
                                assignments: zip(
                                    definition.parameters,
                                    arguments
                                ).map {
                                    (name: $0.0, value: $0.1.value)
                                })
                        }
                        let components: [Expr] =
                            if case .arrayLiteral(let elements)
                                = expandedInner.kind {
                                elements
                            } else if case .tupleLiteral(
                                let elements) = expandedInner.kind {
                                elements.map(\.value)
                            } else {
                                [expandedInner]
                            }
                        guard components.contains(where: {
                            isMapped($0, bound: bound)
                        }) else { return expr }
                        let conjuncts = components.map {
                            component -> Expr in
                            if isMapped(component, bound: bound) {
                                return Expr(
                                    .binary(
                                        .equal,
                                        Expr(
                                            .prime(Expr(
                                                .identifier(
                                                    freshName(
                                                        for:
                                                            component)),
                                                line: expr.line)),
                                            line: expr.line),
                                        component),
                                    line: expr.line)
                            }
                            return Expr(
                                .unchanged(component),
                                line: expr.line)
                        }
                        return conjuncts.dropFirst().reduce(
                            conjuncts[0]
                        ) {
                            Expr(
                                .binary(.and, $0, $1),
                                line: expr.line)
                        }
                    case .binary(let binaryOperator, let left, let right):
                        // Assignment/membership sides and
                        // boolean connectives keep their
                        // operands direct; other operators'
                        // operands are nested values.
                        let sideDirect = [
                            BinaryOperator.and, .or, .implies,
                            .iff, .equal, .notEqual, .membership,
                            .notMembership, .subsetEq, .less,
                            .lessOrEqual,
                            .greater, .greaterOrEqual,
                        ].contains(binaryOperator)
                        return Expr(
                            .binary(
                                binaryOperator,
                                transform(
                                    left, bound: bound,
                                    direct: sideDirect),
                                transform(
                                    right, bound: bound,
                                    direct: sideDirect)),
                            line: expr.line, column: expr.column)
                    case .unary(let unaryOperator, let inner):
                        return Expr(
                            .unary(
                                unaryOperator,
                                transform(
                                    inner, bound: bound,
                                    direct: unaryOperator == .not)),
                            line: expr.line, column: expr.column)
                    case .conditional(
                        let condition, let thenExpr, let elseExpr):
                        return Expr(
                            .conditional(
                                condition: transform(
                                    condition, bound: bound,
                                    direct: true),
                                then: transform(
                                    thenExpr, bound: bound,
                                    direct: direct),
                                else: transform(
                                    elseExpr, bound: bound,
                                    direct: direct)),
                            line: expr.line, column: expr.column)
                    case .quantified(
                        let isUniversal, let binders, let body):
                        return Expr(
                            .quantified(
                                isUniversal: isUniversal,
                                binders: binders.map { binder in
                                    TLABinder(
                                        name: binder.name,
                                        domain: transform(
                                            binder.domain,
                                            bound: bound),
                                        tupleNames:
                                            binder.tupleNames)
                                },
                                body: transform(
                                    body,
                                    bound: bound.union(
                                        binders.flatMap(
                                            \.boundNames)),
                                    direct: direct)),
                            line: expr.line, column: expr.column)
                    case .functionConstructor(
                        let binders, let body):
                        return Expr(
                            .functionConstructor(
                                binders: binders.map { binder in
                                    TLABinder(
                                        name: binder.name,
                                        domain: transform(
                                            binder.domain,
                                            bound: bound),
                                        tupleNames:
                                            binder.tupleNames)
                                },
                                body: transform(
                                    body,
                                    bound: bound.union(
                                        binders.flatMap(
                                            \.boundNames)))),
                            line: expr.line, column: expr.column)
                    case .setBuilder(
                        let element, let binders, let predicate):
                        let inner = bound.union(
                            binders.flatMap(\.boundNames))
                        return Expr(
                            .setBuilder(
                                element: transform(
                                    element, bound: inner),
                                binders: binders.map { binder in
                                    TLABinder(
                                        name: binder.name,
                                        domain: transform(
                                            binder.domain,
                                            bound: bound),
                                        tupleNames:
                                            binder.tupleNames)
                                },
                                predicate: predicate.map {
                                    transform($0, bound: inner)
                                }),
                            line: expr.line, column: expr.column)
                    case .choose(let binder, let body):
                        return Expr(
                            .choose(
                                binder: TLABinder(
                                    name: binder.name,
                                    domain: transform(
                                        binder.domain, bound: bound),
                                    tupleNames: binder.tupleNames),
                                body: transform(
                                    body,
                                    bound: bound.union(
                                        binder.boundNames))),
                            line: expr.line, column: expr.column)
                    case .letIn(let bindings, let body):
                        let names = bound.union(
                            bindings.map(\.name))
                        return Expr(
                            .letIn(
                                bindings: bindings.map { binding in
                                    var copy = TLALetBinding(
                                        name: binding.name,
                                        parameters:
                                            binding.parameters,
                                        value: transform(
                                            binding.value,
                                            bound: names.union(
                                                binding
                                                    .parameters)))
                                    copy.operatorParameters =
                                        binding.operatorParameters
                                    return copy
                                },
                                body: transform(body, bound: names)),
                            line: expr.line, column: expr.column)
                    case .lambda(let parameters, let body):
                        return Expr(
                            .lambda(
                                parameters: parameters,
                                body: transform(
                                    body,
                                    bound: bound.union(parameters))),
                            line: expr.line, column: expr.column)
                    default:
                        return rebuildingExpression(expr) {
                            transform($0, bound: bound)
                        }
                    }
                }
                let enabledAction = transform(
                    expandedAction, bound: [], direct: true)
                // The subscript's mapped components become
                // the same fresh names; plain variables
                // stay themselves.
                func subscriptForm(_ expr: Expr) -> Expr {
                    switch expr.kind {
                    case .arrayLiteral(let elements):
                        return Expr(
                            .arrayLiteral(elements.map {
                                isMapped($0, bound: [])
                                    ? Expr(
                                        .identifier(
                                            freshName(for: $0)),
                                        line: $0.line)
                                    : $0
                            }),
                            line: expr.line, column: expr.column)
                    case .tupleLiteral(let elements):
                        return Expr(
                            .tupleLiteral(elements.map {
                                CallArgument(
                                    label: $0.label,
                                    value: isMapped(
                                        $0.value, bound: [])
                                        ? Expr(
                                            .identifier(
                                                freshName(
                                                    for: $0.value)),
                                            line: $0.value.line)
                                        : $0.value)
                            }),
                            line: expr.line, column: expr.column)
                    default:
                        return isMapped(expr, bound: [])
                            ? Expr(
                                .identifier(freshName(for: expr)),
                                line: expr.line)
                            : expr
                    }
                }
                let enabledSubscript = subscriptForm(
                    expandedSubscript)
                if !mapped.isEmpty {
                    instance.enabledAction = enabledAction
                    instance.enabledSubscript = enabledSubscript
                    instance.mappedNames = mapped.map(\.name)
                }
            }
            return instance
        }
        let name: String = switch entry.action.kind {
        case .identifier(let name), .functionCall(let name, _):
            name
        default:
            "fairness"
        }
        formulaFairness.append(FormulaFairness(
            name: name,
            fairness: entry.isStrong ? .strong : .weak,
            instances: instances))
    }

    // MARK: Properties, invariants, inference

    enum ClassifiedProperty {
        case temporal(
            kind: TemporalKind, predicate: Expr, target: Expr?,
            initial: Expr? = nil,
            stepAction: Expr? = nil, stepSubscript: Expr? = nil,
            stepRestricts: Bool = false)
        case actionProperty(predicate: Expr)
        case invariant(predicate: Expr, initialOnly: Bool)
        case fairness(
            isStrong: Bool, action: Expr, binders: [TLABinder],
            subscriptExpression: Expr)
    }

    func classifyProperty(
        name: String, body: Expr
    ) throws(TLAError) -> ClassifiedProperty {
        let expanded = try expanded(body)
        switch expanded.kind {
        case .eventually(let inner):
            if case .always(let predicate) = inner.kind {
                return .temporal(
                    kind: .eventuallyAlways, predicate: predicate, target: nil
                )
            }
            if case .actionDiamond(let action, let subscriptExpression)
                = inner.kind {
                // `<><<A>>_e`: an A-step eventually occurs.
                return .temporal(
                    kind: .eventually,
                    predicate: Expr(.literal(.bool(true)), line: body.line),
                    target: nil,
                    stepAction: action, stepSubscript: subscriptExpression)
            }
            return .temporal(kind: .eventually, predicate: inner, target: nil)
        case .always(let inner):
            if case .eventually(let predicate) = inner.kind {
                if case .actionDiamond(let action, let subscriptExpression)
                    = predicate.kind {
                    // `[]<><<A>>_e` (the hour clock's
                    // AlwaysTick): A-steps recur forever.
                    return .temporal(
                        kind: .alwaysEventually,
                        predicate: Expr(
                            .literal(.bool(true)), line: body.line),
                        target: nil,
                        stepAction: action,
                        stepSubscript: subscriptExpression)
                }
                return .temporal(
                    kind: .alwaysEventually, predicate: predicate, target: nil
                )
            }
            if case .binary(.implies, let antecedent, let consequent)
                = inner.kind,
               case .always(let target) = consequent.kind,
               !containsTemporal(antecedent),
               !containsTemporal(target),
               !containsPrime(antecedent), !containsPrime(target) {
                // `[](P => []Q)` (Quiescence): once P holds,
                // Q holds forever after.
                return .temporal(
                    kind: .alwaysImpliesAlways,
                    predicate: antecedent, target: target)
            }
            return .invariant(predicate: inner, initialOnly: false)
        case .leadsTo(let predicate, let target):
            return .temporal(
                kind: .leadsTo, predicate: predicate, target: target
            )
        case .binary(.implies, let antecedent, let consequent)
        where !containsTemporal(antecedent)
            && !containsPrime(antecedent)
            && isAlwaysStatePredicate(consequent):
            // `P => []Q` (nbacg's AbortValidityLtl): P is
            // read in the initial state only, and then Q
            // must hold in every state. Reuses the
            // alwaysImpliesAlways check with a TRUE
            // predicate (every state is a P state once the
            // initial gate passes); not `[](P => []Q)`,
            // where P may first hold mid-behavior.
            guard case .always(let target) = consequent.kind else {
                throw semanticError(
                    "PROPERTY '\(name)' is not a temporal formula",
                    line: body.line)
            }
            return .temporal(
                kind: .alwaysImpliesAlways,
                predicate: Expr(
                    .literal(.bool(true)), line: body.line),
                target: target, initial: antecedent)
        case .binary(.implies, let antecedent, let consequent)
        where isAlwaysStatePredicate(antecedent)
            && isEventuallyStatePredicate(consequent):
            // `([]P) => <>Q` (nbacg's TerminationLtl) is
            // <>(~P \/ Q): either P fails somewhere or Q
            // is reached.
            guard case .always(let predicate) = antecedent.kind,
                  case .eventually(let target) = consequent.kind
            else {
                throw semanticError(
                    "PROPERTY '\(name)' is not a temporal formula",
                    line: body.line)
            }
            return .temporal(
                kind: .eventually,
                predicate: Expr(
                    .binary(
                        .or,
                        Expr(.unary(.not, predicate), line: body.line),
                        target),
                    line: body.line),
                target: nil)
        case .binary(.or, let left, let right)
        where containsTemporal(left) || containsTemporal(right):
            // A disjunction of always-eventually forms.
            // `[]<>P \/ []<><<A>>_e` is the expansion of
            // weak fairness (MCLiveWriteThroughCache): the
            // violation is a fair cycle in the ¬P states
            // that takes no A-step. `[]<>P \/ []<>Q` is
            // []<>(P \/ Q), and `<>P \/ <>Q` is <>(P \/ Q).
            if let classified = try classifyDisjunction(
                name: name, left: left, right: right, line: body.line) {
                return classified
            }
            throw semanticError(
                "PROPERTY '\(name)' is not a temporal formula this "
                    + "checker supports (<>P, []<>P, <>[]P, P ~> Q, "
                    + "P => <>Q, [][A]_vars, fairness)",
                line: body.line
            )
        case .binary(.implies, let antecedent, let consequent)
        where !containsTemporal(antecedent)
            && !containsPrime(antecedent):
            // `P => <>Q` (Chang-Roberts' Liveness): P is read
            // in the initial state only; the consequent is an
            // ordinary temporal property. This is not
            // `P ~> Q` and not `<>(~P \/ Q)`.
            let classified = try classifyProperty(
                name: name, body: consequent)
            guard case .temporal(
                let kind, let predicate, let target, let initial,
                let stepAction, let stepSubscript,
                let stepRestricts) = classified,
                  initial == nil
            else {
                throw semanticError(
                    "PROPERTY '\(name)' is not a temporal formula this "
                        + "checker supports (<>P, []<>P, <>[]P, P ~> Q, "
                        + "P => <>Q, [][A]_vars, fairness)",
                    line: body.line
                )
            }
            return .temporal(
                kind: kind, predicate: predicate, target: target,
                initial: antecedent,
                stepAction: stepAction, stepSubscript: stepSubscript,
                stepRestricts: stepRestricts)
        case .actionBox(let action, let subscriptExpression, true):
            // `[][A]_e`: the step either satisfies A or leaves
            // e unchanged. Over every variable the unchanged
            // case is stuttering, which the action property
            // check already exempts; over a subset or a
            // general expression it must be spelled out.
            let names = try? validateSubscript(
                subscriptExpression, line: body.line)
            if let names, Set(names) == variableNames {
                return .actionProperty(predicate: action)
            }
            let unchanged = Expr(
                .binary(
                    .equal,
                    Expr(.prime(subscriptExpression), line: body.line),
                    subscriptExpression),
                line: body.line)
            return .actionProperty(predicate: Expr(
                .binary(.or, action, unchanged), line: body.line))
        case .fairness(let isStrong, let subscriptExpression, let action):
            return .fairness(
                isStrong: isStrong,
                action: action, binders: [],
                subscriptExpression: subscriptExpression
            )
        case .quantified(true, let binders, let inner):
            if case .fairness(let isStrong, let subscriptExpression, let action)
                = inner.kind {
                return .fairness(
                    isStrong: isStrong,
                    action: action,
                    binders: binders,
                    subscriptExpression: subscriptExpression
                )
            }
            throw semanticError(
                "PROPERTY '\(name)' is not a temporal formula this "
                    + "checker supports (<>P, []<>P, <>[]P, P ~> Q, "
                    + "[][A]_vars, fairness)",
                line: body.line
            )
        default:
            if containsPrime(expanded) {
                // A step predicate named as a PROPERTY: [][P]_vars
                // without the box, as our generator emits for
                // @always under a PROPERTY comment hint.
                return .actionProperty(predicate: expanded)
            }
            if containsTemporal(expanded) {
                throw semanticError(
                    "PROPERTY '\(name)' is not a temporal formula this "
                        + "checker supports (<>P, []<>P, <>[]P, P ~> Q, "
                        + "[][A]_vars, fairness)",
                    line: body.line
                )
            }
            // A state-level PROPERTY is checked only in the
            // initial state in TLC (it warns and suggests []P or
            // INVARIANT for every state).
            return .invariant(predicate: expanded, initialOnly: true)
        }
    }

    /// `[]Q` over a state predicate (no temporal operator
    /// or prime inside Q).
    func isAlwaysStatePredicate(_ expression: Expr) -> Bool {
        guard case .always(let inner) = expression.kind else {
            return false
        }
        return !containsTemporal(inner) && !containsPrime(inner)
    }

    /// `<>Q` over a state predicate.
    func isEventuallyStatePredicate(_ expression: Expr) -> Bool {
        guard case .eventually(let inner) = expression.kind else {
            return false
        }
        return !containsTemporal(inner) && !containsPrime(inner)
    }

    /// The always-eventually disjunction shapes, or nil
    /// when neither side has a supported form. Each side
    /// is expanded first, so a definition naming one side
    /// classifies like its body.
    func classifyDisjunction(
        name: String, left: Expr, right: Expr, line: Int
    ) throws(TLAError) -> ClassifiedProperty? {
        enum Side {
            case predicate(Expr)
            case step(action: Expr, subscriptExpression: Expr)
            case eventually(Expr)
        }
        func side(_ expression: Expr) throws(TLAError) -> Side? {
            let expanded = try expanded(expression)
            if case .always(let inner) = expanded.kind,
               case .eventually(let predicate) = inner.kind {
                if case .actionDiamond(
                    let action, let subscriptExpression)
                    = predicate.kind {
                    return .step(
                        action: action,
                        subscriptExpression: subscriptExpression)
                }
                guard !containsTemporal(predicate),
                      !containsPrime(predicate) else { return nil }
                return .predicate(predicate)
            }
            if case .eventually(let predicate) = expanded.kind,
               !containsTemporal(predicate),
               !containsPrime(predicate) {
                return .eventually(predicate)
            }
            return nil
        }
        guard let leftSide = try side(left),
              let rightSide = try side(right) else { return nil }
        switch (leftSide, rightSide) {
        case (.predicate(let predicate),
              .step(let action, let subscriptExpression)),
             (.step(let action, let subscriptExpression),
              .predicate(let predicate)):
            return .temporal(
                kind: .alwaysEventually, predicate: predicate,
                target: nil, stepAction: action,
                stepSubscript: subscriptExpression,
                stepRestricts: true)
        case (.predicate(let first), .predicate(let second)):
            return .temporal(
                kind: .alwaysEventually,
                predicate: Expr(
                    .binary(.or, first, second), line: line),
                target: nil)
        case (.eventually(let first), .eventually(let second)):
            return .temporal(
                kind: .eventually,
                predicate: Expr(
                    .binary(.or, first, second), line: line),
                target: nil)
        default:
            return nil
        }
    }

    /// Whether a parameterless definition is a closed
    /// constant (RingOfNodes, Initiator, nat2node):
    /// step-predicate rewriting keeps the name instead
    /// of inlining the body, so evaluation memoises it
    /// in its OperatorBox instead of re-running its
    /// CHOOSE on every edge.
    func isClosedConstantDefinition(_ name: String) -> Bool {
        guard let definition = definitions[name],
              definition.parameters.isEmpty,
              definition.operatorParameters.isEmpty
        else { return false }
        return isClosedConstantExpression(
            definition.body, bound: [],
            operators: definitionOperators(),
            constantNames: Set(constantValues.keys),
            variables: Array(variableNames),
            visited: [name])
    }

    /// A step predicate as the checker reads it: plain names are the
    /// after state, `before.<variable>` is the before state. TLA+
    /// spells the after state primed and the before state plain.
    func stepPredicate(_ expression: Expr, bound: Set<String> = []) -> Expr {
        switch expression.kind {
        case .prime(let inner):
            if case .identifier(let name) = inner.kind,
               variableNames.contains(name), !bound.contains(name) {
                return Expr(.identifier(name), line: expression.line, column: expression.column)
            }
            // A primed expression reads the after state: plain
            // variables stay plain there (the checker's plain
            // names), unlike the unprimed reading. TLCGet("level")'
            // is left primed for the evaluator.
            if case .functionCall(let name, _) = inner.kind,
               name == "TLCGet" {
                return expression
            }
            return afterPredicate(inner, bound: bound)
        case .identifier(let name)
        where variableNames.contains(name) && !bound.contains(name):
            return Expr(.identifier("before.\(name)"), line: expression.line, column: expression.column)
        case .identifier(let name)
        where definitions[name] != nil && !bound.contains(name)
            && !variableNames.contains(name):
            // A parameterless definition reference in a step
            // predicate (the abstract Next of a refinement
            // property, `Mapping!ANext`) must expand so its
            // primes and plain variables are rewritten; left
            // as a name, its body would evaluate with primes
            // intact and crash. The bound set guards recursion.
            if let definition = definitions[name],
               definition.parameters.isEmpty,
               !isClosedConstantDefinition(name) {
                return stepPredicate(
                    definition.body, bound: bound.union([name]))
            }
            return expression
        case .quantified(let isUniversal, let binders, let body):
            return Expr(.quantified(
                isUniversal: isUniversal,
                binders: binders.map {
                    TLABinder(
                        name: $0.name,
                        domain: stepPredicate($0.domain, bound: bound)
                    )
                },
                body: stepPredicate(body, bound: bound.union(binders.map(\.name)))
            ), line: expression.line, column: expression.column)
        case .setBuilder(let element, let binders, let predicate):
            let inner = bound.union(binders.map(\.name))
            return Expr(.setBuilder(
                element: stepPredicate(element, bound: inner),
                binders: binders.map {
                    TLABinder(
                        name: $0.name,
                        domain: stepPredicate($0.domain, bound: bound)
                    )
                },
                predicate: predicate.map { stepPredicate($0, bound: inner) }
            ), line: expression.line, column: expression.column)
        case .functionConstructor(let binders, let body):
            return Expr(.functionConstructor(
                binders: binders.map {
                    TLABinder(
                        name: $0.name,
                        domain: stepPredicate($0.domain, bound: bound)
                    )
                },
                body: stepPredicate(body, bound: bound.union(binders.map(\.name)))
            ), line: expression.line, column: expression.column)
        case .choose(let binder, let body):
            return Expr(.choose(
                binder: TLABinder(
                    name: binder.name,
                    domain: stepPredicate(binder.domain, bound: bound)
                ),
                body: stepPredicate(body, bound: bound.union([binder.name]))
            ), line: expression.line, column: expression.column)
        case .letIn(let bindings, let body):
            let names = bound.union(bindings.map(\.name))
            return Expr(.letIn(
                bindings: bindings.map {
                    TLALetBinding(
                        name: $0.name, parameters: $0.parameters,
                        value: stepPredicate(
                            $0.value, bound: names.union($0.parameters)
                        )
                    )
                },
                body: stepPredicate(body, bound: names)
            ), line: expression.line, column: expression.column)
        case .unchanged(let inner):
            // UNCHANGED e in a step predicate is e' = e.
            return Expr(.binary(
                .equal,
                stepPredicate(
                    Expr(.prime(inner), line: expression.line),
                    bound: bound),
                stepPredicate(inner, bound: bound)
            ), line: expression.line, column: expression.column)
        case .enabled(let inner):
            // Inside ENABLED, plain variables read the before
            // state and primes are the existential's own.
            return Expr(
                .enabled(plainToBefore(inner, bound: bound)),
                line: expression.line, column: expression.column
            )
        case .actionDiamond(let body, let subscriptExpression):
            // `<<A>>_e` in a step predicate
            // (EWD998ChanTrace's TraceNextConstraint, via
            // IsInitiateToken and kin) is A with e changed.
            return Expr(.binary(
                .and,
                stepPredicate(body, bound: bound),
                Expr(.binary(
                    .notEqual,
                    stepPredicate(
                        Expr(
                            .prime(subscriptExpression),
                            line: expression.line),
                        bound: bound),
                    stepPredicate(
                        subscriptExpression, bound: bound)),
                    line: expression.line)
            ), line: expression.line, column: expression.column)
        case .actionBox(let body, let subscriptExpression, _):
            // `[A]_e` in a step predicate is A or e unchanged.
            return Expr(.binary(
                .or,
                stepPredicate(body, bound: bound),
                Expr(.binary(
                    .equal,
                    stepPredicate(
                        Expr(
                            .prime(subscriptExpression),
                            line: expression.line),
                        bound: bound),
                    stepPredicate(
                        subscriptExpression, bound: bound)),
                    line: expression.line)
            ), line: expression.line, column: expression.column)
        case .binary(let binaryOperator, let left, let right):
            return Expr(.binary(
                binaryOperator,
                stepPredicate(left, bound: bound),
                stepPredicate(right, bound: bound)
            ), line: expression.line, column: expression.column)
        case .unary(let unaryOperator, let inner):
            return Expr(
                .unary(unaryOperator, stepPredicate(inner, bound: bound)),
                line: expression.line, column: expression.column
            )
        case .conditional(let condition, let thenExpr, let elseExpr):
            return Expr(.conditional(
                condition: stepPredicate(condition, bound: bound),
                then: stepPredicate(thenExpr, bound: bound),
                else: stepPredicate(elseExpr, bound: bound)
            ), line: expression.line, column: expression.column)
        case .functionCall(let name, let arguments):
            // An operator that reads state must be expanded:
            // `total'` is not an operator, and plain `total`
            // would read the after state in the checker while
            // TLA+ reads the before state. A parameterized
            // action definition (`Trans("start", "done")` in
            // a refinement property) likewise: left as a call,
            // its body's primes would crash evaluation.
            // Arguments substitute raw, so a plain variable in
            // an argument reads the before state and a primed
            // parameter position reads the after state. The
            // bound set guards recursion.
            if let definition = definitions[name],
               definition.parameters.count == arguments.count,
               definition.operatorParameters.isEmpty,
               !bound.contains(name) {
                let assignments = zip(
                    definition.parameters, arguments.map(\.value)
                ).map { (name: $0.0, value: $0.1) }
                return stepPredicate(
                    substituting(
                        definition.body, assignments: assignments),
                    bound: bound.union([name]))
            }
            return Expr(.functionCall(
                name: name,
                arguments: arguments.map {
                    CallArgument(
                        label: $0.label,
                        value: stepPredicate($0.value, bound: bound)
                    )
                }
            ), line: expression.line, column: expression.column)
        case .tlaIndex(let base, let key):
            return Expr(.tlaIndex(
                base: stepPredicate(base, bound: bound),
                key: stepPredicate(key, bound: bound)
            ), line: expression.line, column: expression.column)
        case .except(let base, let updates):
            return Expr(.except(
                base: stepPredicate(base, bound: bound),
                updates: updates.map { update in
                    TLAExceptUpdate(
                        path: update.path.map { component in
                            switch component {
                            case .key(let key):
                                return .key(stepPredicate(key, bound: bound))
                            case .field:
                                return component
                            }
                        },
                        value: stepPredicate(update.value, bound: bound)
                    )
                }
            ), line: expression.line, column: expression.column)
        case .arrayLiteral(let elements):
            return Expr(
                .arrayLiteral(elements.map {
                    stepPredicate($0, bound: bound)
                }), line: expression.line, column: expression.column)
        case .setLiteral(let elements):
            return Expr(
                .setLiteral(elements.map {
                    stepPredicate($0, bound: bound)
                }), line: expression.line, column: expression.column)
        case .dictionaryLiteral(let entries):
            return Expr(
                .dictionaryLiteral(entries.map {
                    DictionaryLiteralEntry(
                        key: stepPredicate($0.key, bound: bound),
                        value: stepPredicate($0.value, bound: bound))
                }), line: expression.line, column: expression.column)
        case .member(let base, let name):
            return Expr(
                .member(
                    base: stepPredicate(base, bound: bound), name: name),
                line: expression.line, column: expression.column)
        case .index(let base, let key):
            return Expr(
                .index(
                    base: stepPredicate(base, bound: bound),
                    key: stepPredicate(key, bound: bound)),
                line: expression.line, column: expression.column)
        case .coalesce(let left, let right):
            return Expr(
                .coalesce(
                    stepPredicate(left, bound: bound),
                    stepPredicate(right, bound: bound)),
                line: expression.line, column: expression.column)
        case .unwrap(let inner):
            return Expr(
                .unwrap(stepPredicate(inner, bound: bound)),
                line: expression.line, column: expression.column)
        case .functionSet(let domain, let codomain):
            return Expr(
                .functionSet(
                    domain: stepPredicate(domain, bound: bound),
                    codomain: stepPredicate(codomain, bound: bound)),
                line: expression.line, column: expression.column)
        case .recordSet(let fields):
            return Expr(
                .recordSet(fields: fields.map {
                    TLARecordField(
                        name: $0.name,
                        domain: stepPredicate($0.domain, bound: bound))
                }), line: expression.line, column: expression.column)
        case .call(let base, let method, let arguments):
            return Expr(
                .call(
                    base: stepPredicate(base, bound: bound),
                    method: method,
                    arguments: arguments.map {
                        stepPredicate($0, bound: bound)
                    }), line: expression.line, column: expression.column)
        case .append(let base, let element):
            return Expr(
                .append(
                    base: stepPredicate(base, bound: bound),
                    element: stepPredicate(element, bound: bound)),
                line: expression.line, column: expression.column)
        case .tail(let base):
            return Expr(
                .tail(base: stepPredicate(base, bound: bound)),
                line: expression.line, column: expression.column)
        case .setInsert(let base, let element):
            return Expr(
                .setInsert(
                    base: stepPredicate(base, bound: bound),
                    element: stepPredicate(element, bound: bound)),
                line: expression.line, column: expression.column)
        case .setRemove(let base, let element):
            return Expr(
                .setRemove(
                    base: stepPredicate(base, bound: bound),
                    element: stepPredicate(element, bound: bound)),
                line: expression.line, column: expression.column)
        case .label(let name, let body):
            return Expr(
                .label(
                    name: name,
                    body: stepPredicate(body, bound: bound)),
                line: expression.line, column: expression.column)
        case .lambda(let parameters, let body):
            return Expr(
                .lambda(
                    parameters: parameters,
                    body: stepPredicate(
                        body, bound: bound.union(parameters))),
                line: expression.line, column: expression.column)
        default:
            return expression
        }
    }

    /// An expression read in the after state (under a prime):
    /// plain variables are the after state, which is what the
    /// checker's plain names already mean, so only nested primes
    /// and definition references need rewriting.
    func afterPredicate(_ expression: Expr, bound: Set<String>) -> Expr {
        switch expression.kind {
        case .prime(let inner):
            return afterPredicate(inner, bound: bound)
        case .identifier(let name)
        where definitions[name] != nil && !bound.contains(name)
            && !variableNames.contains(name):
            // A definition reference under a prime reads the
            // after state through its body. The name joins
            // the bound set so a recursive reference is
            // left as a name instead of expanding forever.
            if let definition = definitions[name],
               definition.parameters.isEmpty,
               !isClosedConstantDefinition(name) {
                return afterPredicate(
                    definition.body, bound: bound.union([name]))
            }
            return expression
        case .binary(let binaryOperator, let left, let right):
            return Expr(.binary(
                binaryOperator,
                afterPredicate(left, bound: bound),
                afterPredicate(right, bound: bound)
            ), line: expression.line, column: expression.column)
        case .unary(let unaryOperator, let inner):
            return Expr(.unary(
                unaryOperator, afterPredicate(inner, bound: bound)
            ), line: expression.line, column: expression.column)
        case .arrayLiteral(let elements):
            return Expr(
                .arrayLiteral(elements.map {
                    afterPredicate($0, bound: bound)
                }), line: expression.line, column: expression.column)
        case .setLiteral(let elements):
            return Expr(
                .setLiteral(elements.map {
                    afterPredicate($0, bound: bound)
                }), line: expression.line, column: expression.column)
        case .functionCall(let name, let arguments):
            return Expr(.functionCall(
                name: name,
                arguments: arguments.map {
                    CallArgument(
                        label: $0.label,
                        value: afterPredicate($0.value, bound: bound))
                }
            ), line: expression.line, column: expression.column)
        case .tlaIndex(let base, let key):
            return Expr(.tlaIndex(
                base: afterPredicate(base, bound: bound),
                key: afterPredicate(key, bound: bound)
            ), line: expression.line, column: expression.column)
        case .member(let base, let name):
            return Expr(
                .member(
                    base: afterPredicate(base, bound: bound), name: name),
                line: expression.line, column: expression.column)
        case .conditional(let condition, let thenExpr, let elseExpr):
            return Expr(.conditional(
                condition: afterPredicate(condition, bound: bound),
                then: afterPredicate(thenExpr, bound: bound),
                else: afterPredicate(elseExpr, bound: bound)
            ), line: expression.line, column: expression.column)
        default:
            return expression
        }
    }

    /// Plain state variables to `before.<variable>`, leaving
    /// primes (an ENABLED existential's) and bound names alone.
    func plainToBefore(_ expression: Expr, bound: Set<String>) -> Expr {
        switch expression.kind {
        case .identifier(let name)
        where variableNames.contains(name) && !bound.contains(name):
            return Expr(.identifier("before.\(name)"), line: expression.line, column: expression.column)
        case .quantified(let isUniversal, let binders, let body):
            return Expr(.quantified(
                isUniversal: isUniversal,
                binders: binders.map {
                    TLABinder(
                        name: $0.name,
                        domain: plainToBefore($0.domain, bound: bound)
                    )
                },
                body: plainToBefore(
                    body, bound: bound.union(binders.flatMap(\.boundNames))
                )
            ), line: expression.line, column: expression.column)
        case .prime, .unchanged:
            return expression
        default:
            // Rebuild through stepPredicate's shapes is overkill;
            // the common binary/unary/conditional/call forms are
            // rewritten by recursion on children via a fresh
            // stepPredicate-like walk in the cases below.
            switch expression.kind {
            case .binary(let binaryOperator, let left, let right):
                return Expr(.binary(
                    binaryOperator,
                    plainToBefore(left, bound: bound),
                    plainToBefore(right, bound: bound)
                ), line: expression.line, column: expression.column)
            case .unary(let unaryOperator, let inner):
                return Expr(
                    .unary(unaryOperator, plainToBefore(inner, bound: bound)),
                    line: expression.line, column: expression.column
                )
            case .conditional(let condition, let thenExpr, let elseExpr):
                return Expr(.conditional(
                    condition: plainToBefore(condition, bound: bound),
                    then: plainToBefore(thenExpr, bound: bound),
                    else: plainToBefore(elseExpr, bound: bound)
                ), line: expression.line, column: expression.column)
            case .functionCall(let name, let arguments):
                return Expr(.functionCall(
                    name: name,
                    arguments: arguments.map {
                        CallArgument(
                            label: $0.label,
                            value: plainToBefore($0.value, bound: bound)
                        )
                    }
                ), line: expression.line, column: expression.column)
            case .enabled(let inner):
                return Expr(
                    .enabled(plainToBefore(inner, bound: bound)),
                    line: expression.line, column: expression.column
                )
            case .tlaIndex(let base, let key):
                return Expr(.tlaIndex(
                    base: plainToBefore(base, bound: bound),
                    key: plainToBefore(key, bound: bound)
                ), line: expression.line, column: expression.column)
            case .arrayLiteral(let elements):
                return Expr(
                    .arrayLiteral(elements.map {
                        plainToBefore($0, bound: bound)
                    }),
                    line: expression.line, column: expression.column
                )
            case .setLiteral(let elements):
                return Expr(
                    .setLiteral(elements.map {
                        plainToBefore($0, bound: bound)
                    }),
                    line: expression.line, column: expression.column
                )
            default:
                return expression
            }
        }
    }

    func invariant(named name: String) throws(TLAError) -> AnalyzedInvariant {
        guard let definition = definitions[name] else {
            throw semanticError(
                ".cfg names '\(name)', which is not defined in the module"
            )
        }
        guard definition.parameters.isEmpty else {
            throw semanticError(
                "'\(name)' takes parameters and cannot be an invariant",
                line: definition.line
            )
        }
        guard !containsPrime(definition.body),
              !containsTemporal(definition.body) else {
            throw semanticError(
                "invariant '\(name)' mentions primed variables or "
                    + "temporal operators",
                line: definition.line
            )
        }
        // A constant FALSE invariant/constraint is a config
        // error in TLC, rejected before checking.
        if case .literal(.bool(false)) = definition.body.kind {
            throw semanticError(
                "The invariant \(name) cannot be a constant.",
                line: definition.line)
        }
        return AnalyzedInvariant(
            name: name, expression: definition.body, line: definition.line
        )
    }

    func inferChecks(
        initialStates: [[Value]],
        actions: [AnalyzedAction],
        addProperty: (String, Expr) throws(TLAError) -> Void,
        constraints: inout [String],
        actionConstraints: inout [String]
    ) throws(TLAError) -> (
        invariants: [AnalyzedInvariant],
        replacedOperators: [String: AnalyzedOperator]
    ) {
        var invariants: [AnalyzedInvariant] = []
        var replacedOperators: [String: AnalyzedOperator] = [:]
        let actionNames = Set(actions.map(\.name))
        let hinted = Dictionary(
            module.hints.map { ($0.name, $0.kind) },
            uniquingKeysWith: { first, _ in first }
        )
        // Names referenced by another definition are helpers or
        // predicates, not obligations of their own.
        var referenced: Set<String> = []
        for definition in module.definitions {
            var calls: Set<String> = []
            var identifiers: Set<String> = []
            collectNames(
                in: definition.body, calls: &calls, identifiers: &identifiers
            )
            referenced.formUnion(calls.union(identifiers).subtracting([definition.name]))
        }
        // A definition used only by an ASSUME is not an invariant
        // obligation: re-evaluating it in a state (level 1, a
        // one-state trace) is not what the ASSUME said.
        for assumption in module.assumptions {
            var calls: Set<String> = []
            var identifiers: Set<String> = []
            collectNames(
                in: assumption, calls: &calls, identifiers: &identifiers)
            referenced.formUnion(calls.union(identifiers))
        }
        var environment = Environment(constantValues)
        for (name, value) in zip(
            module.variables, initialStates.first ?? []
        ) {
            environment[name] = value
        }
        let refinementNames = Set(
            module.hints.filter { $0.kind == "REFINES" }.map(\.name))
        let instanceNames = Set(module.instances.compactMap(\.name))
        for definition in module.definitions {
            let name = definition.name
            if name == initName || name == nextName || name == specName
                || name == "vars" || actionNames.contains(name) {
                continue
            }
            // A generated refinement mapping, its property, and
            // the INSTANCE-expanded abstract definitions are
            // checked through the REFINES hint, not inferred.
            if refinementNames.contains(name)
                || refinementNames.contains(
                    String(name.dropLast("Property".count)))
                    && name.hasSuffix("Property")
                || instanceNames.contains(
                    String(name.split(separator: "!").first ?? "")) {
                continue
            }
            if name == viewName {
                continue
            }
            if let hint = hinted[name] {
                switch hint {
                case "VIEW", "SYMMETRY":
                    continue
                case "PROPERTY":
                    try addProperty(name, definition.body)
                case "CONSTRAINT":
                    constraints.append(name)
                case "ACTION_CONSTRAINT":
                    var analyzed = AnalyzedOperator(
                        name: name, kind: .actionConstraint, parameters: [],
                        returnType: .int,
                        expression: stepPredicate(definition.body),
                        line: definition.line
                    )
                    analyzed.beforeParameterName = "before"
                    replacedOperators[name] = analyzed
                    actionConstraints.append(name)
                default:
                    break
                }
                continue
            }
            guard definition.parameters.isEmpty else { continue }
            if containsTemporal(definition.body) {
                try addProperty(name, definition.body)
                continue
            }
            guard !containsPrime(definition.body),
                  !referenced.contains(name) else { continue }
            // An unreferenced parameterless Bool definition is an
            // invariant, as `small` is in the generated counter.
            // One mentioning ENABLED is inferred even when its
            // first evaluation crashes (ENABLED of a non-Boolean):
            // the crash is the check result, not a reason to skip.
            if containsEnabled(definition.body) {
                invariants.append(AnalyzedInvariant(
                    name: name, expression: definition.body,
                    line: definition.line
                ))
            } else if let value = try? evaluate(
                definition.body, environment: environment,
                operators: definitionOperators(),
                variables: module.variables
            ), case .bool = value {
                invariants.append(AnalyzedInvariant(
                    name: name, expression: definition.body,
                    line: definition.line
                ))
            }
        }
        for (name, body) in specProperties {
            try addProperty(name, body)
        }
        return (invariants, replacedOperators)
    }
}
