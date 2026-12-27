/// Solving a predicate for the values of its target variables:
/// the primed variables of an action (`ENABLED A`, relational
/// `Next`), or the plain variables of `Init`. This is the
/// existential reading of TLA+: a solution is an assignment to the
/// targets that makes the whole predicate true, whatever order the
/// conjuncts are written in. (TLC evaluates conjuncts left to
/// right and fails when a primed variable is read before it is
/// assigned; that is an evaluation-order quirk, not the semantics,
/// and is not copied here.)
///
/// Candidates come from the finite domains the predicate itself
/// determines, collected from its conjunction spine:
///
/// - `x' \in S` / `x \in S` for a finite set `S` (a range, a set
///   literal, `BOOLEAN`, a function or record set, `SUBSET S`
///   through `x' \subseteq S`),
/// - `x' = e` with `e` not mentioning a target,
/// - two-sided integer bounds `x' > e /\ x' <= f` (either spelling,
///   `e`/`f` may read the current state and action parameters),
/// - `UNCHANGED x`, and generators under `\/`, `\E`, `IF`/`CASE`,
///   which the structural recursion reaches.
///
/// A target with no finite domain from those shapes — `x' > x`
/// alone, `x' \in Nat`, an unconstrained `Init` variable — is a
/// clear error naming the variable, never a guessed value or an
/// unbounded enumeration. Candidate combinations are capped.
struct PredicateSolver {
    let variables: [String]
    var operators: OperatorTable
    /// True when targets are primed variables (an action), false
    /// when they are the plain variables of `Init`.
    let primed: Bool
    private var budget = 1_000_000
    /// Keep at most this many solutions of the whole
    /// predicate (ENABLED and fairness-enabled checks
    /// only need existence). Applied only to the final
    /// result in `solve`: truncating partial assignments
    /// mid-search is unsound, because a later conjunct
    /// may reject the kept assignment while a dropped
    /// one would have satisfied it (the fairness action
    /// `A /\ e' /= e` keeping the stuttering assignment
    /// made ENABLED false and ACP's AC3_2 a false
    /// violation).
    var solutionLimit: Int?
    /// Per-definition target mentions, computed once
    /// instead of re-expanding (and substituting) the
    /// definition at every ask (slice 126). The cache
    /// lives on the operator table, shared by every
    /// solver a check builds (one per successor), and
    /// its entries are keyed by definition box,
    /// variables, primed mode, and the table
    /// fingerprint, so LET registration -- which
    /// changes the fingerprint -- needs no clearing
    /// and a shadowed definition is never read through
    /// a stale entry (slice 135).
    private var mentionsCache: MentionsCache {
        operators.mentionsCache
    }
    /// The operator table's fingerprint for the
    /// current solve, recomputed at entry and around
    /// LET registration.
    private var operatorFingerprint: (UInt64, UInt64) = (0, 0)
    /// A mix of the variable name ids, for cache keys:
    /// keying entries by the variables array hashed
    /// every name string per definition lookup.
    private var variablesFingerprint: UInt64 = 0
    /// The mention-walk tables for `variables`,
    /// resolved once per solve instead of hashing the
    /// variables array into the cache per walk.
    private var mentionTables:
        (variableIDs: Set<Int>, targetNames: [Int: String])?

    final class MentionsCache: @unchecked Sendable {
        struct Entry {
            let mentions: Set<String>
            let usedParameters: Set<Int>
            /// Definitions the body expands: a call-site
            /// binder shadowing one of them would have
            /// stopped the uncached walk expanding it, so
            /// the entry is only reused where no binder
            /// does.
            let referencedDefinitions: Set<Int>
            /// Deepest walk depth the computation reached,
            /// relative to the definition body: the cached
            /// result is only reused where the uncached
            /// walk's depth guard would not have cut the
            /// expansion short.
            let reach: Int
        }

        /// An entry's context: the definition box, the
        /// variables and primed mode the mentions were
        /// computed for, and the operator table's
        /// fingerprint (which definitions the body's
        /// references resolved to, LET registrations
        /// included). Shared across solvers, so every
        /// input the computation read is in the key
        /// (slice 135).
        struct EntryKey: Hashable {
            let box: ObjectIdentifier
            let variablesFingerprint: UInt64
            let primed: Bool
            let fingerprintFirst: UInt64
            let fingerprintSecond: UInt64
        }

        /// A rewritten-body cache key, in the same
        /// context as `EntryKey` plus the bound set.
        struct RewrittenKey: Hashable {
            let box: ObjectIdentifier
            let variablesFingerprint: UInt64
            let primed: Bool
            let fingerprintFirst: UInt64
            let fingerprintSecond: UInt64
            let boundIDs: [Int]
        }

        private let lock = CoreLock()
        /// A stored nil marks a definition whose mentions
        /// depend on the expansion context (a recursion
        /// cycle, a parameter called as an operator, a
        /// nested fallback): those keep the expanding
        /// walk every time.
        private var entries: [EntryKey: Entry?] = [:]
        /// Target-rewritten definition bodies: expanding
        /// the same definition per successor rebuilt its
        /// whole body each time.
        private var rewrittenBodies: [RewrittenKey: Expr] = [:]
        /// Solver LET operator boxes by binding identity:
        /// registering a fresh box per solve changed the
        /// table fingerprint every successor and defeated
        /// the shared entries above.
        private var letBoxes: [LetKey: OperatorBox] = [:]

        struct LetKey: Hashable {
            let nameID: Int
            let parameterIDs: [Int]
            let operatorParameters: [Int]
            let value: ObjectIdentifier
            let line: Int
        }

        func letBox(
            for binding: TLALetBinding, line: Int
        ) -> OperatorBox {
            let key = LetKey(
                nameID: binding.nameID,
                parameterIDs: binding.parameterIDs,
                operatorParameters: binding.operatorParameters
                    .map {
                        NameInterner.id(for: $0.key) * 1024
                            + $0.value
                    }
                    .sorted(),
                value: binding.value.identityToken,
                line: line)
            lock.lock()
            defer { lock.unlock() }
            if let box = letBoxes[key] { return box }
            let box = OperatorBox(AnalyzedOperator(
                name: binding.name, kind: .helper,
                parameters: binding.parameters.map {
                    AnalyzedParameter(
                        label: nil, name: $0, type: .int,
                        line: line)
                },
                returnType: .int, expression: binding.value,
                line: line,
                operatorParameters: binding.operatorParameters))
            letBoxes[key] = box
            return box
        }

        func rewrittenBody(for key: RewrittenKey) -> Expr? {
            lock.lock()
            defer { lock.unlock() }
            return rewrittenBodies[key]
        }

        func storeRewrittenBody(
            _ body: Expr, for key: RewrittenKey
        ) {
            lock.lock()
            defer { lock.unlock() }
            rewrittenBodies[key] = body
        }

        func entry(for key: EntryKey) -> Entry?? {
            lock.lock()
            defer { lock.unlock() }
            return entries[key]
        }

        func store(_ entry: Entry?, for key: EntryKey) {
            lock.lock()
            defer { lock.unlock() }
            entries[key] = entry
        }

        /// Solver expansion results by expression
        /// identity (slice 136): target rewriting of the
        /// whole Next predicate, LET folding in
        /// `expand`, and argument substitution into a
        /// definition body are pure functions of the
        /// expression, the bound set, the variables, and
        /// the operator table, yet were rebuilt at every
        /// successor. Keys carry expression identities,
        /// so entries retain the keyed expressions --
        /// a deallocated node's identity could otherwise
        /// be reused by an unrelated tree. Each cache
        /// clears whole at a cap; expansions recur
        /// temporally, so the working set re-warms.
        struct ExpansionKey: Hashable {
            let expression: ObjectIdentifier
            let boundIDs: [Int]
            let variablesFingerprint: UInt64
            let primed: Bool
            let fingerprintFirst: UInt64
            let fingerprintSecond: UInt64
        }

        struct SubstitutionKey: Hashable {
            let body: ObjectIdentifier
            let assignmentIDs: [Int]
            let values: [ObjectIdentifier]
        }

        struct LetEligibilityKey: Hashable {
            let value: ObjectIdentifier
            let body: ObjectIdentifier
            let nameID: Int
            let fingerprintFirst: UInt64
            let fingerprintSecond: UInt64
        }

        private var rewrittenPredicates:
            [ExpansionKey: (retained: Expr, result: Expr)] = [:]
        private var letExpansions:
            [ExpansionKey: (retained: Expr, result: Expr)] = [:]
        private var substitutions:
            [SubstitutionKey: (retained: [Expr], result: Expr)]
            = [:]
        private var letEligibility:
            [LetEligibilityKey: (retained: [Expr], eligible: Bool)]
            = [:]
        func rewrittenPredicate(
            for key: ExpansionKey
        ) -> Expr? {
            lock.lock()
            defer { lock.unlock() }
            return rewrittenPredicates[key]?.result
        }

        func storeRewrittenPredicate(
            _ result: Expr, retained: Expr,
            for key: ExpansionKey
        ) {
            lock.lock()
            defer { lock.unlock() }
            if rewrittenPredicates.count >= 65_536 {
                rewrittenPredicates.removeAll(
                    keepingCapacity: true)
            }
            rewrittenPredicates[key] = (retained, result)
        }

        func letExpansion(for key: ExpansionKey) -> Expr? {
            lock.lock()
            defer { lock.unlock() }
            return letExpansions[key]?.result
        }

        func storeLetExpansion(
            _ result: Expr, retained: Expr,
            for key: ExpansionKey
        ) {
            lock.lock()
            defer { lock.unlock() }
            if letExpansions.count >= 65_536 {
                letExpansions.removeAll(keepingCapacity: true)
            }
            letExpansions[key] = (retained, result)
        }

        func substitution(for key: SubstitutionKey) -> Expr? {
            lock.lock()
            defer { lock.unlock() }
            return substitutions[key]?.result
        }

        func storeSubstitution(
            _ result: Expr, retained: [Expr],
            for key: SubstitutionKey
        ) {
            lock.lock()
            defer { lock.unlock() }
            if substitutions.count >= 65_536 {
                substitutions.removeAll(keepingCapacity: true)
            }
            substitutions[key] = (retained, result)
        }

        func letEligibility(
            for key: LetEligibilityKey
        ) -> Bool? {
            lock.lock()
            defer { lock.unlock() }
            return letEligibility[key]?.eligible
        }

        func storeLetEligibility(
            _ eligible: Bool, retained: [Expr],
            for key: LetEligibilityKey
        ) {
            lock.lock()
            defer { lock.unlock() }
            if letEligibility.count >= 65_536 {
                letEligibility.removeAll(keepingCapacity: true)
            }
            letEligibility[key] = (retained, eligible)
        }

        /// Whole-expression target mentions by
        /// expression identity (slice 138): the solver
        /// asks which targets a conjunct mentions at
        /// every successor, and the conjuncts of the
        /// cached rewritten predicate are the same
        /// nodes each time, yet the walk -- expanding
        /// definitions and allocating its bound,
        /// expanding, used, and referenced sets --
        /// reran per ask. The answer is a pure
        /// function of the expression, the bound set,
        /// the variables, the primed mode, and the
        /// operator table, which is exactly the
        /// `ExpansionKey`; entries retain the keyed
        /// expression, as the expansion caches do.
        private var targetMentions:
            [ExpansionKey: (retained: Expr,
                            mentions: Set<String>)] = [:]

        func targetMentions(
            for key: ExpansionKey
        ) -> Set<String>? {
            lock.lock()
            defer { lock.unlock() }
            return targetMentions[key]?.mentions
        }

        func storeTargetMentions(
            _ mentions: Set<String>, retained: Expr,
            for key: ExpansionKey
        ) {
            lock.lock()
            defer { lock.unlock() }
            if targetMentions.count >= 65_536 {
                targetMentions.removeAll(
                    keepingCapacity: true)
            }
            targetMentions[key] = (retained, mentions)
        }

        /// Existential disjunct plans by body identity
        /// (slice 160): deciding which binders each
        /// disjunct reads expands operator definitions,
        /// and the same body is solved at every
        /// successor. The plan is a pure function of
        /// the body, the bound names, and the operator
        /// table, which the `ExpansionKey` carries
        /// (bound ids include the binder ids); a stored
        /// nil marks a body with no memoising
        /// disjunct.
        private var disjunctPlans:
            [ExpansionKey: (retained: Expr,
                            plans: [DisjunctPlan]?)] = [:]

        func disjunctPlans(
            for key: ExpansionKey
        ) -> [DisjunctPlan]?? {
            lock.lock()
            defer { lock.unlock() }
            return disjunctPlans[key]?.plans
        }

        func storeDisjunctPlans(
            _ plans: [DisjunctPlan]?, retained: Expr,
            for key: ExpansionKey
        ) {
            lock.lock()
            defer { lock.unlock() }
            if disjunctPlans.count >= 65_536 {
                disjunctPlans.removeAll(
                    keepingCapacity: true)
            }
            disjunctPlans[key] = (retained, plans)
        }

        /// Per-variable-list tables, computed once each:
        /// the mention and rewrite walks tested
        /// `variables.contains(name)` (a string hash per
        /// identifier) and rebuilt target names by
        /// dropping the marker prefix per target read
        /// (slice 133).
        private var blooms: [[String]: UInt64] = [:]
        private var variableIDSets: [[String]: Set<Int>] = [:]
        private var targetNameMaps: [[String]: [Int: String]] = [:]
        private var targetKeyIDMaps: [[String]: [String: Int]] = [:]
        private var variablePairLists:
            [[String]: [(name: String, id: Int)]] = [:]
        private var operatorBlooms:
            [UInt64: [UInt64: UInt64]] = [:]
        private var targetBlooms: [[String]: UInt64] = [:]

        func bloom(for variables: [String]) -> UInt64 {
            lock.lock()
            defer { lock.unlock() }
            if let bloom = blooms[variables] { return bloom }
            let bloom = variables.reduce(into: UInt64(0)) {
                $0 |= Expr.nameBloomBit(for: $1)
            }
            blooms[variables] = bloom
            return bloom
        }

        func variableIDs(for variables: [String]) -> Set<Int> {
            lock.lock()
            defer { lock.unlock() }
            if let ids = variableIDSets[variables] { return ids }
            let ids = Set(variables.map {
                NameInterner.id(for: $0)
            })
            variableIDSets[variables] = ids
            return ids
        }

        func targetNames(
            for variables: [String]
        ) -> [Int: String] {
            lock.lock()
            defer { lock.unlock() }
            if let names = targetNameMaps[variables] {
                return names
            }
            var names: [Int: String] = [:]
            for variable in variables {
                names[NameInterner.id(for: "\u{1}\(variable)")]
                    = variable
            }
            targetNameMaps[variables] = names
            return names
        }

        /// Both mention-walk tables under one lock: the
        /// walk asked for each per identifier node,
        /// taking the lock twice per node (slice 135).
        /// Callers hoist the pair once per walk.
        func mentionTables(
            for variables: [String]
        ) -> (variableIDs: Set<Int>, targetNames: [Int: String]) {
            lock.lock()
            defer { lock.unlock() }
            if variableIDSets[variables] == nil {
                variableIDSets[variables] = Set(variables.map {
                    NameInterner.id(for: $0)
                })
            }
            if targetNameMaps[variables] == nil {
                var names: [Int: String] = [:]
                for variable in variables {
                    names[NameInterner.id(
                        for: "\u{1}\(variable)")] = variable
                }
                targetNameMaps[variables] = names
            }
            return (
                variableIDSets[variables]!,
                targetNameMaps[variables]!)
        }

        func variablePairs(
            for variables: [String]
        ) -> [(name: String, id: Int)] {
            lock.lock()
            defer { lock.unlock() }
            if let pairs = variablePairLists[variables] {
                return pairs
            }
            let pairs = variables.map {
                (name: $0, id: NameInterner.id(for: $0))
            }
            variablePairLists[variables] = pairs
            return pairs
        }

        /// The bloom a mention walk prunes by: target
        /// keys, operator names, and tracked parameters.
        /// A subtree reading none of them cannot mention
        /// a target, read a tracked parameter, or expand
        /// a definition, so the walk returns without
        /// descending (slice 133). The operator bloom is
        /// cached by table fingerprint.
        func relevantBloom(
            variables: [String],
            operators: OperatorTable,
            fingerprint: (UInt64, UInt64),
            tracked: Set<Int>
        ) -> UInt64 {
            lock.lock()
            if operatorBlooms[fingerprint.0]?[fingerprint.1]
                == nil {
                operatorBlooms[fingerprint.0, default: [:]][
                    fingerprint.1] = operators.nameBloom
            }
            if targetBlooms[variables] == nil {
                targetBlooms[variables] = variables.reduce(
                    into: UInt64(0)
                ) {
                    $0 |= Expr.nameBloomBit(
                        forID: NameInterner.id(
                            for: "\u{1}\($1)"))
                }
            }
            let bloom = (operatorBlooms[fingerprint.0]?[
                fingerprint.1] ?? 0)
                | (targetBlooms[variables] ?? 0)
            lock.unlock()
            return tracked.reduce(into: bloom) {
                $0 |= Expr.nameBloomBit(forID: $1)
            }
        }

        func targetKeyIDs(
            for variables: [String]
        ) -> [String: Int] {
            lock.lock()
            defer { lock.unlock() }
            if let ids = targetKeyIDMaps[variables] {
                return ids
            }
            var ids: [String: Int] = [:]
            for variable in variables {
                ids[variable] = NameInterner.id(
                    for: "\u{1}\(variable)")
            }
            targetKeyIDMaps[variables] = ids
            return ids
        }
    }

    enum Domain {
        case values([Value])
        /// Evaluating the domain failed; the error surfaces only
        /// if the domain is actually needed for enumeration (a
        /// variable assigned elsewhere is checked, not enumerated:
        /// `x' = 1 /\ x' \in Nat` is true).
        case failure(TLAError)
    }

    private func targetKey(_ name: String) -> String { "\u{1}\(name)" }

    private func targetName(ofKey key: String) -> String? {
        key.hasPrefix("\u{1}") ? String(key.dropFirst()) : nil
    }

    private func display(_ name: String) -> String {
        primed ? "\(name)'" : name
    }

    // MARK: Entry

    /// Every assignment to target variables satisfying `expression`
    /// in `environment` (constants, plus the current state and
    /// action parameters for an action predicate). Assignments may
    /// be partial when the predicate does not mention every
    /// variable; callers that need complete states check that.
    mutating func solve(
        _ expression: Expr,
        environment: Environment,
        bound: Set<String>,
        assignment: [String: Value],
        domains: [String: Domain],
        depth: Int
    ) throws(TLAError) -> [[String: Value]] {
        guard depth < 200 else {
            throw TLAError.evaluation(
                message: "predicate nesting too deep (recursive definition?)"
            )
        }
        operatorFingerprint = operators.fingerprint()
        // `variables` never changes over a solver's
        // life, so its fingerprint (an interner lookup
        // per name) and mention tables (a dictionary
        // hash of the name array) are resolved once
        // per solver, not once per solve (slice 138).
        if mentionTables == nil {
            variablesFingerprint = variables.reduce(
                into: UInt64(0xcbf2_9ce4_8422_2325)
            ) {
                $0 = ($0 ^ UInt64(bitPattern: Int64(
                    NameInterner.id(for: $1))))
                    &* 0x0000_0100_0000_01b3
            }
            mentionTables = mentionsCache.mentionTables(
                for: variables)
        }
        // The target rewrite of the whole predicate is
        // state-independent and was rebuilt at every
        // successor (slice 136).
        let rewriteKey = MentionsCache.ExpansionKey(
            expression: expression.identityToken,
            boundIDs: bound.map {
                NameInterner.id(for: $0)
            }.sorted(),
            variablesFingerprint: variablesFingerprint,
            primed: primed,
            fingerprintFirst: operatorFingerprint.0,
            fingerprintSecond: operatorFingerprint.1)
        let rewritten: Expr
        if let cached = mentionsCache.rewrittenPredicate(
            for: rewriteKey)
        {
            rewritten = cached
        } else {
            rewritten = rewriteTargets(
                expression, bound: bound)
            mentionsCache.storeRewrittenPredicate(
                rewritten, retained: expression,
                for: rewriteKey)
        }
        let solutions = try solveRewritten(
            rewritten, environment: environment, bound: bound,
            assignment: assignment, domains: domains, depth: depth
        )
        if let solutionLimit {
            return Array(solutions.prefix(solutionLimit))
        }
        return solutions
    }

    private mutating func solveRewritten(
        _ expression: Expr,
        environment: Environment,
        bound: Set<String>,
        assignment: [String: Value],
        domains: [String: Domain],
        depth: Int
    ) throws(TLAError) -> [[String: Value]] {
        // Expand definition references until a structural shape
        // appears: `ENABLED Next` with `Next == Up` expands to
        // the identifier Up first, and only the next layer is
        // the action conjunction. One layer left the identifier
        // to the leaf solver, which enumerated every primed
        // variable the definition mentions from context domains
        // that do not exist.
        var expanded = expression
        var expandDepth = depth
        while true {
            let next = try expand(
                expanded, environment: environment, bound: bound,
                depth: expandDepth
            )
            if next == expanded { break }
            expanded = next
            expandDepth += 1
            switch expanded.kind {
            case .identifier, .functionCall, .letIn, .label,
                 .subexpression, .tlaIndex:
                continue
            default:
                break
            }
            break
        }
        switch expanded.kind {
        case .binary(.and, _, _):
            return try solveConjunction(
                expanded, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth
            )
        case .binary(.or, let left, let right):
            let leftSolutions = try solveRewritten(
                left, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth + 1
            )
            let rightSolutions = try solveRewritten(
                right, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth + 1
            )
            return deduplicated(leftSolutions + rightSolutions)
        case .binary(.implies, let left, let right):
            let negated = Expr(.unary(.not, left), line: expanded.line)
            return try solveRewritten(
                Expr(.binary(.or, negated, right), line: expanded.line),
                environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth + 1
            )
        case .binary(.iff, let left, let right):
            let both = Expr(.binary(.and, left, right), line: expanded.line)
            let neither = Expr(
                .binary(
                    .and,
                    Expr(.unary(.not, left), line: expanded.line),
                    Expr(.unary(.not, right), line: expanded.line)
                ),
                line: expanded.line
            )
            return try solveRewritten(
                Expr(.binary(.or, both, neither), line: expanded.line),
                environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth + 1
            )
        case .unary(.not, let inner):
            return try solveNegation(
                inner, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth
            )
        case .quantified(let isUniversal, let binders, let body):
            return try solveQuantified(
                isUniversal: isUniversal, binders: binders, body: body,
                environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth
            )
        case .conditional(let condition, let thenExpr, let elseExpr):
            return try solveConditional(
                condition: condition, thenExpr: thenExpr, elseExpr: elseExpr,
                environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth
            )
        case .unchanged(let operand):
            return try solveUnchanged(
                operand, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth
            )
        case .actionDiamond(let body, let subscriptExpression):
            let solutions = try solveRewritten(
                body, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth + 1
            )
            let subscriptNames = try subscriptVariables(
                subscriptExpression, environment: environment, bound: bound
            )
            return solutions.filter { solution in
                // <<A>>_vars: A holds and the subscript changes. An
                // unassigned subscript variable can always be
                // chosen different, so only an all-equal assignment
                // is filtered out.
                subscriptNames.contains { name in
                    guard let value = solution[name] else { return true }
                    guard let current = environment[name] else { return true }
                    return !valuesEqual(value, current)
                }
            }
        case .actionBox(let body, let subscriptExpression, let isAlways):
            guard !isAlways else {
                throw temporalError(expanded)
            }
            let unchanged = Expr(
                .unchanged(subscriptExpression), line: expanded.line
            )
            return try solveRewritten(
                Expr(.binary(.or, body, unchanged), line: expanded.line),
                environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth + 1
            )
        case .actionCompose(let left, let right):
            // `A \cdot B`: solve A for the intermediate
            // state, then B from there for the final
            // assignment. Both sides' primed variables
            // were rewritten to the same target names;
            // the two solves keep them apart. The
            // incoming assignment/domains constrain the
            // final state, so they apply to B only. A
            // variable A does not assign but B reads
            // unprimed would be an existential over all
            // values; that is an error here, not a silent
            // read of the current state.
            guard primed else { throw temporalError(expanded) }
            let intermediates = try solveRewritten(
                left, environment: environment, bound: bound,
                assignment: [:], domains: [:], depth: depth + 1)
            let readVariables = unprimedVariablesRead(
                in: right, operators: operators, variables: variables)
            var result: [[String: Value]] = []
            for intermediate in intermediates {
                let missing = readVariables.filter {
                    intermediate[$0] == nil
                }
                guard missing.isEmpty else {
                    throw TLAError.evaluation(
                        message: "action composition: the left "
                            + "action does not assign "
                            + missing.sorted().joined(separator: ", ")
                            + ", which the right action reads")
                }
                var intermediateEnvironment = environment
                for (name, value) in intermediate {
                    intermediateEnvironment[name] = value
                }
                result += try solveRewritten(
                    right, environment: intermediateEnvironment,
                    bound: bound, assignment: assignment,
                    domains: domains, depth: depth + 1)
                try spend(result.count)
            }
            return deduplicated(result)
        case .letIn(let bindings, let body):
            // Parameterized LET operators (YoYo's senders /
            // valSent) register in the operator table for the
            // body, as evaluate() does, so the body's
            // conjunction / existential / IF structure is
            // solved structurally instead of falling to a leaf
            // that cannot enumerate the primed variables the
            // LET body assigns. Parameterless bindings were
            // substituted into the body by expand(); they are
            // registered too because a parameterized value may
            // still read them.
            let saved = operators.savedOperators(
                forIDs: bindings.map(\.nameID))
            for binding in bindings {
                operators.setBox(
                    mentionsCache.letBox(
                        for: binding, line: expanded.line),
                    forID: binding.nameID)
            }
            let savedFingerprint = operatorFingerprint
            operatorFingerprint = operators.fingerprint()
            defer {
                operators.restore(saved)
                operatorFingerprint = savedFingerprint
            }
            return try solveRewritten(
                body, environment: environment, bound: bound,
                assignment: assignment, domains: domains,
                depth: depth + 1)
        case .binary(.equal, let left, let right),
             .binary(.notEqual, let left, let right):
            // A boolean predicate equated to a literal
            // (`terminationDetected' = TRUE`, where the
            // mapped variable is a definition whose prime
            // is a conjunction over concrete variables):
            // solve the predicate itself (or its negation)
            // structurally instead of enumerating every
            // variable it mentions from context domains.
            let boolLiteral: (Expr, Bool)?
            if case .literal(.bool(let value)) = left.kind {
                boolLiteral = (right, value)
            } else if case .literal(.bool(let value)) = right.kind {
                boolLiteral = (left, value)
            } else {
                boolLiteral = nil
            }
            if let (predicate, value) = boolLiteral,
               targetVariable(predicate) == nil,
               tupleTargets(predicate) == nil,
               !mentionsTargets(predicate, bound: bound).isEmpty {
                let isEqual = expanded.kind
                    == .binary(.equal, left, right)
                let wantTrue = value == isEqual
                let goal = wantTrue
                    ? predicate
                    : Expr(.unary(.not, predicate),
                           line: expanded.line)
                return try solveRewritten(
                    goal, environment: environment, bound: bound,
                    assignment: assignment, domains: domains,
                    depth: depth + 1)
            }
            if let generated = try solveGenerator(
                expanded, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth
            ) {
                return generated
            }
            return try solveLeaf(
                expanded, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth
            )
        case .always, .eventually, .leadsTo, .fairness:
            throw temporalError(expanded)
        case .enabled(let inner):
            // Nested ENABLED binds its own primes; the current
            // state it reads is the assignment so far over the
            // environment (for Init, the initial values chosen).
            var innerEnvironment = environment
            for (name, value) in assignment { innerEnvironment[name] = value }
            var innerSolver = PredicateSolver(
                variables: variables, operators: operators, primed: true
            )
            let solutions = try innerSolver.solve(
                inner, environment: innerEnvironment, bound: bound,
                assignment: [:], domains: [:], depth: depth + 1
            )
            return solutions.isEmpty ? [] : [assignment]
        default:
            if let generated = try solveGenerator(
                expanded, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth
            ) {
                return generated
            }
            return try solveLeaf(
                expanded, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth
            )
        }
    }

    private func temporalError(_ expression: Expr) -> TLAError {
        .evaluation(
            message: "a temporal formula cannot be solved for "
                + (primed ? "next-state" : "initial") + " values"
        )
    }

    // MARK: Conjunction and domain inference

    private mutating func solveConjunction(
        _ expression: Expr,
        environment: Environment,
        bound: Set<String>,
        assignment: [String: Value],
        domains: [String: Domain],
        depth: Int
    ) throws(TLAError) -> [[String: Value]] {
        var conjuncts: [Expr] = []
        func flatten(_ expr: Expr) throws(TLAError) {
            let expanded = try expand(
                expr, environment: environment, bound: bound, depth: depth
            )
            if case .binary(.and, let left, let right) = expanded.kind {
                try flatten(left)
                try flatten(right)
            } else {
                conjuncts.append(expanded)
            }
        }
        try flatten(expression)
        var merged = domains
        for (name, domain) in collectDomains(
            conjuncts, environment: environment, bound: bound, depth: depth
        ) {
            merged[name] = intersect(merged[name], domain)
        }
        var assignments = [assignment]
        for conjunct in conjuncts {
            var next: [[String: Value]] = []
            for current in assignments {
                let before = next.count
                next += try solveRewritten(
                    conjunct, environment: environment, bound: bound,
                    assignment: current, domains: merged, depth: depth + 1
                )
                // Charge only the solutions this assignment
                // added: charging the cumulative count made
                // the budget grow quadratically and rejected
                // Inits with far fewer states than the cap
                // (MCBinarySearch; 500 x 5 initials).
                try spend(next.count - before)
            }
            assignments = deduplicated(next)
            if assignments.isEmpty { break }
        }
        return assignments
    }

    /// Finite domains from the conjunction spine, as documented on
    /// the type. Evaluation failures are deferred (see `Domain`).
    private func collectDomains(
        _ conjuncts: [Expr],
        environment: Environment,
        bound: Set<String>,
        depth: Int
    ) -> [String: Domain] {
        var domains: [String: Domain] = [:]
        var lowerBounds: [String: Int] = [:]
        var upperBounds: [String: Int] = [:]

        func record(_ name: String, _ domain: Domain) {
            domains[name] = intersect(domains[name], domain)
        }
        // Targets an equality on the spine fixes to one value can
        // be substituted into other conjuncts' domains and bounds
        // (`x' = x + 1 /\ y' >= x' /\ y' <= x' + 1` bounds y').
        var singletons: [String: Value] = [:]
        // Which conjunct each singleton came from, so
        // the equality case below reuses a value only
        // for the conjunct that produced it (a second
        // equality for the same target overwrites the
        // singleton, and the first still records its
        // own value).
        var singletonSources: [String: ObjectIdentifier] = [:]
        for conjunct in conjuncts {
            guard case .binary(.equal, let left, let right) = conjunct.kind
            else { continue }
            let pair: (String, Expr)?
            if let name = targetVariable(left) {
                pair = (name, right)
            } else if let name = targetVariable(right) {
                pair = (name, left)
            } else {
                pair = nil
            }
            guard let pair,
                  mentionsTargets(pair.1, bound: bound).isEmpty,
                  let value = try? evaluate(
                      pair.1, environment: environment,
                      operators: operators, depth: depth,
                      variables: variables
                  ) else { continue }
            singletons[pair.0] = value
            singletonSources[pair.0] = conjunct.identityToken
        }
        // Substituting the singletons into an
        // expression that mentions no target is the
        // identity, and asking so through the cached
        // mentions of the original tree avoids
        // building a fresh tree whose mentions then
        // miss the cache and re-walk at every
        // successor (YoYoAllGraphs' collectDomains
        // profile, slice 140). A bound name equal to
        // a target key would shadow the occurrence
        // the mentions walk skipped, so that shape
        // keeps the substituted tree.
        let substitutionIsIdentityWhenTargetFree =
            singletons.keys.allSatisfy {
                !bound.contains(targetKey($0))
            }
        func substituted(_ expr: Expr) -> Expr {
            if singletons.isEmpty
                || (substitutionIsIdentityWhenTargetFree
                    && mentionsTargets(expr, bound: bound)
                        .isEmpty)
            {
                return expr
            }
            return substitutingTargets(
                expr, assignment: singletons)
        }
        func evaluatedDomain(
            _ setExpression: Expr, context: String
        ) -> Domain {
            if let name = unboundInfiniteSetName(
                setExpression, environment: environment,
                operators: operators) {
                return .failure(.evaluation(
                    message: "cannot enumerate the infinite set \(name) "
                        + "for \(context); bound it with a finite set"
                ))
            }
            do throws(TLAError) {
                let value = try evaluate(
                    substituted(setExpression), environment: environment,
                    operators: operators, depth: depth, variables: variables
                )
                return .values(try setElements(of: value, context: context))
            } catch {
                return .failure(error)
            }
        }
        func boundValue(_ expr: Expr) -> Int? {
            let substitutedExpr = substituted(expr)
            guard mentionsTargets(substitutedExpr, bound: bound).isEmpty
            else { return nil }
            let value = try? evaluate(
                substitutedExpr, environment: environment,
                operators: operators, depth: depth, variables: variables
            )
            guard case .int(let int) = value else { return nil }
            return int
        }

        for conjunct in conjuncts {
            if case .unchanged(let operand) = conjunct.kind, primed,
               let names = try? unchangedVariables(
                   operand, environment: environment, bound: bound
               ) {
                for name in names {
                    if let current = environment[name] {
                        record(name, .values([current]))
                    }
                }
                continue
            }
            guard case .binary(let binaryOperator, let left, let right)
                = conjunct.kind else { continue }
            let leftTarget = targetVariable(left)
            let rightTarget = targetVariable(right)
            switch binaryOperator {
            case .membership where leftTarget != nil:
                if mentionsTargets(substituted(right), bound: bound).isEmpty {
                    record(
                        leftTarget!,
                        evaluatedDomain(
                            right, context: "'\(display(leftTarget!))'"
                        )
                    )
                }
            case .subsetEq where leftTarget != nil:
                if mentionsTargets(substituted(right), bound: bound).isEmpty {
                    switch evaluatedDomain(
                        right, context: "'\(display(leftTarget!))'"
                    ) {
                    case .values(let elements):
                        if elements.count > 20 {
                            record(leftTarget!, .failure(.evaluation(
                                message: "SUBSET domain of "
                                    + "'\(display(leftTarget!))' is too "
                                    + "large to enumerate"
                            )))
                        } else {
                            var subsets: [[Value]] = [[]]
                            for element in elements {
                                subsets += subsets.map { $0 + [element] }
                            }
                            record(
                                leftTarget!,
                                .values(subsets.map {
                                    .set(canonicalSetElements($0))
                                })
                            )
                        }
                    case .failure(let error):
                        record(leftTarget!, .failure(error))
                    }
                }
            case .equal:
                // A singleton's value is already the
                // evaluation of this equality's other
                // side (which mentions no target, so
                // substitution is the identity on it):
                // evaluating it again per successor
                // rebuilt function constructors and
                // EXCEPT results the spine had just
                // built (slice 140).
                if let name = leftTarget,
                   singletonSources[name]
                       == conjunct.identityToken,
                   let value = singletons[name],
                   substitutionIsIdentityWhenTargetFree,
                   mentionsTargets(right, bound: bound).isEmpty {
                    record(name, .values([value]))
                } else if let name = leftTarget,
                   mentionsTargets(substituted(right), bound: bound).isEmpty {
                    do throws(TLAError) {
                        record(name, .values([try evaluate(
                            substituted(right), environment: environment,
                            operators: operators, depth: depth,
                            variables: variables
                        )]))
                    } catch {
                        record(name, .failure(error))
                    }
                } else if let name = rightTarget,
                   singletonSources[name]
                       == conjunct.identityToken,
                   let value = singletons[name],
                   substitutionIsIdentityWhenTargetFree,
                   mentionsTargets(left, bound: bound).isEmpty {
                    record(name, .values([value]))
                } else if let name = rightTarget,
                          mentionsTargets(substituted(left), bound: bound).isEmpty {
                    do throws(TLAError) {
                        record(name, .values([try evaluate(
                            substituted(left), environment: environment,
                            operators: operators, depth: depth,
                            variables: variables
                        )]))
                    } catch {
                        record(name, .failure(error))
                    }
                }
            case .less, .lessOrEqual, .greater, .greaterOrEqual:
                // Normalise to target <op> bound.
                let normalised: (name: String, op: BinaryOperator, bound: Expr)?
                if let name = leftTarget {
                    normalised = (name, binaryOperator, right)
                } else if let name = rightTarget {
                    let flipped: BinaryOperator = switch binaryOperator {
                    case .less: .greater
                    case .lessOrEqual: .greaterOrEqual
                    case .greater: .less
                    default: .lessOrEqual
                    }
                    normalised = (name, flipped, left)
                } else {
                    normalised = nil
                }
                guard let normalised,
                      let value = boundValue(normalised.bound) else {
                    continue
                }
                switch normalised.op {
                case .greater:
                    lowerBounds[normalised.name] = max(
                        lowerBounds[normalised.name] ?? Int.min, value + 1
                    )
                case .greaterOrEqual:
                    lowerBounds[normalised.name] = max(
                        lowerBounds[normalised.name] ?? Int.min, value
                    )
                case .less:
                    upperBounds[normalised.name] = min(
                        upperBounds[normalised.name] ?? Int.max, value - 1
                    )
                case .lessOrEqual:
                    upperBounds[normalised.name] = min(
                        upperBounds[normalised.name] ?? Int.max, value
                    )
                default:
                    break
                }
            default:
                break
            }
        }
        for name in Set(lowerBounds.keys).union(upperBounds.keys) {
            guard let lower = lowerBounds[name],
                  let upper = upperBounds[name] else { continue }
            if upper < lower {
                record(name, .values([]))
            } else if upper - lower >= 1_000_000 {
                record(name, .failure(.evaluation(
                    message: "the domain of '\(display(name))' "
                        + "(\(lower)..\(upper)) is too large to enumerate"
                )))
            } else {
                record(name, .values((lower...upper).map(Value.int)))
            }
        }
        return domains
    }

    private func intersect(_ existing: Domain?, _ new: Domain) -> Domain {
        guard let existing else { return new }
        switch (existing, new) {
        case (.values(let left), .values(let right)):
            return .values(left.filter { value in
                right.contains { valuesEqual($0, value) }
            })
        case (.failure, .values):
            // A finite domain from another conjunct (an equality)
            // wins: the failed domain's conjunct is still checked
            // as a leaf predicate for each candidate, so
            // `x' = 1 /\ x' \in Nat` holds without enumerating Nat.
            return new
        case (.values, .failure):
            return existing
        case (.failure, .failure):
            return existing
        }
    }

    // MARK: Structural shapes

    private mutating func solveNegation(
        _ inner: Expr,
        environment: Environment,
        bound: Set<String>,
        assignment: [String: Value],
        domains: [String: Domain],
        depth: Int
    ) throws(TLAError) -> [[String: Value]] {
        let unassigned = mentionsTargets(inner, bound: bound)
            .filter { assignment[$0] == nil }
        let candidates = try enumerate(
            Array(unassigned), assignment: assignment, domains: domains,
            line: inner.line, column: inner.column
        )
        var result: [[String: Value]] = []
        for candidate in candidates {
            let solutions = try solveRewritten(
                inner, environment: environment, bound: bound,
                assignment: candidate, domains: domains, depth: depth + 1
            )
            if solutions.isEmpty { result.append(candidate) }
        }
        return result
    }

    private mutating func solveQuantified(
        isUniversal: Bool,
        binders: [TLABinder],
        body: Expr,
        environment: Environment,
        bound: Set<String>,
        assignment: [String: Value],
        domains: [String: Domain],
        depth: Int
    ) throws(TLAError) -> [[String: Value]] {
        // Binder domains may read assigned targets; substitute
        // those, and enumerate unassigned ones from context domains.
        let domainTargets = binders.reduce(into: Set<String>()) {
            $0.formUnion(mentionsTargets($1.domain, bound: bound))
        }.filter { assignment[$0] == nil }
        let seeds = try enumerate(
            Array(domainTargets), assignment: assignment,
            domains: domains, line: body.line
        )
        var result: [[String: Value]] = []
        for seed in seeds {
            var seedEnvironment = environment
            for (name, value) in seed { seedEnvironment[name] = value }
            let substitutedBinders = binders.map { binder in
                var copy = binder
                copy = TLABinder(
                    name: binder.name,
                    domain: substitutingTargets(
                        binder.domain, assignment: seed
                    )
                )
                copy.tupleNames = binder.tupleNames
                return copy
            }
            let combinations = try binderCombinations(
                substitutedBinders, environment: seedEnvironment,
                operators: operators, depth: depth, variables: variables
            )
            let innerBound = bound.union(binders.flatMap(\.boundNames))
            if isUniversal {
                var assignments = [seed]
                for combination in combinations {
                    var inner = seedEnvironment
                    for entry in combination {
                        inner.set(entry.value, forID: entry.id)
                    }
                    var next: [[String: Value]] = []
                    for current in assignments {
                        next += try solveRewritten(
                            body, environment: inner, bound: innerBound,
                            assignment: current, domains: domains,
                            depth: depth + 1
                        )
                    }
                    assignments = deduplicated(next)
                    if assignments.isEmpty { break }
                }
                result += assignments
            } else if let disjuncts = disjunctPlan(
                body, binders: binders, bound: bound),
                combinations.count > 1 {
                // A disjunct that does not read every
                // binder (MCCRDT's `Increment(n)` under
                // `\\E n, o`, re-solved for each `o`)
                // memoises its solutions on the binder
                // values it does read, within this
                // existential solve: the seed, the
                // assignment, and the operator table
                // are fixed here, and combinations are
                // still enumerated in full, so an empty
                // or failing unused domain behaves as
                // before and solution order is the
                // combination-then-disjunct order the
                // disjunction produced (slice 160).
                var cache: [DisjunctKey: [[String: Value]]] = [:]
                for combination in combinations {
                    var inner = seedEnvironment
                    for entry in combination {
                        inner.set(entry.value, forID: entry.id)
                    }
                    for (index, disjunct) in
                        disjuncts.enumerated() {
                        guard let relevantIDs =
                            disjunct.relevantIDs
                        else {
                            result += try solveRewritten(
                                disjunct.expression,
                                environment: inner,
                                bound: innerBound,
                                assignment: seed,
                                domains: domains,
                                depth: depth + 1)
                            continue
                        }
                        let key = DisjunctKey(
                            index: index,
                            values: relevantIDs.map { id in
                                combination.first {
                                    $0.id == id
                                }!.value
                            })
                        if let cached = cache[key] {
                            result += cached
                        } else {
                            let solutions =
                                try solveRewritten(
                                    disjunct.expression,
                                    environment: inner,
                                    bound: innerBound,
                                    assignment: seed,
                                    domains: domains,
                                    depth: depth + 1)
                            cache[key] = solutions
                            result += solutions
                        }
                    }
                }
            } else {
                for combination in combinations {
                    var inner = seedEnvironment
                    for entry in combination {
                        inner.set(entry.value, forID: entry.id)
                    }
                    result += try solveRewritten(
                        body, environment: inner, bound: innerBound,
                        assignment: seed, domains: domains,
                        depth: depth + 1
                    )
                }
            }
            try spend(result.count)
        }
        return deduplicated(result)
    }


    /// One disjunct of an existential body and the
    /// binder ids it reads, when it reads fewer than
    /// all of them and is pure enough to memoise.
    struct DisjunctPlan {
        let expression: Expr
        let relevantIDs: [Int]?
    }

    private struct DisjunctKey: Hashable {
        let index: Int
        let values: [Value]
    }

    /// The disjuncts of an existential body, or nil
    /// when the body is not a plain disjunction or
    /// no disjunct can memoise. A disjunct memoises
    /// only when the binder names it reads --
    /// transitively, through operator definitions
    /// and LET bindings, respecting shadowing --
    /// are a proper subset of the bound names, and
    /// it mentions no impure name whose repeated
    /// evaluation is observable (slice 160).
    private func disjunctPlan(
        _ body: Expr, binders: [TLABinder],
        bound: Set<String>
    ) -> [DisjunctPlan]? {
        guard case .binary(.or, _, _) = body.kind else {
            return nil
        }
        let cacheKey = MentionsCache.ExpansionKey(
            expression: body.identityToken,
            boundIDs: (bound.map {
                NameInterner.id(for: $0)
            } + binders.flatMap(\.boundNameIDs)).sorted(),
            variablesFingerprint: variablesFingerprint,
            primed: primed,
            fingerprintFirst: operatorFingerprint.0,
            fingerprintSecond: operatorFingerprint.1)
        if let cached = mentionsCache.disjunctPlans(
            for: cacheKey) {
            return cached
        }
        let plans = computeDisjunctPlan(
            body, binders: binders, bound: bound)
        mentionsCache.storeDisjunctPlans(
            plans, retained: body, for: cacheKey)
        return plans
    }

    private func computeDisjunctPlan(
        _ body: Expr, binders: [TLABinder],
        bound: Set<String>
    ) -> [DisjunctPlan]? {
        var flattened: [Expr] = []
        func flatten(_ expr: Expr) {
            if case .binary(.or, let left, let right) =
                expr.kind {
                flatten(left)
                flatten(right)
            } else {
                flattened.append(expr)
            }
        }
        flatten(body)
        let binderNames = binders.flatMap(\.boundNames)
        let binderNameSet = Set(binderNames)
        var anyMemoisable = false
        let plans = flattened.map { disjunct -> DisjunctPlan in
            let read = binderNamesRead(
                in: disjunct, candidates: binderNameSet,
                bound: bound.subtracting(binderNameSet))
            guard let read,
                  read.count < binderNameSet.count
            else {
                return DisjunctPlan(
                    expression: disjunct, relevantIDs: nil)
            }
            anyMemoisable = true
            return DisjunctPlan(
                expression: disjunct,
                relevantIDs: binderNames
                    .filter { read.contains($0) }
                    .map { NameInterner.id(for: $0) })
        }
        return anyMemoisable ? plans : nil
    }

    /// The candidate names an expression reads,
    /// expanding operator definitions and LET
    /// bindings, or nil when it mentions an impure
    /// name (whose evaluation must not be skipped)
    /// or expands too deep to decide. Bound names
    /// shadow candidates; definition parameters
    /// shadow too, and their arguments are walked
    /// at the call site.
    private func binderNamesRead(
        in expression: Expr, candidates: Set<String>,
        bound: Set<String>
    ) -> Set<String>? {
        let impure: Set<String> = [
            "PrintT", "Print", "TLCGet", "TLCSet",
            "TLCGetOrDefault", "TLCGetAndSet",
            "TLCCache", "PickSuccessor", "Trace",
            "CounterExample", "ToTrace", "_Counts",
            "_PrintCounts", "_Track", "_CheckName",
            "_JsonTrace", "JsonSerialize",
            "ndJsonSerialize", "JsonDeserialize",
            "ndJsonDeserialize", "Serialize",
            "Deserialize", "Assert", "AssertEq",
            "AssertError", "RandomElement",
            "RandomSubset", "RandomSetOfSubsets",
            "RandomSubsetSet",
            "TestRandomSetOfSubsets",
            "TLCEvalDefinition",
        ]
        var result: Set<String> = []
        var visited: Set<String> = []
        var impureFound = false
        func plain(_ name: String) -> String {
            name.split(separator: "!").last
                .map(String.init) ?? name
        }
        func walk(
            _ expr: Expr, bound: Set<String>, depth: Int
        ) {
            guard depth < 100, !impureFound else {
                if depth >= 100 { impureFound = true }
                return
            }
            switch expr.kind {
            case .identifier(let name):
                if impure.contains(plain(name)),
                   !bound.contains(name) {
                    impureFound = true
                    return
                }
                if candidates.contains(name),
                   !bound.contains(name) {
                    result.insert(name)
                    return
                }
                if !bound.contains(name),
                   let definition = operators[name],
                   definition.parameters.isEmpty,
                   visited.insert(name).inserted {
                    walk(
                        definition.expression, bound: bound,
                        depth: depth + 1)
                }
            case .functionCall(let name, let arguments):
                if impure.contains(plain(name)),
                   !bound.contains(name) {
                    impureFound = true
                    return
                }
                if candidates.contains(name),
                   !bound.contains(name) {
                    // A binder used as an operator:
                    // its value decides the call.
                    result.insert(name)
                }
                for argument in arguments {
                    walk(
                        argument.value, bound: bound,
                        depth: depth + 1)
                }
                if !bound.contains(name),
                   let definition = operators[name],
                   definition.parameters.count
                       == arguments.count,
                   visited.insert(name).inserted {
                    walk(
                        definition.expression,
                        bound: bound.union(
                            definition.parameters
                                .map(\.name)),
                        depth: depth + 1)
                }
            case .quantified(_, let binders, let body),
                 .functionConstructor(let binders, let body):
                for binder in binders {
                    walk(
                        binder.domain, bound: bound,
                        depth: depth + 1)
                }
                walk(
                    body,
                    bound: bound.union(
                        binders.flatMap(\.boundNames)),
                    depth: depth + 1)
            case .setBuilder(
                let element, let binders, let predicate):
                var inner = bound
                for binder in binders {
                    walk(
                        binder.domain, bound: inner,
                        depth: depth + 1)
                    inner.formUnion(binder.boundNames)
                }
                walk(element, bound: inner, depth: depth + 1)
                if let predicate {
                    walk(
                        predicate, bound: inner,
                        depth: depth + 1)
                }
            case .choose(let binder, let body):
                walk(
                    binder.domain, bound: bound,
                    depth: depth + 1)
                walk(
                    body,
                    bound: bound.union(binder.boundNames),
                    depth: depth + 1)
            case .letIn(let bindings, let body):
                let names = bound.union(bindings.map(\.name))
                for binding in bindings {
                    walk(
                        binding.value,
                        bound: names.union(binding.parameters),
                        depth: depth + 1)
                }
                walk(body, bound: names, depth: depth + 1)
            case .lambda(let parameters, let body):
                walk(
                    body, bound: bound.union(parameters),
                    depth: depth + 1)
            default:
                for child in expressionChildren(of: expr) {
                    walk(child, bound: bound, depth: depth + 1)
                }
            }
        }
        walk(expression, bound: bound, depth: 0)
        return impureFound ? nil : result
    }

    private mutating func solveConditional(
        condition: Expr,
        thenExpr: Expr,
        elseExpr: Expr,
        environment: Environment,
        bound: Set<String>,
        assignment: [String: Value],
        domains: [String: Domain],
        depth: Int
    ) throws(TLAError) -> [[String: Value]] {
        let unassigned = mentionsTargets(condition, bound: bound)
            .filter { assignment[$0] == nil }
        let candidates = try enumerate(
            Array(unassigned), assignment: assignment, domains: domains,
            line: condition.line, column: condition.column
        )
        var result: [[String: Value]] = []
        for candidate in candidates {
            let value = try evaluateLeaf(
                condition, environment: environment, bound: bound,
                assignment: candidate, depth: depth
            )
            guard case .bool(let holds) = value else {
                throw TLAError.evaluation(
                    message: "IF condition did not evaluate to Bool"
                )
            }
            result += try solveRewritten(
                holds ? thenExpr : elseExpr, environment: environment,
                bound: bound, assignment: candidate, domains: domains,
                depth: depth + 1
            )
        }
        return deduplicated(result)
    }

    private mutating func solveUnchanged(
        _ operand: Expr,
        environment: Environment,
        bound: Set<String>,
        assignment: [String: Value],
        domains: [String: Domain],
        depth: Int
    ) throws(TLAError) -> [[String: Value]] {
        guard primed else {
            throw TLAError.evaluation(
                message: "UNCHANGED cannot appear in Init"
            )
        }
        if case .arrayLiteral(let elements) = operand.kind,
           elements.count > 1 {
            // UNCHANGED <<x, x + 1>> is the conjunction of the
            // element constraints.
            let conjunction = elements.dropFirst().reduce(
                Expr(.unchanged(elements[0]), line: operand.line)
            ) { result, element in
                Expr(
                    .binary(
                        .and, result,
                        Expr(.unchanged(element), line: element.line)
                    ),
                    line: element.line
                )
            }
            return try solve(
                conjunction, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth + 1
            )
        }
        let names = try unchangedVariables(
            operand, environment: environment, bound: bound
        )
        guard let names else {
            // UNCHANGED e for a general e is e' = e.
            let primedOperand = Expr(.prime(operand), line: operand.line)
            let equality = Expr(
                .binary(.equal, primedOperand, operand), line: operand.line
            )
            return try solve(
                equality, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth + 1
            )
        }
        var result = assignment
        for name in names {
            guard let current = environment[name] else {
                throw TLAError.evaluation(
                    message: "UNCHANGED \(name) with no current value"
                )
            }
            if let existing = result[name],
               !valuesEqual(existing, current) {
                return []
            }
            result[name] = current
        }
        return [result]
    }

    /// The variables an UNCHANGED / subscript operand lists, when it
    /// is a variable, a tuple of variables, or a definition of one
    /// (`vars == <<x, y>>`). Nil for a general expression.
    private func unchangedVariables(
        _ operand: Expr, environment: Environment, bound: Set<String>
    ) throws(TLAError) -> [String]? {
        let expanded = try expand(
            operand, environment: environment, bound: bound, depth: 0
        )
        switch expanded.kind {
        case .identifier(let name) where variables.contains(name):
            return [name]
        case .arrayLiteral(let elements):
            var names: [String] = []
            for element in elements {
                guard let nested = try unchangedVariables(
                    element, environment: environment, bound: bound
                ) else { return nil }
                names += nested
            }
            return names
        default:
            return nil
        }
    }

    private func subscriptVariables(
        _ operand: Expr, environment: Environment, bound: Set<String>
    ) throws(TLAError) -> [String] {
        guard let names = try unchangedVariables(
            operand, environment: environment, bound: bound
        ) else {
            throw TLAError.evaluation(
                message: "the _vars subscript must list variables"
            )
        }
        return names
    }

    // MARK: Generators and leaves

    /// Equality, membership, and subset shapes that assign a
    /// target. Nil when the shape is not a generator.
    private mutating func solveGenerator(
        _ expression: Expr,
        environment: Environment,
        bound: Set<String>,
        assignment: [String: Value],
        domains: [String: Domain],
        depth: Int
    ) throws(TLAError) -> [[String: Value]]? {
        guard case .binary(let binaryOperator, let left, let right)
            = expression.kind else { return nil }
        switch binaryOperator {
        case .equal:
            if let name = targetVariable(left) {
                return try assignTarget(
                    name, from: right, expression: expression,
                    environment: environment, bound: bound,
                    assignment: assignment, domains: domains, depth: depth
                )
            }
            if let name = targetVariable(right) {
                return try assignTarget(
                    name, from: left, expression: expression,
                    environment: environment, bound: bound,
                    assignment: assignment, domains: domains, depth: depth
                )
            }
            if let names = tupleTargets(left) {
                return try assignTuple(
                    names, from: right, expression: expression,
                    environment: environment, bound: bound,
                    assignment: assignment, domains: domains, depth: depth
                )
            }
            if let names = tupleTargets(right) {
                return try assignTuple(
                    names, from: left, expression: expression,
                    environment: environment, bound: bound,
                    assignment: assignment, domains: domains, depth: depth
                )
            }
            // `color'[0] = "white"` with color' otherwise
            // unconstrained (the mapped-definition fairness
            // shape): when no context domain can enumerate
            // color', the current value updated at the index
            // is a witness assignment. With a domain, the
            // leaf solver enumerates it exactly instead.
            for (indexed, valueExpression) in [(left, right), (right, left)] {
                let target: (name: String, key: Expr)?
                switch indexed.kind {
                case .tlaIndex(let base, let key):
                    target = targetVariable(base).map { ($0, key) }
                case .member(let base, let field):
                    target = targetVariable(base).map {
                        ($0, Expr(.literal(.string(field)),
                                  line: indexed.line))
                    }
                default:
                    target = nil
                }
                guard let target, assignment[target.name] == nil,
                      domains[target.name] == nil,
                      mentionsTargets(target.key, bound: bound).isEmpty,
                      mentionsTargets(valueExpression, bound: bound)
                          .isSubset(of: Set(assignment.keys)),
                      let current = environment[target.name]
                else { continue }
                let key = try evaluateLeaf(
                    target.key, environment: environment, bound: bound,
                    assignment: assignment, depth: depth)
                let value = try evaluateLeaf(
                    valueExpression, environment: environment,
                    bound: bound, assignment: assignment, depth: depth)
                let updated: Value?
                switch current {
                case .dictionary(var entries):
                    if let index = entries.firstIndex(where: {
                        valuesEqual($0.key, key)
                    }) {
                        entries[index] = DictionaryEntry(
                            key: entries[index].key, value: value)
                    } else {
                        entries.append(DictionaryEntry(
                            key: key, value: value))
                    }
                    updated = .dictionary(entries)
                case .array(var elements):
                    if case .int(let index) = key,
                       elements.indices.contains(index - 1) {
                        elements[index - 1] = value
                        updated = .array(elements)
                    } else {
                        updated = nil
                    }
                default:
                    updated = nil
                }
                guard let updated else { continue }
                var extended = assignment
                extended[target.name] = updated
                return [extended]
            }
            return nil
        case .membership, .subsetEq:
            guard let name = targetVariable(left) else { return nil }
            if assignment[name] != nil {
                return try solveLeaf(
                    expression, environment: environment, bound: bound,
                    assignment: assignment, domains: domains, depth: depth
                )
            }
            // Enumerate from the set itself; a context domain from
            // the spine (bounds, another membership) filters it.
            // The set may read other primed variables
            // (`y' \in 1..2 /\ x' \in 1..y'`): enumerate those
            // first, then generate from the evaluated set.
            let mentions = mentionsTargets(right, bound: bound)
            let unassigned = mentions
                .filter { assignment[$0] == nil && $0 != name }
            if !mentions.isEmpty {
                let seeds = try enumerate(
                    Array(unassigned), assignment: assignment,
                    domains: domains, line: expression.line, column: expression.column
                )
                let expanded = expandCallsMentioningTargets(
                    right, bound: bound, depth: depth)
                var result: [[String: Value]] = []
                for seed in seeds {
                    let setValue = try evaluateExpandedLeaf(
                        expanded, environment: environment,
                        assignment: seed, depth: depth
                    )
                    var elements = try setElements(
                        of: setValue, context: "'\(display(name))'"
                    )
                    if binaryOperator == .subsetEq {
                        guard elements.count <= 20 else {
                            throw TLAError.evaluation(
                                message: "SUBSET domain of "
                                    + "'\(display(name))' is too "
                                    + "large to enumerate"
                            )
                        }
                        var subsets: [[Value]] = [[]]
                        for element in elements {
                            subsets += subsets.map { $0 + [element] }
                        }
                        elements = subsets.map {
                            .set(canonicalSetElements($0))
                        }
                    }
                    for element in elements {
                        if let domain = domains[name],
                           case .values(let allowed) = domain,
                           !allowed.contains(where: {
                               valuesEqual($0, element)
                           }) {
                            continue
                        }
                        var extended = seed
                        extended[name] = element
                        result.append(extended)
                    }
                    try spend(result.count)
                }
                return deduplicated(result)
            }
            let spine = collectDomains(
                [expression], environment: environment, bound: bound,
                depth: depth
            )
            var merged = domains
            if let domain = spine[name] {
                merged[name] = intersect(merged[name], domain)
            }
            return try enumerate(
                [name], assignment: assignment, domains: merged,
                line: expression.line, column: expression.column
            )
        default:
            return nil
        }
    }

    private mutating func assignTarget(
        _ name: String,
        from valueExpression: Expr,
        expression: Expr,
        environment: Environment,
        bound: Set<String>,
        assignment: [String: Value],
        domains: [String: Domain],
        depth: Int
    ) throws(TLAError) -> [[String: Value]] {
        if assignment[name] != nil {
            return try solveLeaf(
                expression, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth
            )
        }
        let mentions = mentionsTargets(valueExpression, bound: bound)
        let unassigned = mentions
            .filter { assignment[$0] == nil && $0 != name }
        if mentions.contains(name) {
            // x' = x' + 1: only candidate enumeration can decide.
            return try solveLeaf(
                expression, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth
            )
        }
        let seeds = try enumerate(
            Array(unassigned), assignment: assignment, domains: domains,
            line: expression.line, column: expression.column
        )
        let expanded = expandCallsMentioningTargets(
            valueExpression, bound: bound, depth: depth)
        var result: [[String: Value]] = []
        for seed in seeds {
            let value = try evaluateExpandedLeaf(
                expanded, environment: environment,
                assignment: seed, depth: depth
            )
            var extended = seed
            extended[name] = value
            result.append(extended)
        }
        return deduplicated(result)
    }

    private mutating func assignTuple(
        _ names: [String],
        from valueExpression: Expr,
        expression: Expr,
        environment: Environment,
        bound: Set<String>,
        assignment: [String: Value],
        domains: [String: Domain],
        depth: Int
    ) throws(TLAError) -> [[String: Value]] {
        if names.contains(where: { assignment[$0] != nil }) {
            return try solveLeaf(
                expression, environment: environment, bound: bound,
                assignment: assignment, domains: domains, depth: depth
            )
        }
        let unassigned = mentionsTargets(valueExpression, bound: bound)
            .filter { assignment[$0] == nil }
        let seeds = try enumerate(
            Array(unassigned), assignment: assignment, domains: domains,
            line: expression.line, column: expression.column
        )
        let expanded = expandCallsMentioningTargets(
            valueExpression, bound: bound, depth: depth)
        var result: [[String: Value]] = []
        for seed in seeds {
            let value = try evaluateExpandedLeaf(
                expanded, environment: environment,
                assignment: seed, depth: depth
            )
            guard case .array(let elements) = value,
                  elements.count == names.count else {
                continue
            }
            var extended = seed
            for (name, element) in zip(names, elements) {
                extended[name] = element
            }
            result.append(extended)
        }
        return deduplicated(result)
    }

    private mutating func solveLeaf(
        _ expression: Expr,
        environment: Environment,
        bound: Set<String>,
        assignment: [String: Value],
        domains: [String: Domain],
        depth: Int
    ) throws(TLAError) -> [[String: Value]] {
        let unassigned = mentionsTargets(expression, bound: bound)
            .filter { assignment[$0] == nil }
        let candidates = try enumerate(
            Array(unassigned), assignment: assignment, domains: domains,
            line: expression.line, column: expression.column
        )
        let expanded = expandCallsMentioningTargets(
            expression, bound: bound, depth: depth)
        var result: [[String: Value]] = []
        for candidate in candidates {
            let value = try evaluateExpandedLeaf(
                expanded, environment: environment,
                assignment: candidate, depth: depth
            )
            guard case .bool(let holds) = value else {
                throw TLAError.evaluation(
                    message: "expected a boolean expression in "
                        + (primed ? "the action" : "Init")
                        + ", got \(value)"
                )
            }
            if holds { result.append(candidate) }
        }
        return result
    }

    /// Evaluates an expression with target occurrences replaced by
    /// their assigned values. Operator calls whose bodies mention
    /// targets are expanded first, since substitution cannot reach
    /// inside a definition.
    private func evaluateLeaf(
        _ expression: Expr,
        environment: Environment,
        bound: Set<String>,
        assignment: [String: Value],
        depth: Int
    ) throws(TLAError) -> Value {
        try evaluateExpandedLeaf(
            expandCallsMentioningTargets(
                expression, bound: bound, depth: depth),
            environment: environment, assignment: assignment,
            depth: depth)
    }

    /// `evaluateLeaf` over an already-expanded expression:
    /// the expansion does not depend on the candidate
    /// assignment, so candidate loops hoist it instead of
    /// re-expanding (and re-asking mentions) per candidate
    /// (slice 126).
    private func evaluateExpandedLeaf(
        _ expanded: Expr,
        environment: Environment,
        assignment: [String: Value],
        depth: Int
    ) throws(TLAError) -> Value {
        let substituted = substitutingTargets(expanded, assignment: assignment)
        var leafEnvironment = environment
        if !primed {
            // Operator bodies may read the initial variables plainly.
            for (name, value) in assignment { leafEnvironment[name] = value }
        }
        return try evaluate(
            substituted, environment: leafEnvironment,
            operators: operators, depth: depth, variables: variables
        )
    }

    private func expandCallsMentioningTargets(
        _ expression: Expr, bound: Set<String>, depth: Int
    ) -> Expr {
        guard depth < 100 else { return expression }
        if let expanded = try? expand(
            expression, environment: [:], bound: bound, depth: depth
        ) {
            // Each side's mentions computed once: asking
            // again per condition re-expanded every
            // definition in the tree per layer (slice 123).
            let expandedMentions = mentionsTargets(
                expanded, bound: bound)
            let mentions = mentionsTargets(
                expression, bound: bound)
            // Only expand when targets are involved; plain calls
            // evaluate through the operator table as usual.
            if !expandedMentions.isEmpty || !mentions.isEmpty,
               expandedMentions != mentions
                || expanded.kind != expression.kind {
                return expandCallsMentioningTargets(
                    expanded, bound: bound, depth: depth + 1
                )
            }
        }
        return expression
    }

    // MARK: Enumeration

    private mutating func enumerate(
        _ names: [String],
        assignment: [String: Value],
        domains: [String: Domain],
        line: Int, column: Int = 0
    ) throws(TLAError) -> [[String: Value]] {
        var assignments = [assignment]
        // Index map built once: the comparator's linear
        // firstIndex scans showed in TestGraphs' fairness
        // profile.
        let variableOrder = Dictionary(
            variables.enumerated().map { ($0.element, $0.offset) },
            uniquingKeysWith: { first, _ in first })
        for name in names.sorted(by: {
            (variableOrder[$0] ?? 0) < (variableOrder[$1] ?? 0)
        }) {
            guard let domain = domains[name] else {
                throw TLAError.evaluation(
                    message: "cannot determine a finite domain for "
                        + "'\(display(name))'; constrain it with "
                        + "'\(display(name)) \\in S' for a finite set S, "
                        + "an equality, or two-sided bounds"
                )
            }
            switch domain {
            case .failure(let error):
                throw error
            case .values(let values):
                assignments = assignments.flatMap { current in
                    values.map { value in
                        var extended = current
                        extended[name] = value
                        return extended
                    }
                }
                try spend(assignments.count)
            }
        }
        return assignments
    }

    private mutating func spend(_ count: Int) throws(TLAError) {
        budget -= count
        guard budget >= 0 else {
            throw TLAError.evaluation(
                message: "candidate enumeration for "
                    + (primed ? "the action" : "Init")
                    + " is too large (over 1,000,000 combinations)"
            )
        }
    }

    private func deduplicated(
        _ assignments: [[String: Value]]
    ) -> [[String: Value]] {
        // The common conjunction step carries one
        // assignment: hashing its values into a set
        // (and sorting its keys) per conjunct per
        // successor was YoYoAllGraphs' Hasher profile
        // (slice 140). The extras are only sorted
        // when the assignment actually holds a name
        // outside the variables.
        if assignments.count <= 1 { return assignments }
        var seen: Set<[Value]> = []
        var result: [[String: Value]] = []
        for assignment in assignments {
            var present = 0
            var key = variables.map { name -> Value in
                if let value = assignment[name] {
                    present += 1
                    return value
                }
                return .modelValue("\u{1}unassigned")
            }
            if present < assignment.count {
                key += assignment.keys.sorted()
                    .filter { !variables.contains($0) }
                    .map { assignment[$0]! }
            }
            if seen.insert(key).inserted { result.append(assignment) }
        }
        return result
    }

    private func containsEnabled(_ expression: Expr) -> Bool {
        expression.containsEnabled
    }

    // MARK: Target occurrences

    /// The variable a rewritten target occurrence names, when the
    /// expression is exactly that occurrence.
    private func targetVariable(_ expression: Expr) -> String? {
        guard case .identifier(let key) = expression.kind else { return nil }
        return targetName(ofKey: key)
    }

    private func tupleTargets(_ expression: Expr) -> [String]? {
        guard case .arrayLiteral(let elements) = expression.kind,
              !elements.isEmpty else { return nil }
        var names: [String] = []
        for element in elements {
            guard let name = targetVariable(element) else { return nil }
            names.append(name)
        }
        return names
    }

    /// Target variables mentioned, expanding operator definitions
    /// (a definition body may mention primed variables the call
    /// site does not spell). Top-level asks (depth 0, the
    /// only depth callers outside this walk use) are
    /// cached by expression identity on the shared
    /// mentions cache (slice 138); the recursive
    /// expansion ask below starts from a depth the
    /// answer depends on, so it walks as before.
    private func mentionsTargets(
        _ expression: borrowing Expr,
        bound: borrowing Set<String>, depth: Int = 0
    ) -> Set<String> {
        guard depth < 100 else { return [] }
        if depth == 0 {
            let key = MentionsCache.ExpansionKey(
                expression: expression.identityToken,
                boundIDs: bound.map {
                    NameInterner.id(for: $0)
                }.sorted(),
                variablesFingerprint: variablesFingerprint,
                primed: primed,
                fingerprintFirst: operatorFingerprint.0,
                fingerprintSecond: operatorFingerprint.1)
            if let cached = mentionsCache.targetMentions(
                for: key)
            {
                return cached
            }
            let mentions = mentionsTargetsUncached(
                expression, bound: bound, depth: depth)
            mentionsCache.storeTargetMentions(
                mentions, retained: copy expression,
                for: key)
            return mentions
        }
        return mentionsTargetsUncached(
            expression, bound: bound, depth: depth)
    }

    private func mentionsTargetsUncached(
        _ expression: borrowing Expr,
        bound: borrowing Set<String>, depth: Int
    ) -> Set<String> {
        // Definition references and calls are handled by
        // the walk itself, through the per-definition
        // cache; the other expandable shapes (LET, label,
        // subexpression, function application) expand one
        // layer here as before.
        switch expression.kind {
        case .identifier, .functionCall:
            break
        default:
            if let expanded = try? expand(
                expression, environment: [:], bound: bound, depth: depth
            ), expanded != expression {
                return mentionsTargets(
                    expanded, bound: bound, depth: depth + 1)
            }
        }
        var expanding: Set<Int> = []
        var used: Set<Int> = []
        var callUsed = false
        var fellBack = false
        var referenced: Set<Int> = []
        var reach = 0
        // The walk compares interned ids: bound,
        // tracked, expanding, and referenced were
        // string sets hashed at every node before
        // (slice 133).
        var bound = Set(bound.map { NameInterner.id(for: $0) })
        var mentions: Set<String> = []
        let tables = mentionTables
            ?? mentionsCache.mentionTables(for: variables)
        mentionsWalk(
            expression, bound: &bound, depth: depth,
            expanding: &expanding, tracked: [],
            used: &used, callUsed: &callUsed,
            fellBack: &fellBack, referenced: &referenced,
            reach: &reach,
            relevantBloom: mentionsCache.relevantBloom(
                variables: variables, operators: operators,
                fingerprint: operatorFingerprint,
                tracked: []),
            variableIDs: tables.variableIDs,
            targetNames: tables.targetNames,
            into: &mentions)
        return mentions
    }

    /// The mention walk, accumulating into `mentions`:
    /// building and unioning a fresh set at every node,
    /// and copying the bound set at every binder, was a
    /// measurable share of the YoYoAllGraphs profile
    /// (slice 130). The bound set is trailed instead:
    /// binder names are inserted for the body walk and
    /// removed after, restoring the caller's set.
    /// `tracked` names are the parameters of the
    /// definition whose cache entry is being computed:
    /// identifier and member-base reads of them land in
    /// `used`, a call through one sets `callUsed`
    /// (substitution would transform that call only for
    /// a lambda or definition argument, so such a
    /// definition is not cached), and any expansion that
    /// could not use the cache sets `fellBack` (its
    /// result may depend on the expansion context, so
    /// the enclosing entry is not cached either).
    private func mentionsWalk(
        _ expr: borrowing Expr,
        bound: inout Set<Int>,
        depth: Int,
        expanding: inout Set<Int>,
        tracked: borrowing Set<Int>,
        used: inout Set<Int>,
        callUsed: inout Bool,
        fellBack: inout Bool,
        referenced: inout Set<Int>,
        reach: inout Int,
        relevantBloom: UInt64,
        variableIDs: Set<Int>,
        targetNames: [Int: String],
        into mentions: inout Set<String>
    ) {
        reach = max(reach, depth)
        if expr.nameBloom & relevantBloom == 0 {
            return
        }
        // A definition mentioned inside a larger
        // expression (`{FALSE, terminated}` in
        // SyncTerminationDetection's Init) may read
        // targets its call site does not spell. A
        // recursive definition is expanded once: the
        // targets its body reads are already counted,
        // and expanding the recursive call again would
        // duplicate its arguments at every level
        // (Sum(f, S) with S copied into the CHOOSE
        // domain and the recursive call).
        let definition: (id: Int, box: OperatorBox)?
        switch expr.kind {
        case .identifier:
            if !bound.contains(expr.nameID),
               !tracked.contains(expr.nameID),
               !variableIDs.contains(expr.nameID),
               let found = operators.box(id: expr.nameID),
               found.parameterCount == 0,
               found.operatorParameterArities.isEmpty {
                definition = (expr.nameID, found)
            } else {
                definition = nil
            }
        case .functionCall(_, let arguments):
            if !bound.contains(expr.nameID),
               !tracked.contains(expr.nameID),
               let found = operators.box(id: expr.nameID),
               found.parameterCount == arguments.count,
               found.operatorParameterArities.isEmpty {
                definition = (expr.nameID, found)
            } else {
                definition = nil
            }
        default:
            definition = nil
        }
        if depth < 100, let definition {
            referenced.insert(definition.id)
            if expanding.contains(definition.id) {
                fellBack = true
            } else if bound.isDisjoint(with: variableIDs),
                      let entry = definitionMentions(
                          definition.box,
                          expanding: &expanding),
                      bound.isDisjoint(
                          with: entry.referencedDefinitions),
                      depth + entry.reach < 100 {
                // The body's mentions plus the arguments
                // for the parameters the body actually
                // reads: expanding and substituting the
                // whole call per ask, then walking the
                // rebuilt tree, was the remaining-timeout
                // profile's dominant cost (slice 126). An
                // argument for an unread parameter is not
                // mentioned, exactly as substitution
                // dropping it decided before.
                mentions.formUnion(entry.mentions)
                if case .functionCall(_, let arguments) = expr.kind {
                    for (parameter, argument) in zip(
                        definition.box.value.parameters, arguments
                    ) where entry.usedParameters.contains(parameter.nameID) {
                        mentionsWalk(
                            argument.value, bound: &bound,
                            depth: depth + 1,
                            expanding: &expanding,
                            tracked: tracked, used: &used,
                            callUsed: &callUsed,
                            fellBack: &fellBack, referenced: &referenced,
                            reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
                    }
                }
                reach = max(reach, depth + entry.reach)
                return
            } else {
                // Uncacheable, or a binder shadowing a
                // variable (the body's target rewriting
                // then depends on the call site's bound
                // set): expand and walk as before.
                fellBack = true
                if let expanded = try? expand(
                    expr, environment: [:],
                    bound: Set(bound.map {
                        NameInterner.name(for: $0)
                    }),
                    depth: depth),
                   expanded != expr {
                    expanding.insert(definition.id)
                    mentionsWalk(
                        expanded, bound: &bound, depth: depth + 1,
                        expanding: &expanding, tracked: tracked,
                        used: &used, callUsed: &callUsed,
                        fellBack: &fellBack, referenced: &referenced,
                        reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
                    expanding.remove(definition.id)
                    return
                }
            }
        }
        switch expr.kind {
        case .identifier:
            if tracked.contains(expr.nameID),
               !bound.contains(expr.nameID) {
                used.insert(expr.nameID)
            }
            if let name = targetNames[expr.nameID] {
                mentions.insert(name)
            }
        case .functionCall(_, let arguments):
            if tracked.contains(expr.nameID),
               !bound.contains(expr.nameID) {
                callUsed = true
            }
            for argument in arguments {
                mentionsWalk(
                    argument.value, bound: &bound, depth: depth + 1,
                    expanding: &expanding, tracked: tracked,
                    used: &used, callUsed: &callUsed,
                    fellBack: &fellBack, referenced: &referenced,
                    reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
            }
        case .memberAccess(let typeName, _):
            if let typeName {
                let id = NameInterner.id(for: typeName)
                if tracked.contains(id), !bound.contains(id) {
                    used.insert(id)
                }
            }
        case .enabled(let inner):
            // Inner primes are bound by the inner ENABLED; in
            // Init mode plain variables inside still read the
            // initial state being solved for.
            if !primed {
                mentionsWalk(
                    inner, bound: &bound, depth: depth + 1,
                    expanding: &expanding, tracked: tracked,
                    used: &used, callUsed: &callUsed,
                    fellBack: &fellBack, referenced: &referenced,
                    reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
            }
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            for binder in binders {
                mentionsWalk(
                    binder.domain, bound: &bound, depth: depth + 1,
                    expanding: &expanding, tracked: tracked,
                    used: &used, callUsed: &callUsed,
                    fellBack: &fellBack, referenced: &referenced,
                    reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
            }
            var inserted: [Int] = []
            for binder in binders {
                for id in binder.boundNameIDs
                where bound.insert(id).inserted {
                    inserted.append(id)
                }
            }
            mentionsWalk(
                body, bound: &bound, depth: depth + 1,
                expanding: &expanding, tracked: tracked,
                used: &used, callUsed: &callUsed,
                fellBack: &fellBack, referenced: &referenced,
                reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
            for id in inserted { bound.remove(id) }
        case .setBuilder(let element, let binders, let predicate):
            for binder in binders {
                mentionsWalk(
                    binder.domain, bound: &bound, depth: depth + 1,
                    expanding: &expanding, tracked: tracked,
                    used: &used, callUsed: &callUsed,
                    fellBack: &fellBack, referenced: &referenced,
                    reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
            }
            var inserted: [Int] = []
            for binder in binders {
                for id in binder.boundNameIDs
                where bound.insert(id).inserted {
                    inserted.append(id)
                }
            }
            mentionsWalk(
                element, bound: &bound, depth: depth + 1,
                expanding: &expanding, tracked: tracked,
                used: &used, callUsed: &callUsed,
                fellBack: &fellBack, referenced: &referenced,
                reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
            if let predicate {
                mentionsWalk(
                    predicate, bound: &bound, depth: depth + 1,
                    expanding: &expanding, tracked: tracked,
                    used: &used, callUsed: &callUsed,
                    fellBack: &fellBack, referenced: &referenced,
                    reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
            }
            for id in inserted { bound.remove(id) }
        case .choose(let binder, let body):
            mentionsWalk(
                binder.domain, bound: &bound, depth: depth + 1,
                expanding: &expanding, tracked: tracked,
                used: &used, callUsed: &callUsed,
                fellBack: &fellBack, referenced: &referenced,
                reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
            var inserted: [Int] = []
            for id in binder.boundNameIDs
            where bound.insert(id).inserted {
                inserted.append(id)
            }
            mentionsWalk(
                body, bound: &bound, depth: depth + 1,
                expanding: &expanding, tracked: tracked,
                used: &used, callUsed: &callUsed,
                fellBack: &fellBack, referenced: &referenced,
                reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
            for id in inserted { bound.remove(id) }
        case .letIn(let bindings, let body):
            var inserted: [Int] = []
            for binding in bindings
            where bound.insert(binding.nameID).inserted {
                inserted.append(binding.nameID)
            }
            for binding in bindings {
                var insertedParameters: [Int] = []
                for id in binding.parameterIDs
                where bound.insert(id).inserted {
                    insertedParameters.append(id)
                }
                mentionsWalk(
                    binding.value, bound: &bound, depth: depth + 1,
                    expanding: &expanding, tracked: tracked,
                    used: &used, callUsed: &callUsed,
                    fellBack: &fellBack, referenced: &referenced,
                    reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
                for id in insertedParameters {
                    bound.remove(id)
                }
            }
            mentionsWalk(
                body, bound: &bound, depth: depth + 1,
                expanding: &expanding, tracked: tracked,
                used: &used, callUsed: &callUsed,
                fellBack: &fellBack, referenced: &referenced,
                reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
            for id in inserted { bound.remove(id) }
        case .lambda(let parameters, let body):
            var inserted: [Int] = []
            for parameter in parameters {
                let id = NameInterner.id(for: parameter)
                if bound.insert(id).inserted {
                    inserted.append(id)
                }
            }
            mentionsWalk(
                body, bound: &bound, depth: depth + 1,
                expanding: &expanding, tracked: tracked,
                used: &used, callUsed: &callUsed,
                fellBack: &fellBack, referenced: &referenced,
                reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
            for id in inserted { bound.remove(id) }
        case .actionBox(let body, _, _), .actionDiamond(let body, _):
            mentionsWalk(
                body, bound: &bound, depth: depth + 1,
                expanding: &expanding, tracked: tracked,
                used: &used, callUsed: &callUsed,
                fellBack: &fellBack, referenced: &referenced,
                reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
        case .fairness(_, _, let action):
            mentionsWalk(
                action, bound: &bound, depth: depth + 1,
                expanding: &expanding, tracked: tracked,
                used: &used, callUsed: &callUsed,
                fellBack: &fellBack, referenced: &referenced,
                reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
        default:
            _ = forEachExpressionChild(of: expr) { child in
                mentionsWalk(
                    child, bound: &bound, depth: depth + 1,
                    expanding: &expanding, tracked: tracked,
                    used: &used, callUsed: &callUsed,
                    fellBack: &fellBack, referenced: &referenced,
                    reach: &reach, relevantBloom: relevantBloom,
            variableIDs: variableIDs,
            targetNames: targetNames,
            into: &mentions)
                return true
            }
        }
    }

    /// A definition's cached target mentions, computing
    /// them from the target-rewritten body with its
    /// parameters bound. Nil when the mentions depend on
    /// the expansion context (see `MentionsCache`): the
    /// caller then expands and walks as before, and the
    /// nil is remembered so the computation is not
    /// repeated.
    private func definitionMentions(
        _ box: OperatorBox,
        expanding: inout Set<Int>
    ) -> MentionsCache.Entry? {
        let key = MentionsCache.EntryKey(
            box: ObjectIdentifier(box),
            variablesFingerprint: variablesFingerprint,
            primed: primed,
            fingerprintFirst: operatorFingerprint.0,
            fingerprintSecond: operatorFingerprint.1)
        if let cached = mentionsCache.entry(for: key) {
            return cached
        }
        let definition = box.value
        let parameters = Set(
            definition.parameters.map(\.nameID))
        let body = rewrittenDefinitionBody(
            box, boundIDs: parameters)
        var used: Set<Int> = []
        var callUsed = false
        var fellBack = false
        var referenced: Set<Int> = []
        var reach = 0
        expanding.insert(definition.nameID)
        // The parameters are free reads of the body, so
        // the walk starts with nothing bound; `tracked`
        // shadows definition expansion for a parameter
        // sharing a definition's name, as substitution
        // replacing the parameter would.
        var bound: Set<Int> = []
        var mentions: Set<String> = []
        let tables = mentionTables
            ?? mentionsCache.mentionTables(for: variables)
        mentionsWalk(
            body, bound: &bound, depth: 0,
            expanding: &expanding, tracked: parameters,
            used: &used, callUsed: &callUsed,
            fellBack: &fellBack, referenced: &referenced,
            reach: &reach,
            relevantBloom: mentionsCache.relevantBloom(
                variables: variables, operators: operators,
                fingerprint: operatorFingerprint,
                tracked: parameters),
            variableIDs: tables.variableIDs,
            targetNames: tables.targetNames,
            into: &mentions)
        expanding.remove(definition.nameID)
        guard !callUsed, !fellBack else {
            mentionsCache.store(nil, for: key)
            return nil
        }
        let entry = MentionsCache.Entry(
            mentions: mentions, usedParameters: used,
            referencedDefinitions: referenced, reach: reach)
        mentionsCache.store(entry, for: key)
        return entry
    }

    private func substitutingTargets(
        _ expression: Expr, assignment: [String: Value]
    ) -> Expr {
        let keyIDs = mentionsCache.targetKeyIDs(
            for: variables)
        return substitutingByIDEntry(
            expression,
            assignments: assignment.map {
                (
                    name: targetKey($0.key),
                    id: keyIDs[$0.key]
                        ?? NameInterner.id(
                            for: targetKey($0.key)),
                    value: Expr(
                        .literal($0.value),
                        line: expression.line,
                        column: expression.column))
            }
        )
    }

    /// A definition's target-rewritten body under a
    /// bound set, cached on the operator table: the
    /// same expansion recurs at every successor, and
    /// rewriting rebuilt the body tree each time.
    private func rewrittenDefinitionBody(
        _ box: OperatorBox, boundIDs: Set<Int>
    ) -> Expr {
        let key = MentionsCache.RewrittenKey(
            box: ObjectIdentifier(box),
            variablesFingerprint: variablesFingerprint,
            primed: primed,
            fingerprintFirst: operatorFingerprint.0,
            fingerprintSecond: operatorFingerprint.1,
            boundIDs: boundIDs.sorted())
        if let cached = mentionsCache.rewrittenBody(for: key) {
            return cached
        }
        let body = rewriteTargets(
            box.value.expression, boundIDs: boundIDs)
        mentionsCache.storeRewrittenBody(body, for: key)
        return body
    }

    // MARK: Definition expansion

    /// Expands a definition reference or call, and LET bindings,
    /// one layer, rewriting target occurrences in the body.
    private func expand(
        _ expression: Expr,
        environment: Environment,
        bound: Set<String>,
        depth: Int
    ) throws(TLAError) -> Expr {
        guard depth < 200 else {
            throw TLAError.evaluation(
                message: "definition expansion is too deep (recursive definition?)"
            )
        }
        switch expression.kind {
        case .identifier(let name):
            guard !bound.contains(name),
                  environment.value(forID: expression.nameID) == nil,
                  !variables.contains(name),
                  let definition = operators.box(
                      id: expression.nameID),
                  definition.parameterCount == 0,
                  definition.operatorParameterArities.isEmpty
            else {
                return expression
            }
            return rewrittenDefinitionBody(
                definition,
                boundIDs: Set(bound.map {
                    NameInterner.id(for: $0)
                }))
        case .functionCall(let name, let arguments):
            guard !bound.contains(name),
                  let definition = operators.box(
                      id: expression.nameID),
                  definition.parameterCount == arguments.count,
                  definition.operatorParameterArities.isEmpty
            else {
                return expression
            }
            let body = rewrittenDefinitionBody(
                definition,
                boundIDs: Set(bound.map {
                    NameInterner.id(for: $0)
                }).union(definition.value.parameters.map(\.nameID))
            )
            // The same call site expands at every
            // successor with the same argument trees;
            // substitution is a pure function of the
            // body and assignment trees (slice 136).
            let substitutionKey =
                MentionsCache.SubstitutionKey(
                    body: body.identityToken,
                    assignmentIDs: definition.value.parameters
                        .map(\.nameID),
                    values: arguments.map {
                        $0.value.identityToken
                    })
            if let cached = mentionsCache.substitution(
                for: substitutionKey)
            {
                return cached
            }
            let substituted = substitutingByIDEntry(
                body,
                assignments: zip(
                    definition.value.parameters,
                    arguments.map(\.value)
                ).map {
                    (
                        name: $0.0.name, id: $0.0.nameID,
                        value: $0.1)
                }
            )
            mentionsCache.storeSubstitution(
                substituted,
                retained: [body] + arguments.map(\.value),
                for: substitutionKey)
            return substituted
        case .tlaIndex(let base, let key):
            // ENABLED F[1] with F == [i \in 1..2 |-> x' = i]:
            // applying the lambda runs its body as an action.
            // In Init the same shape is not a generator: the
            // body reads the unassigned x and fails, as in TLC.
            guard primed else { return expression }
            var constructor = base
            if case .identifier(let name) = base.kind,
               !bound.contains(name),
               let definition = operators[base.nameID],
               definition.parameters.isEmpty {
                constructor = definition.expression
            }
            guard case .functionConstructor(let binders, let body)
                    = constructor.kind,
                  binders.count == 1,
                  binders[0].tupleNames == nil else {
                return expression
            }
            // A key outside the lambda domain fails, as in
            // TLC's getFcnContext; substitution alone would
            // happily assign x' = 3 for F[3] over 1..2.
            var checkEnvironment = environment
            var checkOperators = operators
            if let keyValue = try? evaluate(
                key, environment: &checkEnvironment,
                operators: &checkOperators, depth: depth,
                variables: variables),
               let member = try? isMember(
                keyValue, ofSetExpression: binders[0].domain,
                environment: &checkEnvironment,
                operators: &checkOperators, depth: depth,
                variables: variables),
               !member {
                throw TLAError.evaluation(
                    message: "function applied outside its domain "
                        + "at \(keyValue)")
            }
            let rewritten = rewriteTargets(
                body, bound: bound.union([binders[0].name]))
            return substituting(
                rewritten,
                assignments: [(name: binders[0].name, value: key)])
        case .letIn(let bindings, let body):
            // LET folding is state-independent and
            // recurred at every successor (slice 136).
            let expansionKey = MentionsCache.ExpansionKey(
                expression: expression.identityToken,
                boundIDs: bound.map {
                    NameInterner.id(for: $0)
                }.sorted(),
                variablesFingerprint: variablesFingerprint,
                primed: primed,
                fingerprintFirst: operatorFingerprint.0,
                fingerprintSecond: operatorFingerprint.1)
            if let cached = mentionsCache.letExpansion(
                for: expansionKey)
            {
                return cached
            }
            // Recursive bindings stay as a LET (see
            // TLALowering.expanded): substituting them
            // would unbind their inner references.
            let bindingNames = Set(bindings.map(\.name))
            let parameterless = bindings
                .filter {
                    $0.parameters.isEmpty
                        && $0.operatorParameters.isEmpty
                        && !letBindingIsRecursive(
                            $0, among: bindingNames)
                }
                .map { binding in
                    TLALetBinding(
                        name: binding.name,
                        parameters: binding.parameters,
                        value: rewriteTargets(
                            binding.value,
                            bound: bound.union(bindings.map(\.name))))
                }
            let result = substitutingLetBindings(
                body, bindings: parameterless)
            // A parameterized value may read a parameterless
            // binding (YoYo's senders reads downMsgs): fold
            // those in too, or the registered operator's body
            // names a binding that no longer exists.
            let parameterized = bindings
                .filter {
                    !$0.parameters.isEmpty
                        || letBindingIsRecursive(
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
            let expanded: Expr
            if parameterized.isEmpty {
                expanded = result
            } else {
                // Parameterized LET operators register in
                // the operator table in solveRewritten, as
                // in evaluate(); the LET stays until then.
                expanded = Expr(
                    .letIn(
                        bindings: parameterized, body: result),
                    line: expression.line,
                    column: expression.column)
            }
            mentionsCache.storeLetExpansion(
                expanded, retained: expression,
                for: expansionKey)
            return expanded
        case .label(_, let body):
            return rewriteTargets(body, bound: bound)
        case .subexpression(let base, let selector):
            let selected = try selectSubexpression(
                base: base, selector: selector, operators: operators)
            return rewriteTargets(selected, bound: bound)
        case .subexpressionApply(let base, let arguments):
            let instantiated = try instantiateSubexpression(
                base: base, arguments: arguments, operators: operators)
            return rewriteTargets(instantiated, bound: bound)
        default:
            return expression
        }
    }

    // MARK: Rewriting target occurrences

    /// Rewrites target occurrences to `\u{1}name` identifiers:
    /// `x'` in an action predicate, plain `x` in Init. Shadowing
    /// binders, LET names, and lambda parameters are respected;
    /// subscript operands and (in an action) nested `ENABLED`
    /// bodies are not rewritten.
    private func rewriteTargets(
        _ expression: Expr, bound: Set<String>
    ) -> Expr {
        rewriteTargets(
            expression,
            boundIDs: Set(bound.map { NameInterner.id(for: $0) }))
    }

    /// The rewrite walk by interned id: bound and
    /// variable membership hashed name strings at
    /// every prime and identifier before (slice 133).
    private func rewriteTargets(
        _ expression: Expr, boundIDs: Set<Int>
    ) -> Expr {
        // Prune subtrees the rewrite cannot change: in an
        // action only a prime starts a rewrite, in Init
        // only a variable read does. The summary proves
        // absence without walking the subtree, which was
        // rebuilt whole per definition expansion
        // (slice 122).
        let variableBloom = mentionsCache.bloom(for: variables)
        let variableIDs = mentionsCache.variableIDs(
            for: variables)
        let variablePairs = mentionsCache.variablePairs(
            for: variables)
        let dollarZero = NameInterner.id(for: "$0")
        func rewrite(_ expr: Expr, _ bound: Set<Int>) -> Expr {
            if primed {
                if !expr.containsPrime { return expr }
            } else if expr.nameBloom & variableBloom == 0 {
                return expr
            }
            switch expr.kind {
            case .prime(let inner):
                if primed, case .identifier(let name) = inner.kind,
                   variableIDs.contains(inner.nameID),
                   !bound.contains(inner.nameID) {
                    return Expr(.identifier(targetKey(name)), line: expr.line, column: expr.column)
                }
                if primed, case .identifier = inner.kind,
                   !bound.contains(inner.nameID),
                   let definition = operators[inner.nameID],
                   definition.parameters.isEmpty {
                    // V' where V == x: prime of a definition.
                    let expanded = rewriteTargets(
                        definition.expression, boundIDs: bound
                    )
                    if let target = targetVariable(expanded) {
                        return Expr(
                            .identifier(targetKey(target)), line: expr.line, column: expr.column
                        )
                    }
                    // C' where C == 3 is 3; V' where V == x + 1
                    // reads the next x. Prime distributes over
                    // the definition body.
                    if containsEnabled(expanded) {
                        return Expr(.prime(expanded), line: expr.line, column: expr.column)
                    }
                    return substitutingByIDEntry(
                        expanded,
                        assignments: variablePairs
                            .filter { !bound.contains($0.id) }
                            .map {
                                (
                                    name: $0.name, id: $0.id,
                                    value: Expr(
                                        .identifier(
                                            targetKey($0.name)),
                                        line: expr.line,
                                        column: expr.column
                                    ))
                            }
                    )
                }
                if primed {
                    // Prime distributes: (<<x, y>>)' reads the
                    // next values, C' is C, Inc(x)' is Inc of the
                    // next x. Plain variables become targets.
                    // ENABLED inside is a state predicate whose
                    // prime is not this distribution; keep it.
                    if containsEnabled(inner) {
                        return Expr(
                            .prime(rewrite(inner, bound)), line: expr.line, column: expr.column
                        )
                    }
                    return substitutingByIDEntry(
                        inner,
                        assignments: variablePairs
                            .filter { !bound.contains($0.id) }
                            .map {
                                (
                                    name: $0.name, id: $0.id,
                                    value: Expr(
                                        .identifier(
                                            targetKey($0.name)),
                                        line: expr.line,
                                        column: expr.column
                                    ))
                            }
                    )
                }
                return Expr(.prime(rewrite(inner, bound)), line: expr.line, column: expr.column)
            case .identifier(let name):
                if !primed, variableIDs.contains(expr.nameID),
                   !bound.contains(expr.nameID) {
                    return Expr(.identifier(targetKey(name)), line: expr.line, column: expr.column)
                }
                return expr
            case .enabled(let inner):
                if primed { return expr }
                let rewritten = rewrite(inner, bound)
                if rewritten.isIdentical(to: inner) {
                    return expr
                }
                return Expr(
                    .enabled(rewritten), line: expr.line, column: expr.column
                )
            case .quantified(let isUniversal, let binders, let body):
                // A node whose children all come back
                // identical keeps itself instead of
                // allocating a fresh node (slice 134).
                let domains = binders.map {
                    rewrite($0.domain, bound)
                }
                let rewrittenBody = rewrite(
                    body,
                    bound.union(binders.flatMap(\.boundNameIDs)))
                if rewrittenBody.isIdentical(to: body),
                   zip(domains, binders).allSatisfy({
                       $0.isIdentical(to: $1.domain)
                   }) {
                    return expr
                }
                return Expr(.quantified(
                    isUniversal: isUniversal,
                    binders: zip(binders, domains).map {
                        $0.withDomain($1)
                    },
                    body: rewrittenBody
                ), line: expr.line, column: expr.column)
            case .setBuilder(let element, let binders, let predicate):
                let inner = bound.union(binders.flatMap(\.boundNameIDs))
                let domains = binders.map {
                    rewrite($0.domain, bound)
                }
                let rewrittenElement = rewrite(element, inner)
                let rewrittenPredicate = predicate.map {
                    rewrite($0, inner)
                }
                if rewrittenElement.isIdentical(to: element),
                   zip(domains, binders).allSatisfy({
                       $0.isIdentical(to: $1.domain)
                   }),
                   rewrittenPredicate?.isIdentical(
                       to: predicate ?? element) ?? true {
                    return expr
                }
                return Expr(.setBuilder(
                    element: rewrittenElement,
                    binders: zip(binders, domains).map {
                        $0.withDomain($1)
                    },
                    predicate: rewrittenPredicate
                ), line: expr.line, column: expr.column)
            case .functionConstructor(let binders, let body):
                let domains = binders.map {
                    rewrite($0.domain, bound)
                }
                let rewrittenBody = rewrite(
                    body,
                    bound.union(binders.flatMap(\.boundNameIDs)))
                if rewrittenBody.isIdentical(to: body),
                   zip(domains, binders).allSatisfy({
                       $0.isIdentical(to: $1.domain)
                   }) {
                    return expr
                }
                return Expr(.functionConstructor(
                    binders: zip(binders, domains).map {
                        $0.withDomain($1)
                    },
                    body: rewrittenBody
                ), line: expr.line, column: expr.column)
            case .choose(let binder, let body):
                let domain = rewrite(binder.domain, bound)
                let rewrittenBody = rewrite(
                    body, bound.union(binder.boundNameIDs))
                if domain.isIdentical(to: binder.domain),
                   rewrittenBody.isIdentical(to: body) {
                    return expr
                }
                return Expr(.choose(
                    binder: binder.withDomain(domain),
                    body: rewrittenBody
                ), line: expr.line, column: expr.column)
            case .letIn(let bindings, let body):
                let names = bound.union(bindings.map(\.nameID))
                let values = bindings.map { binding in
                    rewrite(
                        binding.value,
                        names.union(binding.parameterIDs))
                }
                let rewrittenBody = rewrite(body, names)
                if rewrittenBody.isIdentical(to: body),
                   zip(values, bindings).allSatisfy({
                       $0.isIdentical(to: $1.value)
                   }) {
                    return expr
                }
                return Expr(.letIn(
                    bindings: zip(bindings, values).map {
                        binding, value in
                        var copy = TLALetBinding(
                            name: binding.name,
                            parameters: binding.parameters,
                            value: value)
                        copy.operatorParameters =
                            binding.operatorParameters
                        return copy
                    },
                    body: rewrittenBody
                ), line: expr.line, column: expr.column)
            case .lambda(let parameters, let body):
                let rewrittenBody = rewrite(
                    body,
                    bound.union(parameters.map {
                        NameInterner.id(for: $0)
                    }))
                if rewrittenBody.isIdentical(to: body) {
                    return expr
                }
                return Expr(.lambda(
                    parameters: parameters,
                    body: rewrittenBody
                ), line: expr.line, column: expr.column)
            case .allSatisfy(let base, let predicate):
                // The element `$0` is bound by the closure;
                // the bound expression beside it is read in
                // the enclosing scope.
                let rewrittenBase = rewrite(base, bound)
                let rewrittenPredicate = rewrite(
                    predicate, bound.union([dollarZero]))
                if rewrittenBase.isIdentical(to: base),
                   rewrittenPredicate.isIdentical(to: predicate) {
                    return expr
                }
                return Expr(.allSatisfy(
                    base: rewrittenBase,
                    predicate: rewrittenPredicate
                ), line: expr.line, column: expr.column)
            case .actionBox(let body, let subscriptExpression, let isAlways):
                let rewrittenBody = rewrite(body, bound)
                if rewrittenBody.isIdentical(to: body) {
                    return expr
                }
                return Expr(.actionBox(
                    body: rewrittenBody,
                    subscript: subscriptExpression, isAlways: isAlways
                ), line: expr.line, column: expr.column)
            case .actionDiamond(let body, let subscriptExpression):
                let rewrittenBody = rewrite(body, bound)
                if rewrittenBody.isIdentical(to: body) {
                    return expr
                }
                return Expr(.actionDiamond(
                    body: rewrittenBody,
                    subscript: subscriptExpression
                ), line: expr.line, column: expr.column)
            case .fairness(let isStrong, let subscriptExpression, let action):
                let rewrittenAction = rewrite(action, bound)
                if rewrittenAction.isIdentical(to: action) {
                    return expr
                }
                return Expr(.fairness(
                    isStrong: isStrong, subscript: subscriptExpression,
                    action: rewrittenAction
                ), line: expr.line, column: expr.column)
            case .unchanged:
                // The operand lists variables; it is not a value
                // occurrence of them.
                return expr
            default:
                return rebuilding(expr) { rewrite($0, bound) }
            }
        }
        return rewrite(expression, boundIDs)
    }

    private func rebuilding(
        _ expression: Expr, _ transform: (Expr) -> Expr
    ) -> Expr {
        rebuildingExpression(expression, transform)
    }

    private func children(of expression: Expr) -> [Expr] {
        switch expression.kind {
        case .literal, .identifier, .memberAccess, .nilLiteral, .trap:
            return []
        case .unary(_, let inner), .unwrap(let inner), .tail(let inner),
             .prime(let inner), .unchanged(let inner),
             .always(let inner), .eventually(let inner),
             .enabled(let inner):
            return [inner]
        case .binary(_, let left, let right), .coalesce(let left, let right),
             .index(let left, let right), .append(let left, let right),
             .setInsert(let left, let right), .setRemove(let left, let right),
             .tlaIndex(let left, let right), .leadsTo(let left, let right),
             .functionSet(let left, let right):
            return [left, right]
        case .dictionaryLiteral(let entries):
            return entries.flatMap { [$0.key, $0.value] }
        case .dictionaryUpdate(let base, let key, let value),
             .arrayUpdate(let base, let key, let value):
            return [base, key, value]
        case .arrayLiteral(let elements), .setLiteral(let elements):
            return elements
        case .tupleLiteral(let elements):
            return elements.map(\.value)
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
}
