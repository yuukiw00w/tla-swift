/// Temporal proof: leads-to, eventually, and their
/// repetitions, discharged by proof obligations rather than
/// by exploring the state graph.
///
/// The rules are Lamport's WF1, its well-founded
/// generalisation, and SF1 for strong fairness. To prove
/// `R ~> S` under weak fairness on one action instance
/// `A`:
///
///     Inv /\ R /\ ~S => ENABLED <<A>>_vars
///     Inv /\ R /\ ~S /\ [Next]_vars => S' \/ R'
///     Inv /\ R /\ ~S /\ <<A>>_vars => S'
///
/// and, with a variant `v` (a natural-number ranking), the
/// last two weaken to `S' \/ (R' /\ v' <= v)` and
/// `S' \/ v' < v`, plus `Inv /\ R /\ ~S => v >= 0`. `Inv`
/// is the conjunction of the model's invariants, but only
/// once they have themselves been proved by induction;
/// otherwise the obligations stand without it. Each
/// obligation is a state or step implication discharged by
/// the same linear fragment (and optional SMT backend) as
/// invariant proving, with the same exact-verification
/// discipline: an obligation the fragment cannot decide is
/// unproven, never guessed.
///
/// Under strong fairness SF(A) the enabledness obligation
/// weakens (SF1): `A` need not stay enabled, only be
/// enabled infinitely often while `S` has not held, which
/// the prover takes as a further leads-to obligation
/// `R /\ ~S ~> ENABLED <<A>>_vars \/ S`, discharged by
/// the same WF1/variant chain (strong fairness itself is
/// not reused inside that premise, so the search cannot
/// circle). Preservation and the fair step (or the
/// variant obligations) are unchanged: if `S` never held,
/// `R` would hold forever, `A` would be enabled
/// infinitely often, and strong fairness would force `A`
/// steps the variant cannot afford. Weak fairness proves
/// no such thing: an action that keeps being switched
/// off may never run.
///
/// A single WF1/variant step rarely spans a whole property,
/// so the prover searches for a chain
/// `P = R0 ~> R1 ~> ... ~> Rn = Q` through intermediate
/// predicates drawn from the model: its Bool operators,
/// variable/literal equalities, and each of those disjoined
/// with `Q`. Variants are drawn from integer variables and
/// computed properties (and their negations), enum
/// ordinals, Bool variables, and collection counts. The
/// search is bounded; exhausting it is `unproven`, with the
/// closest obligation failure named.
///
/// `<>Q` is `Init ~> Q`, `[]<>Q` is `Inv ~> Q` (or
/// `TRUE ~> Q` without a proved invariant), and `<>[]Q`
/// is `Init ~> R` for a candidate `R` that implies `Q` and
/// every step preserves. When the obligations cannot
/// discharge a property, the finite checker is the
/// fallback: a lasso refutes it, and an exhausted graph
/// proves it for this finite model (labelled as such).
/// The fallback is skipped where search pruning
/// (constraints, VIEW, SYMMETRY) would make its verdict
/// about a different set of behaviors than the proof's.
///
/// This is deliberately far from TLAPM/PTL: there is no
/// temporal logic calculus, no proof script language for
/// liveness steps, and the intermediate predicates are
/// searched from a fixed candidate set, unless the user
/// supplies intermediates (`@via`, the API `via:`
/// argument, DSL terms, `@Via`): the named chain is tried
/// first, in order, and the predicates then head the
/// candidate list. Variants are searched too, unless the
/// user supplies one (`@variant`, the API `variant:`
/// argument, a DSL term, `@Variant`), which is then tried
/// before every automatic candidate. What is
/// proved is proved for every
/// behavior of the unpruned model, with no state bound;
/// what is not, is reported unproven or refuted, never
/// proved.

/// The outcome of attempting one temporal property's proof.
public struct TemporalProofResult: Equatable, Sendable {
    public enum Status: Equatable, Sendable {
        /// Discharged. `method` names the rule and the fair
        /// actions relied on, or the exhaustive finite
        /// graph when the checker fallback proved it.
        case proved(method: String)
        /// Neither proved nor refuted; the reason names the
        /// closest obligation that could not be discharged.
        case unproven(reason: String)
        /// Refuted by a checker lasso: a reachable behavior
        /// on which the property fails.
        case refuted(TemporalViolation)
    }

    public let property: String
    public let kind: TemporalPropertyKind
    public let status: Status

    public init(
        property: String, kind: TemporalPropertyKind,
        status: Status
    ) {
        self.property = property
        self.kind = kind
        self.status = status
    }

    public var isProved: Bool {
        if case .proved = status { return true }
        return false
    }
}

/// Proves the temporal properties (`@eventually`,
/// `@alwaysEventually`, `@eventuallyAlways`, `@leadsTo`)
/// of a Swift model by the obligations above, under the
/// fairness tags on its actions. `properties` selects a
/// subset by predicate name; unknown names throw.
/// `variant` is a ranking expression in the source
/// frontend's expression syntax (`"a + b"`), tried before
/// the automatic variant candidates for every selected
/// property and overriding any `@variant` tag; a ranking
/// that names nothing or is not an integer throws. `via`
/// names intermediate predicates for the leads-to chain,
/// in chain order, overriding any `@via` tags; each must
/// be a Bool state predicate.
public func proveTemporal(
    source: String,
    moduleName: String,
    properties: [String]? = nil,
    variant: String? = nil,
    via: [String] = [],
    files: [String: String] = [:],
    smt: SMTBackendOptions? = nil
) throws(TLAError) -> [TemporalProofResult] {
    try runWithLargeStack { () throws(TLAError) -> [TemporalProofResult] in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        let model = try parseAndAnalyze(
            source: source, moduleName: moduleName, files: files,
            checkAbstract: false, maxStates: 100_000)
        let override = try variant.map { text throws(TLAError) in
            try resolveAPIVariant(text, model: model, tla: false)
        }
        let viaOverride = try via.map { text throws(TLAError) in
            try resolveAPIVia(text, model: model, tla: false)
        }
        return try proveTemporalModel(
            model, properties: properties, smt: smt,
            variantOverride: override,
            viaOverride: via.isEmpty ? nil : viaOverride)
    }
}

/// Proves the temporal properties of a model split over
/// several Swift files, merged as
/// `compile(sources:moduleName:files:)` merges them.
public func proveTemporal(
    sources: [SourceFile],
    moduleName: String,
    properties: [String]? = nil,
    variant: String? = nil,
    via: [String] = [],
    files: [String: String] = [:],
    smt: SMTBackendOptions? = nil
) throws(TLAError) -> [TemporalProofResult] {
    try runWithLargeStack {
        () throws(TLAError) -> [TemporalProofResult] in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        let (model, _) = try parseAndAnalyze(
            sources: sources, moduleName: moduleName, files: files,
            checkAbstract: false, maxStates: 100_000)
        let override = try variant.map { text throws(TLAError) in
            try resolveAPIVariant(text, model: model, tla: false)
        }
        let viaOverride = try via.map { text throws(TLAError) in
            try resolveAPIVia(text, model: model, tla: false)
        }
        return try proveTemporalModel(
            model, properties: properties, smt: smt,
            variantOverride: override,
            viaOverride: via.isEmpty ? nil : viaOverride)
    }
}

/// Proves the temporal properties of a TLA+ module (its
/// `.cfg` PROPERTYs) by the same obligations, under the
/// fairness conjuncts of its Spec. `variant` is a ranking
/// expression in TLA+ syntax, as `proveTemporal`'s, and
/// `via` names intermediate predicates in TLA+ syntax.
public func proveTemporalTLA(
    source: String,
    config: String? = nil,
    properties: [String]? = nil,
    variant: String? = nil,
    via: [String] = [],
    modules: [String: String] = [:],
    smt: SMTBackendOptions? = nil
) throws(TLAError) -> [TemporalProofResult] {
    try runWithLargeStack { () throws(TLAError) -> [TemporalProofResult] in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        let parsedConfig: TLAConfig?
        if let config {
            parsedConfig = try parseTLAConfig(source: config)
        } else {
            parsedConfig = nil
        }
        TLCRuntime.shared.reset()
        let (_, model) = try lowerTLAModule(
            source: source, config: parsedConfig, modules: modules)
        let override = try variant.map { text throws(TLAError) in
            try resolveAPIVariant(text, model: model, tla: true)
        }
        let viaOverride = try via.map { text throws(TLAError) in
            try resolveAPIVia(text, model: model, tla: true)
        }
        return try proveTemporalModel(
            model, properties: properties, smt: smt,
            variantOverride: override,
            viaOverride: via.isEmpty ? nil : viaOverride)
    }
}

/// Parses and type-checks an API-supplied ranking
/// expression against the model, in the frontend's own
/// syntax. Unknown names and non-integer rankings throw,
/// as a `@variant` tag's do in analysis.
func resolveAPIVariant(
    _ text: String, model: AnalyzedModel, tla: Bool
) throws(TLAError) -> (name: String, expression: Expr) {
    let parsed = try parseHintExpression(
        text, tla: tla, what: "variant")
    return try resolveVariantExpression(
        parsed, name: text, model: model, tla: tla)
}

/// Parses and type-checks an API-supplied intermediate
/// predicate against the model, as `resolveAPIVariant`
/// does for rankings. Unknown names and non-Bool
/// predicates throw, as a `@via` tag's do in analysis.
func resolveAPIVia(
    _ text: String, model: AnalyzedModel, tla: Bool
) throws(TLAError) -> ViaPredicate {
    let parsed = try parseHintExpression(
        text, tla: tla, what: "intermediate predicate")
    return try resolveViaExpression(
        parsed, name: text, model: model, tla: tla)
}

/// Parses a variant/via expression text in the frontend's
/// own syntax, rejecting trailing tokens.
func parseHintExpression(
    _ text: String, tla: Bool, what: String
) throws(TLAError) -> Expr {
    if tla {
        var parser = try TLAParser(source: text)
        let parsed = try parser.parseExpr(
            minPrecedence: 0, bullet: nil)
        guard parser.current.kind == .end else {
            throw TLAError.parse(
                line: parser.current.line,
                message: "unexpected '\(parser.current.text)' "
                    + "after the \(what) expression '\(text)'")
        }
        return parsed
    }
    return try parseStandaloneExpression(text, line: 1)
}

/// Whether an expanded operator body is predicate-shaped
/// (a comparison, a logical combination, a quantified
/// statement), as opposed to an arithmetic ranking. A
/// TLA+ definition's declared return type is a
/// placeholder, so candidate selection reads the shape:
/// predicate-shaped operators are intermediate
/// candidates, the rest are variant candidates.
func isPredicateShapedExpression(_ expression: Expr) -> Bool {
    switch expression.kind {
    case .binary(let op, _, _):
        switch op {
        case .and, .or, .implies, .iff, .equal, .notEqual,
             .less, .lessOrEqual, .greater, .greaterOrEqual,
             .membership, .notMembership, .subsetEq,
             .subBag:
            return true
        default:
            return false
        }
    case .unary(.not, _), .quantified, .enabled,
         .always, .eventually, .leadsTo:
        return true
    case .literal(.bool):
        return true
    case .conditional(_, let then, let otherwise):
        return isPredicateShapedExpression(then)
            && isPredicateShapedExpression(otherwise)
    case .label(_, let body):
        return isPredicateShapedExpression(body)
    case .member(_, let name):
        return name == "isEmpty"
    case .call(_, let method, _):
        return method == "contains"
    case .allSatisfy:
        return true
    default:
        return false
    }
}

/// Type-checks an already-parsed ranking expression
/// against the model. The THEOREM path resolves
/// `\* @variant` annotations this way, after substituting
/// any local DEFINEs the annotation names.
func resolveVariantExpression(
    _ parsed: Expr, name: String, model: AnalyzedModel,
    tla: Bool = false
) throws(TLAError) -> (name: String, expression: Expr) {
    let resolved = try resolveHintExpression(
        tla ? normalizingRecordSelections(
            parsed, variables: Set(model.variables.map(\.name)))
            : parsed,
        expected: .int, model: model)
    let type = try inferHintType(resolved, model: model)
    // A TLA+ hint may read a record field or function
    // entry, which infers no type against the placeholder
    // variable types; unknown is accepted and the
    // obligations decide, a known wrong type is not.
    guard type == .int
            || (tla && type == nil
                && !isPredicateShapedExpression(
                    expandOperators(
                        resolved,
                        operators: model.operatorsByName)))
    else {
        throw TLAError.semantic(
            line: nil,
            message: "variant '\(name)' must rank states by "
                + "an integer expression")
    }
    return (name, resolved)
}

/// Type-checks an already-parsed intermediate predicate
/// against the model, as `resolveVariantExpression` does
/// for rankings.
func resolveViaExpression(
    _ parsed: Expr, name: String, model: AnalyzedModel,
    tla: Bool = false
) throws(TLAError) -> ViaPredicate {
    let resolved = try resolveHintExpression(
        tla ? normalizingRecordSelections(
            parsed, variables: Set(model.variables.map(\.name)))
            : parsed,
        expected: .bool, model: model)
    let type = try inferHintType(resolved, model: model)
    guard type == .bool
            || (tla && type == nil
                && isPredicateShapedExpression(
                    expandOperators(
                        resolved,
                        operators: model.operatorsByName)))
    else {
        throw TLAError.semantic(
            line: nil,
            message: "intermediate predicate '\(name)' must "
                + "be a Bool state predicate")
    }
    return ViaPredicate(name: name, expression: resolved)
}

private func hintTypes(
    _ model: AnalyzedModel
) -> (
    types: [String: ValueType],
    signatures: [String: OperatorSignature],
    enums: [String: EnumDecl]
) {
    var types = model.variableTypes
    for (name, type) in model.constantTypes {
        types[name] = type
    }
    var signatures: [String: OperatorSignature] = [:]
    for op in model.allOperators {
        signatures[op.name] = op.signature
        if op.parameters.isEmpty {
            types[op.name] = op.returnType
        }
    }
    var enums = Dictionary(
        uniqueKeysWithValues: model.enums.map { ($0.name, $0) })
    // A nested enum's qualified spellings (`Job.Phase`,
    // `Self.Phase`) name the same declaration in a hint, as
    // in the model.
    for enumDecl in model.enums where enumDecl.parentName != nil {
        enums[enumDecl.qualifiedName] = enumDecl
        enums["Self.\(enumDecl.name)"] = enumDecl
    }
    return (types, signatures, enums)
}

private func resolveHintExpression(
    _ parsed: Expr, expected: ValueType, model: AnalyzedModel
) throws(TLAError) -> Expr {
    let (types, signatures, enums) = hintTypes(model)
    return try resolveEnumLiterals(
        parsed, expected: expected, types: types, enums: enums,
        operators: signatures)
}

private func inferHintType(
    _ expression: Expr, model: AnalyzedModel
) throws(TLAError) -> ValueType? {
    let (types, signatures, enums) = hintTypes(model)
    return try inferType(
        of: expression, types: types, enums: enums,
        operators: signatures)
}

/// Record selections in a TLA+ hint (`balances.alice`)
/// rewritten as function application (`balances["alice"]`),
/// the form the prover's dictionary-entry linearisation
/// reads. A hint predicate over a record field is the
/// staging predicate this slice exists for; the module's
/// own operators keep the selection form, whose TLC
/// semantics differ for lazy functions, but a hint only
/// ever names state the obligations already quantify over.
func normalizingRecordSelections(
    _ expression: Expr, variables: Set<String>
) -> Expr {
    func child(_ expr: Expr) -> Expr {
        normalizingRecordSelections(expr, variables: variables)
    }
    // Only selections rooted at a state variable (or its
    // prime) are rewritten: a record selection on any other
    // value keeps TLC's domain-enumerating semantics.
    func rootedAtVariable(_ expr: Expr) -> Bool {
        switch expr.kind {
        case .identifier(let name):
            return variables.contains(name)
        case .prime(let inner), .member(let inner, _),
             .index(let inner, _), .tlaIndex(let inner, _):
            return rootedAtVariable(inner)
        default:
            return false
        }
    }
    func binders(_ binders: [TLABinder]) -> [TLABinder] {
        binders.map {
            TLABinder(
                name: $0.name, domain: child($0.domain),
                tupleNames: $0.tupleNames)
        }
    }
    let kind: Expr.Kind
    switch expression.kind {
    case .member(let base, let name)
    where !["count", "isEmpty", "first"].contains(name)
        && rootedAtVariable(base):
        kind = .tlaIndex(
            base: child(base),
            key: Expr(.literal(.string(name)), line: expression.line, column: expression.column))
    case .unary(let op, let inner):
        kind = .unary(op, child(inner))
    case .binary(let op, let left, let right):
        kind = .binary(op, child(left), child(right))
    case .dictionaryLiteral(let entries):
        kind = .dictionaryLiteral(entries.map {
            DictionaryLiteralEntry(
                key: child($0.key), value: child($0.value))
        })
    case .index(let base, let key):
        kind = .index(base: child(base), key: child(key))
    case .tlaIndex(let base, let key):
        kind = .tlaIndex(base: child(base), key: child(key))
    case .dictionaryUpdate(let base, let key, let value):
        kind = .dictionaryUpdate(
            base: child(base), key: child(key), value: child(value))
    case .coalesce(let left, let right):
        kind = .coalesce(child(left), child(right))
    case .unwrap(let inner):
        kind = .unwrap(child(inner))
    case .arrayLiteral(let elements):
        kind = .arrayLiteral(elements.map(child))
    case .setLiteral(let elements):
        kind = .setLiteral(elements.map(child))
    case .tupleLiteral(let elements):
        kind = .tupleLiteral(elements.map {
            CallArgument(label: $0.label, value: child($0.value))
        })
    case .member(let base, let name):
        kind = .member(base: child(base), name: name)
    case .call(let base, let method, let arguments):
        kind = .call(
            base: child(base), method: method,
            arguments: arguments.map(child))
    case .allSatisfy(let base, let predicate):
        // A `.values` base is the dictionary-values
        // reading, not a record selection.
        let rewrittenBase: Expr
        if case .member(let inner, "values") = base.kind {
            rewrittenBase = Expr(
                .member(base: child(inner), name: "values"),
                line: base.line, column: base.column)
        } else {
            rewrittenBase = child(base)
        }
        kind = .allSatisfy(
            base: rewrittenBase, predicate: child(predicate))
    case .append(let base, let element):
        kind = .append(base: child(base), element: child(element))
    case .tail(let base):
        kind = .tail(base: child(base))
    case .arrayUpdate(let base, let index, let value):
        kind = .arrayUpdate(
            base: child(base), index: child(index),
            value: child(value))
    case .setInsert(let base, let element):
        kind = .setInsert(base: child(base), element: child(element))
    case .setRemove(let base, let element):
        kind = .setRemove(base: child(base), element: child(element))
    case .conditional(let condition, let then, let otherwise):
        kind = .conditional(
            condition: child(condition), then: child(then),
            else: child(otherwise))
    case .functionCall(let name, let arguments):
        kind = .functionCall(
            name: name,
            arguments: arguments.map {
                CallArgument(label: $0.label, value: child($0.value))
            })
    case .quantified(let isUniversal, let bound, let body):
        kind = .quantified(
            isUniversal: isUniversal, binders: binders(bound),
            body: child(body))
    case .setBuilder(let element, let bound, let predicate):
        kind = .setBuilder(
            element: child(element), binders: binders(bound),
            predicate: predicate.map(child))
    case .functionConstructor(let bound, let body):
        kind = .functionConstructor(
            binders: binders(bound), body: child(body))
    case .functionSet(let domain, let codomain):
        kind = .functionSet(
            domain: child(domain), codomain: child(codomain))
    case .recordSet(let fields):
        kind = .recordSet(fields: fields.map {
            TLARecordField(name: $0.name, domain: child($0.domain))
        })
    case .except(let base, let updates):
        kind = .except(
            base: child(base),
            updates: updates.map {
                TLAExceptUpdate(path: $0.path, value: child($0.value))
            })
    case .choose(let binder, let body):
        kind = .choose(
            binder: binders([binder])[0], body: child(body))
    case .letIn(let bindings, let body):
        kind = .letIn(
            bindings: bindings.map {
                TLALetBinding(
                    name: $0.name, parameters: $0.parameters,
                    value: child($0.value),
                    operatorParameters: $0.operatorParameters)
            },
            body: child(body))
    case .prime(let inner):
        kind = .prime(child(inner))
    case .unchanged(let inner):
        kind = .unchanged(child(inner))
    case .always(let inner):
        kind = .always(child(inner))
    case .eventually(let inner):
        kind = .eventually(child(inner))
    case .leadsTo(let left, let right):
        kind = .leadsTo(child(left), child(right))
    case .actionBox(let body, let subscriptExpr, let isAlways):
        kind = .actionBox(
            body: child(body), subscript: child(subscriptExpr),
            isAlways: isAlways)
    case .actionDiamond(let body, let subscriptExpr):
        kind = .actionDiamond(
            body: child(body), subscript: child(subscriptExpr))
    case .fairness(let isStrong, let subscriptExpr, let action):
        kind = .fairness(
            isStrong: isStrong, subscript: child(subscriptExpr),
            action: child(action))
    case .enabled(let inner):
        kind = .enabled(child(inner))
    case .lambda(let parameters, let body):
        kind = .lambda(parameters: parameters, body: child(body))
    case .label(let name, let body):
        kind = .label(name: name, body: child(body))
    case .subexpression(let base, let selector):
        kind = .subexpression(base: child(base), selector: selector)
    case .subexpressionApply(let base, let arguments):
        kind = .subexpressionApply(
            base: child(base), arguments: arguments.map(child))
    case .actionCompose(let left, let right):
        kind = .actionCompose(left: child(left), right: child(right))
    case .enumCase(let typeName, let caseName, let arguments):
        kind = .enumCase(
            typeName: typeName, caseName: caseName,
            arguments: arguments.map {
                CallArgument(label: $0.label, value: child($0.value))
            })
    case .enumPayload(let base, let caseName, let index):
        kind = .enumPayload(
            base: child(base), caseName: caseName, index: index)
    case .enumCaseMatch(let subject, let typeName, let caseName):
        kind = .enumCaseMatch(
            subject: child(subject), typeName: typeName,
            caseName: caseName)
    case .literal, .identifier, .memberAccess, .nilLiteral, .trap:
        return expression
    }
    return Expr(kind, line: expression.line, column: expression.column)
}

// MARK: - Obligation normalisation

/// The boolean structure of an obligation statement,
/// normalised so the shapes the chain search asks the
/// same obligation in share one cache entry: the pending
/// assumptions of a candidate-or-target node,
/// `(C \/ T) /\ ~T`, absorb to the candidate's own,
/// `C /\ ~T`; the preservation goal `T \/ (C \/ T)`
/// absorbs to `T \/ C`; the variant non-increasing goal
/// `T \/ ((C \/ T) /\ v <= before)` absorbs to
/// `T \/ (C /\ v <= before)`. Every rewrite is a boolean
/// equivalence -- conjunction flattening, duplicate
/// conjuncts/disjuncts, absorption, De Morgan on a
/// negated disjunction, double negation, labels -- whose
/// DNF branches the solver already enumerates in the
/// same order (its `dnf` flattens and pushes negation
/// exactly this way, and constraint extraction already
/// deduplicates conjuncts), so normalising the statement
/// before keying and solving it cannot change
/// proved/unproven/refuted, a reason, or a method
/// string; it only stops the solver re-deciding a
/// statement it has already decided in another shape.
/// Subexpressions are reused untouched, order is kept,
/// and an already-canonical goal is returned as given.

/// `~expr`, spelled as the search spells a negated
/// target, so a negation built here matches one built
/// there. A negated comparison flips to the comparison
/// the candidate set spells directly (`~(a = 0)` is
/// `a != 0`, `~(a > 0)` is `a <= 0`): the solver's
/// interval facts already read the two alike.
private func negated54(_ expr: Expr) -> Expr {
    switch expr.kind {
    case .unary(.not, let inner):
        return inner
    case .binary(let op, let left, let right):
        let flipped: BinaryOperator?
        switch op {
        case .less: flipped = .greaterOrEqual
        case .lessOrEqual: flipped = .greater
        case .greater: flipped = .lessOrEqual
        case .greaterOrEqual: flipped = .less
        case .equal: flipped = .notEqual
        case .notEqual: flipped = .equal
        default: flipped = nil
        }
        if let flipped {
            return Expr(
                .binary(flipped, left, right), line: expr.line, column: expr.column)
        }
    default:
        break
    }
    return Expr(.unary(.not, expr), line: expr.line, column: expr.column)
}

/// A boolean leaf with a negated comparison flipped to
/// the direct comparison, labels stripped.
private func canonicalLeaf54(_ expr: Expr) -> Expr {
    switch expr.kind {
    case .label(_, let body):
        return canonicalLeaf54(body)
    case .unary(.not, let inner):
        return negated54(inner)
    default:
        return expr
    }
}

private func isBoolLiteral54(_ expr: Expr, _ value: Bool) -> Bool {
    if case .literal(.bool(let literal)) = expr.kind {
        return literal == value
    }
    return false
}

/// The top-level conjuncts of a predicate, labels
/// stripped, in order.
private func conjuncts54(of expr: Expr) -> [Expr] {
    switch expr.kind {
    case .label(_, let body):
        return conjuncts54(of: body)
    case .binary(.and, let left, let right):
        return conjuncts54(of: left) + conjuncts54(of: right)
    default:
        return [expr]
    }
}

/// The top-level disjuncts of a predicate, labels
/// stripped, in order.
private func disjuncts54(of expr: Expr) -> [Expr] {
    switch expr.kind {
    case .label(_, let body):
        return disjuncts54(of: body)
    case .binary(.or, let left, let right):
        return disjuncts54(of: left) + disjuncts54(of: right)
    default:
        return [expr]
    }
}

private func deduplicated54(_ exprs: [Expr]) -> [Expr] {
    var result: [Expr] = []
    for expr in exprs where !result.contains(expr) {
        result.append(expr)
    }
    return result
}

/// A left-nested conjunction/disjunction of `parts`
/// (at least two), the outer node carrying `line`.
private func joined54(
    _ op: BinaryOperator, _ parts: [Expr], line: Int, column: Int = 0
) -> Expr {
    parts.dropFirst().reduce(parts[0]) { partial, part in
        Expr(.binary(op, partial, part), line: line, column: column)
    }
}

/// The assumption conjuncts of an obligation in
/// canonical form: flattened, deduplicated, absorbed
/// against each other, and -- with the model in hand --
/// stripped of comparison conjuncts the rest already
/// imply.
func canonicalAssumptions(
    _ assumptions: [Expr], model: AnalyzedModel? = nil
) -> [Expr] {
    var conjuncts: [Expr] = []
    func add(_ expr: Expr) {
        switch expr.kind {
        case .label(_, let body):
            add(body)
        case .binary(.and, let left, let right):
            add(left)
            add(right)
        case .unary(.not, let inner):
            switch inner.kind {
            case .label(_, let body):
                add(negated54(body))
            case .unary(.not, let innermost):
                add(innermost)
            case .binary(.or, let left, let right):
                // ~(D \/ T) is ~D /\ ~T.
                add(negated54(left))
                add(negated54(right))
            default:
                conjuncts.append(canonicalLeaf54(expr))
            }
        default:
            conjuncts.append(expr)
        }
    }
    assumptions.forEach(add)
    // Absorption to a fixed point: a disjunctive
    // conjunct one of whose disjuncts is already a
    // conjunct is redundant, and a disjunct whose
    // negation is a conjunct can never be the one that
    // holds, so it leaves the disjunction -- the
    // candidate-or-target pending shape. The dual
    // rewrites a negated conjunction against a conjunct
    // it contains.
    for _ in 0..<8 {
        conjuncts = deduplicated54(
            conjuncts.filter { !isBoolLiteral54($0, true) })
        var changed = false
        var next: [Expr] = []
        for conjunct in conjuncts {
            let others = conjuncts.filter { $0 != conjunct }
            if case .binary(.or, _, _) = conjunct.kind {
                var disjuncts = deduplicated54(
                    disjuncts54(of: conjunct).filter {
                        !isBoolLiteral54($0, false)
                    })
                if disjuncts.contains(where: {
                    isBoolLiteral54($0, true)
                }) || disjuncts.contains(where: others.contains) {
                    changed = true
                    continue
                }
                let kept = disjuncts.filter {
                    !others.contains(negated54($0))
                }
                if kept.count != disjuncts.count {
                    changed = true
                    disjuncts = kept
                }
                switch disjuncts.count {
                case 0:
                    next.append(Expr(
                        .literal(.bool(false)),
                        line: conjunct.line))
                case 1:
                    next.append(disjuncts[0])
                default:
                    next.append(joined54(
                        .or, disjuncts, line: conjunct.line))
                }
            } else if case .unary(.not, let inner) = conjunct.kind,
                      case .binary(.and, _, _) = inner.kind {
                var parts = deduplicated54(conjuncts54(of: inner))
                let kept = parts.filter { !others.contains($0) }
                if kept.count != parts.count {
                    changed = true
                    parts = kept
                }
                switch parts.count {
                case 0:
                    next.append(Expr(
                        .literal(.bool(false)),
                        line: conjunct.line))
                case 1:
                    next.append(negated54(parts[0]))
                default:
                    next.append(negated54(joined54(
                        .and, parts, line: inner.line, column: inner.column)))
                }
            } else {
                next.append(conjunct)
            }
        }
        conjuncts = next
        if !changed { break }
    }
    conjuncts = deduplicated54(conjuncts)
    if let model {
        conjuncts = droppingRedundantComparisonConjuncts(
            model: model, conjuncts: conjuncts)
    }
    return conjuncts
}

/// A goal predicate in canonical form: a top-level
/// disjunction (or conjunction) flattened,
/// deduplicated, and absorbed against its own parts.
func canonicalGoal(_ goal: Expr) -> Expr {
    switch goal.kind {
    case .label(_, let body):
        return canonicalGoal(body)
    case .unary(.not, let inner):
        if case .unary(.not, let innermost) = inner.kind {
            return canonicalGoal(innermost)
        }
        return canonicalLeaf54(goal)
    case .binary(.or, _, _):
        var disjuncts = deduplicated54(
            disjuncts54(of: goal).map(canonicalLeaf54).filter {
                !isBoolLiteral54($0, false)
            })
        if disjuncts.contains(where: { isBoolLiteral54($0, true) }) {
            return Expr(.literal(.bool(true)), line: goal.line)
        }
        // Absorption: a conjunctive disjunct one of whose
        // conjuncts is itself a disjunct is redundant
        // (T \/ (T /\ Y) is T), and a disjunctive conjunct
        // inside it loses any disjunct the goal already
        // offers (T \/ ((C \/ T) /\ Y) is T \/ (C /\ Y)).
        for _ in 0..<8 {
            var changed = false
            var next: [Expr] = []
            for disjunct in disjuncts {
                guard case .binary(.and, _, _) = disjunct.kind
                else {
                    next.append(disjunct)
                    continue
                }
                let parts = deduplicated54(
                    conjuncts54(of: disjunct))
                if parts.contains(where: disjuncts.contains) {
                    changed = true
                    continue
                }
                var kept: [Expr] = []
                var falsified = false
                for part in parts {
                    guard case .binary(.or, _, _) = part.kind
                    else {
                        kept.append(part)
                        continue
                    }
                    let inner = deduplicated54(
                        disjuncts54(of: part).filter {
                            !disjuncts.contains($0)
                        })
                    if inner.count
                        != disjuncts54(of: part).count {
                        changed = true
                    }
                    switch inner.count {
                    case 0:
                        falsified = true
                    case 1:
                        kept.append(inner[0])
                    default:
                        kept.append(joined54(
                            .or, inner, line: part.line))
                    }
                }
                if falsified {
                    changed = true
                    continue
                }
                switch kept.count {
                case 0:
                    changed = true
                case 1:
                    next.append(kept[0])
                default:
                    next.append(joined54(
                        .and, kept, line: disjunct.line))
                }
            }
            disjuncts = deduplicated54(next)
            if !changed { break }
        }
        // No implied-disjunct dropping here, tempting as
        // it is: a disjunct another disjunct implies
        // (`count > 0` beside `count >= 0`) still shapes
        // the solver's case splits, and dropping it was
        // observed to discharge an edge the unnormalised
        // statement left unproven, changing the chain
        // and the method string. Absorption above only
        // removes a disjunct the goal already spells.
        switch disjuncts.count {
        case 0:
            return Expr(.literal(.bool(false)), line: goal.line)
        case 1:
            return disjuncts[0]
        default:
            let joined = joined54(.or, disjuncts, line: goal.line)
            return joined == goal ? goal : joined
        }
    case .binary(.and, _, _):
        // The dual: flatten, deduplicate, drop a
        // disjunctive conjunct one of whose disjuncts is
        // itself a conjunct (X /\ (X \/ Y) is X).
        var conjuncts = deduplicated54(
            conjuncts54(of: goal).map(canonicalLeaf54).filter {
                !isBoolLiteral54($0, true)
            })
        if conjuncts.contains(where: {
            isBoolLiteral54($0, false)
        }) {
            return Expr(.literal(.bool(false)), line: goal.line)
        }
        conjuncts = conjuncts.filter { conjunct in
            guard case .binary(.or, _, _) = conjunct.kind
            else { return true }
            return !disjuncts54(of: conjunct)
                .contains(where: conjuncts.contains)
        }
        switch conjuncts.count {
        case 0:
            return Expr(.literal(.bool(true)), line: goal.line)
        case 1:
            return conjuncts[0]
        default:
            let joined = joined54(
                .and, conjuncts, line: goal.line)
            return joined == goal ? goal : joined
        }
    default:
        return goal
    }
}

// MARK: - Engine

/// A proved leads-to: the method, for reporting, and the
/// fair actions relied on, so a THEOREM can check its
/// antecedent actually assumes that fairness.
struct LeadsToProof {
    let method: String
    let fairActions: Set<String>
    let obligations: Int
    /// Actions the proof needs *strong* fairness on (SF1):
    /// a THEOREM antecedent assuming only WF on one of
    /// these does not cover the proof.
    var strongFairActions: Set<String> = []
}

enum LeadsToOutcome {
    case proved(LeadsToProof)
    case unproven(reason: String)
}

func proveTemporalModel(
    _ model: AnalyzedModel,
    properties selected: [String]?,
    smt: SMTBackendOptions?,
    variantOverride: (name: String, expression: Expr)? = nil,
    viaOverride: [ViaPredicate]? = nil
) throws(TLAError) -> [TemporalProofResult] {
    let chosen: [AnalyzedTemporalProperty]
    if let selected {
        chosen = try selected.map { name throws(TLAError) in
            guard let property = model.temporalProperties.first(
                where: { $0.name == name })
            else {
                throw TLAError.semantic(
                    line: nil,
                    message: "unknown temporal property '\(name)'")
            }
            return property
        }
    } else {
        chosen = model.temporalProperties
    }
    // No properties: do not build the engine, whose
    // initialiser proves the invariants for its hypothesis
    // -- that proof is the expensive part, and its result
    // would be discarded.
    guard !chosen.isEmpty else { return [] }
    var engine = TemporalProver(model: model, smt: smt)
    engine.variantOverride = variantOverride
    engine.viaOverride = viaOverride
    return chosen.map { engine.prove($0) }
}

struct TemporalProver {
    let model: AnalyzedModel
    let smt: SMTBackendOptions?
    /// The proved invariant conjunction, as hypothesis
    /// expressions; empty when the invariants did not prove
    /// (the obligations then stand without them).
    let invariantHypothesis: [Expr]
    let invariantNames: [String]
    /// Fair action instances: a designated instance is what
    /// WF1 needs continuously enabled, so a parameterized
    /// fair action contributes one candidate per argument
    /// combination.
    let fairInstances: [(
        action: AnalyzedAction, arguments: [Value],
        fairness: Fairness
    )]
    var edgeCache: [EdgeKey: LeadsToOutcome] = [:]
    /// Obligation outcomes by their exact statement. The
    /// chain search asks the same implication/step
    /// obligations many times over (once per fair instance
    /// for the instance-independent halves of an edge,
    /// again from SF1 premises and sibling properties);
    /// an obligation's outcome depends only on the model
    /// and the SMT options, both fixed for this engine, so
    /// the caches live as long as the engine does. The
    /// edge cache above is the one reset per property: an
    /// edge outcome also depends on the user variant and
    /// intermediates in scope.
    var implicationCache: [ImplicationKey: ImplicationOutcome] = [:]
    var stepCache: [StepKey: StepOutcome] = [:]
    var predicateCandidateCache: [(name: String, expr: Expr)]?
    var enabledCache: [EnabledKey: Expr?] = [:]
    /// Syntactic-implication and comparison-shape outcomes
    /// for dominated-node pruning in the chain search;
    /// both depend only on the model and the invariant
    /// hypothesis, fixed for this engine.
    var syntacticImplicationCache: [SyntacticPair: Bool] = [:]
    var comparisonPredicateCache: [Expr: Bool] = [:]
    /// Variant-pruning outcomes by canonical pending
    /// assumptions and ranking: the same pending shape
    /// recurs across edges and fair instances.
    var variantPruneCache: [VariantPruneKey: Bool] = [:]

    struct VariantPruneKey: Hashable {
        let assumptions: [Expr]
        let variant: Expr
    }

    struct SyntacticPair: Hashable {
        let from: Expr
        let to: Expr
    }

    struct EdgeKey: Hashable {
        let allowSF1: Bool
        let from: Expr
        let to: Expr
    }

    struct ImplicationKey: Hashable {
        let assumptions: [Expr]
        let goal: Expr
        /// A provedOnly outcome may be unproven where the
        /// full search refutes, so the two never share a
        /// cache entry.
        let provedOnly: Bool
    }

    struct StepKey: Hashable {
        struct Instance: Hashable {
            let action: String
            let arguments: [Value]
        }

        struct Binding: Hashable {
            let name: String
            let before: Expr
        }

        let assumptions: [Expr]
        let goal: Expr
        /// The goal's name is not part of the key: it only
        /// labels a counterexample, which no step caller
        /// reads (provedness and refutation are what they
        /// take), and the same canonical goal is asked
        /// under several names ("target or candidate" and
        /// "target or candidate or target").
        /// Nil is every action; a list is those instances.
        let instances: [Instance]?
        let includeStuttering: Bool
        let bindings: [Binding]
        let provedOnly: Bool
    }

    struct EnabledKey: Hashable {
        let action: String
        let arguments: [Value]
    }
    /// The ranking for the property being proved: the API
    /// override when given, else the property's own
    /// `@variant`. Tried before the automatic candidates.
    var userVariant: (name: String, expression: Expr)? {
        didSet { variantCandidateCache = nil }
    }
    var variantCandidateCache: [(name: String, expr: Expr)]?
    var variantOverride: (name: String, expression: Expr)?
    /// The intermediate predicates for the property being
    /// proved: the API override when given, else the
    /// property's own `@via` tags, in chain order. Tried
    /// as an ordered chain first, then ahead of the
    /// automatic candidates.
    var userIntermediates: [ViaPredicate] = []
    var viaOverride: [ViaPredicate]?

    init(model: AnalyzedModel, smt: SMTBackendOptions?) {
        self.model = model
        self.smt = smt
        var hypothesis: [Expr] = []
        var names: [String] = []
        if !model.invariants.isEmpty, !model.assumeOnly,
           (try? proveModel(
               model, invariants: nil, lemmas: [], smt: smt,
               provedOnly: true
           ))?.isProved == true {
            hypothesis = model.invariants.map(\.expression)
            names = model.invariants.map(\.name)
        }
        invariantHypothesis = hypothesis
        invariantNames = names
        var instances: [(
            AnalyzedAction, [Value], Fairness
        )] = []
        for action in model.actions {
            guard let fairness = action.fairness else { continue }
            let combinations = argumentCombinations(action.parameters)
            // A fairness assumption over a wide parameter
            // domain is not one designated instance; cap the
            // candidates rather than guess.
            if combinations.count <= 64 {
                instances += combinations.map {
                    (action, $0, fairness)
                }
            }
        }
        fairInstances = instances
    }

    // MARK: Obligation caches

    /// Every caller but the enabledness obligation reads
    /// only provedness, so obligations stop at the first
    /// undecided branch (`provedOnly`); the enabledness
    /// caller passes false where its reason text reports
    /// the counterexample state.
    mutating func proveImplicationCached(
        assumptions: [Expr], goal: Expr,
        provedOnly: Bool = true
    ) -> ImplicationOutcome {
        // Normalised before keying and solving, so the
        // shapes the search asks one obligation in share
        // a single entry (see the normalisation section).
        // The exact statement is tried first, so a repeat
        // in the same shape does not pay for normalising
        // again; both keys then hold the outcome.
        let rawKey = ImplicationKey(
            assumptions: assumptions, goal: goal,
            provedOnly: provedOnly)
        if let cached = implicationCache[rawKey] {
            return cached
        }
        let assumptions = canonicalAssumptions(
            assumptions, model: model)
        let goal = canonicalGoal(goal)
        let key = ImplicationKey(
            assumptions: assumptions, goal: goal,
            provedOnly: provedOnly)
        if let cached = implicationCache[key] {
            implicationCache[rawKey] = cached
            return cached
        }
        let outcome = proveImplication(
            model, assumptions: assumptions, goal: goal,
            provedOnly: provedOnly)
        implicationCache[key] = outcome
        implicationCache[rawKey] = outcome
        return outcome
    }

    mutating func proveStepCached(
        assumptions: [Expr],
        goal: Expr,
        goalName: String,
        instances: [(action: AnalyzedAction, arguments: [Value])]?
            = nil,
        includeStuttering: Bool = true,
        bindings: [(name: String, before: Expr)] = []
    ) -> StepOutcome {
        let instancesKey = instances?.map {
            StepKey.Instance(
                action: $0.action.name, arguments: $0.arguments)
        }
        let bindingsKey = bindings.map {
            StepKey.Binding(name: $0.name, before: $0.before)
        }
        let rawKey = StepKey(
            assumptions: assumptions, goal: goal,
            instances: instancesKey,
            includeStuttering: includeStuttering,
            bindings: bindingsKey,
            provedOnly: true)
        if let cached = stepCache[rawKey] { return cached }
        let assumptions = canonicalAssumptions(
            assumptions, model: model)
        let goal = canonicalGoal(goal)
        let key = StepKey(
            assumptions: assumptions, goal: goal,
            instances: instancesKey,
            includeStuttering: includeStuttering,
            bindings: bindingsKey,
            provedOnly: true)
        if let cached = stepCache[key] {
            stepCache[rawKey] = cached
            return cached
        }
        // Step callers read only provedness (and, for
        // preservation, a refutation found before any
        // undecided branch), so the search stops early.
        let outcome = proveStepImplication(
            model, assumptions: assumptions, goal: goal,
            goalName: goalName, instances: instances,
            includeStuttering: includeStuttering,
            bindings: bindings, provedOnly: true)
        stepCache[key] = outcome
        stepCache[rawKey] = outcome
        return outcome
    }

    /// Whether the pending assumptions already force a
    /// ranking below zero, by interval facts over the
    /// canonical pending conjuncts. Cached: the same
    /// canonical pending recurs across edges whose
    /// statements differ only in shape.
    mutating func variantForcedBelowZero(
        pendingAssumptions: [Expr], variant: Expr
    ) -> Bool {
        let key = VariantPruneKey(
            assumptions: canonicalAssumptions(
                pendingAssumptions, model: model),
            variant: variant)
        if let cached = variantPruneCache[key] {
            return cached
        }
        let outcome = syntacticImplication(
            model: model,
            assumptions: key.assumptions,
            goal: Expr(
                .binary(
                    .less, variant,
                    Expr(.literal(.int(0)), line: 0)),
                line: variant.line))
        variantPruneCache[key] = outcome
        return outcome
    }

    // MARK: Property dispatch

    mutating func prove(
        _ property: AnalyzedTemporalProperty
    ) -> TemporalProofResult {
        userVariant = variantOverride ?? property.variantName.map {
            (name: $0, expression: property.variantExpression!)
        }
        userIntermediates = viaOverride ?? property.viaPredicates
        edgeCache = [:]
        let operatorsByName = model.operatorsByName
        func predicate(_ name: String) -> Expr? {
            operatorsByName[name].map {
                expandOperators(
                    $0.expression, operators: operatorsByName)
            }
        }
        let kind: TemporalPropertyKind
        let outcome: LeadsToOutcome
        switch property.kind {
        case .leadsTo:
            kind = .leadsTo(target: property.targetName ?? "")
            if let source = predicate(property.name),
               let targetName = property.targetName,
               let target = predicate(targetName) {
                outcome = proveLeadsTo(from: source, to: target)
            } else {
                outcome = .unproven(
                    reason: "the leads-to predicates are not "
                        + "state predicates of the model")
            }
        case .eventually:
            kind = .eventually
            if let target = predicate(property.name),
               let initial = initialPredicate() {
                outcome = proveLeadsTo(from: initial, to: target)
            } else {
                outcome = .unproven(
                    reason: "the initial states cannot be "
                        + "written as one predicate")
            }
        case .alwaysEventually:
            kind = .alwaysEventually
            if let target = predicate(property.name) {
                outcome = proveLeadsTo(
                    from: invariantPredicate(), to: target)
            } else {
                outcome = .unproven(
                    reason: "the predicate is not a state "
                        + "predicate of the model")
            }
        case .eventuallyAlways:
            kind = .eventuallyAlways
            if let target = predicate(property.name) {
                outcome = proveEventuallyAlways(target: target)
            } else {
                outcome = .unproven(
                    reason: "the predicate is not a state "
                        + "predicate of the model")
            }
        case .alwaysImpliesAlways:
            // `[](P => []Q)` is a safety property over the
            // graph; the temporal prover does not attempt
            // it and says so (the checker decides it).
            kind = .always
            outcome = .unproven(
                reason: "[](P => []Q) is not proved by the "
                    + "temporal prover")
        }
        switch outcome {
        case .proved(let proof):
            return TemporalProofResult(
                property: property.name, kind: kind,
                status: .proved(method: proof.method))
        case .unproven(let reason):
            return TemporalProofResult(
                property: property.name, kind: kind,
                status: checkerFallback(
                    property: property, unprovenReason: reason))
        }
    }

    /// `<>[]Q`: reach a candidate `R` that implies `Q` and
    /// every step preserves.
    mutating func proveEventuallyAlways(
        target: Expr
    ) -> LeadsToOutcome {
        guard let initial = initialPredicate() else {
            return .unproven(
                reason: "the initial states cannot be written "
                    + "as one predicate")
        }
        var reasons: [String] = []
        for candidate in userIntermediateNodes()
            + predicateCandidates(target: target) {
            // R => Q, and R preserved by every step.
            guard proveImplicationCached(
                assumptions: invariantHypothesis + [candidate.expr],
                goal: target).isProvedOutcome
            else { continue }
            guard proveStepCached(
                assumptions: invariantHypothesis + [candidate.expr],
                goal: candidate.expr,
                goalName: candidate.name).isProved
            else { continue }
            switch proveLeadsTo(from: initial, to: candidate.expr) {
            case .proved(let proof):
                var combined = LeadsToProof(
                    method: proof.method
                        + "; then \(candidate.name) is preserved "
                        + "by every step and implies the target",
                    fairActions: proof.fairActions,
                    obligations: proof.obligations + 2)
                combined.strongFairActions = proof.strongFairActions
                return .proved(combined)
            case .unproven(let reason):
                reasons.append(reason)
            }
        }
        return .unproven(
            reason: reasons.first
                ?? "no preserved predicate implying the target "
                    + "was reachable by the obligations")
    }

    // MARK: Leads-to search

    /// Proves `source ~> target` by a chain of WF1/SF1/
    /// variant steps through candidate predicates.
    /// `allowSF1` is off inside an SF1 enabledness premise,
    /// so that search cannot circle back through strong
    /// fairness.
    mutating func proveLeadsTo(
        from source: Expr, to target: Expr,
        allowSF1: Bool = true
    ) -> LeadsToOutcome {
        for predicate in [source, target]
        where containsPrime(predicate)
            || containsTemporalOperator(predicate)
            || firstImpureName(in: predicate) != nil {
            return .unproven(
                reason: "the leads-to predicates must be "
                    + "state predicates")
        }
        // A target that already holds wherever the source
        // does needs no fairness at all.
        if proveImplicationCached(
            assumptions: invariantHypothesis + [source],
            goal: target).isProvedOutcome {
            return .proved(LeadsToProof(
                method: "the target already holds wherever "
                    + "the source does (no fairness needed)",
                fairActions: [], obligations: 1))
        }
        // User intermediates must be state predicates, as
        // the source and target must; a named predicate
        // that is not one is reported, not silently dropped.
        let intermediates = userIntermediateNodes()
        for intermediate in intermediates
        where containsPrime(intermediate.expr)
            || containsTemporalOperator(intermediate.expr)
            || firstImpureName(in: intermediate.expr) != nil {
            return .unproven(
                reason: "\(intermediate.name) is not a state "
                    + "predicate")
        }
        if fairInstances.isEmpty {
            // Without fairness nothing else is provable:
            // stuttering forever is a legal behavior.
            return .unproven(
                reason: "temporal proof needs a fair action: "
                    + "stuttering forever is a legal behavior, "
                    + "so only a target that already holds "
                    + "could be proved")
        }
        // The named chain first, in the order given: each
        // leg by implication or one WF1/SF1/variant edge.
        // Only when a leg does not discharge does the
        // candidate search below run, with the named
        // predicates heading its nodes.
        if allowSF1, !intermediates.isEmpty {
            let chain = [("source", source)] + intermediates
                + [("target", target)]
            var legs: [LeadsToProof] = []
            var chainProved = true
            for index in chain.indices.dropLast() {
                switch proveChainLeg(
                    from: chain[index], to: chain[index + 1],
                    allowSF1: allowSF1)
                {
                case .proved(let proof):
                    legs.append(proof)
                case .unproven:
                    chainProved = false
                }
                if !chainProved { break }
            }
            if chainProved {
                var proof = LeadsToProof(
                    method: legs.enumerated().map { index, leg in
                        "\(chain[index].0) ~> "
                            + "\(chain[index + 1].0) "
                            + "by \(leg.method)"
                    }.joined(separator: "; "),
                    fairActions: legs.reduce(into: Set<String>()) {
                        $0.formUnion($1.fairActions)
                    },
                    obligations: legs.reduce(0) {
                        $0 + $1.obligations
                    })
                proof.strongFairActions = legs.reduce(
                    into: Set<String>()
                ) { $0.formUnion($1.strongFairActions) }
                return .proved(proof)
            }
        }
        // Nodes: the source, the user intermediates, the
        // candidates, each disjoined with the target, and
        // the target. User intermediates come first, so
        // the breadth-first search reaches them ahead of
        // every automatic candidate.
        var nodes: [(name: String, expr: Expr)] = [
            ("source", source), ("target", target),
        ]
        // Invariant-shaped candidates head the automatic
        // nodes: the staging predicate a proof chains
        // through is usually the invariant, and reaching
        // it early keeps the search from spending edges
        // from literal comparisons first.
        let automatic = predicateCandidates(target: target)
        let invariantNames = Set(model.invariants.map(\.name))
        let orderedAutomatic =
            automatic.filter { invariantNames.contains($0.name) }
            + automatic.filter { !invariantNames.contains($0.name) }
        for candidate in intermediates + orderedAutomatic {
            nodes.append(candidate)
            nodes.append((
                name: "\(candidate.name) or target",
                expr: Expr(
                    .binary(.or, candidate.expr, target),
                    line: candidate.expr.line)))
        }
        // Deduplicate by expression, keeping the first name;
        // the target keeps its index for the goal test.
        var seen: [(expr: Expr, index: Int)] = []
        var unique: [(name: String, expr: Expr)] = []
        for node in nodes {
            if !seen.contains(where: { $0.expr == node.expr }) {
                seen.append((node.expr, unique.count))
                unique.append(node)
            }
        }
        guard let goalIndex = seen.first(
            where: { $0.expr == target })?.index else {
            return .unproven(reason: "internal: target lost")
        }
        // Breadth-first over proved edges, so the chain (and
        // its obligation count) is the shortest found. A
        // node the source already implies is reached at
        // once, with no fairness spent.
        var parent: [Int: (from: Int, proof: LeadsToProof)] = [:]
        var frontier = [0]
        var visited: Set<Int> = [0]
        for index in unique.indices where index != 0 {
            let impliedOutcome = proveImplicationCached(
                assumptions: invariantHypothesis + [source],
                goal: unique[index].expr)
            if impliedOutcome.isProvedOutcome {
                parent[index] = (0, LeadsToProof(
                    method: "it already holds wherever the "
                        + "source does",
                    fairActions: [], obligations: 1))
                if index == goalIndex {
                    return .proved(chainProof(
                        parent: parent, goal: goalIndex,
                        nodes: unique))
                }
                visited.insert(index)
                frontier.append(index)
            }
        }
        // Dominated-node pruning. A frontier node B is
        // dominated for a target node S by a node A that
        // expanded earlier (an earlier level, or earlier
        // in this frontier) when A implies B and B implies
        // A or S, both syntactically over boolean
        // combinations of linear comparisons. The pending
        // assumptions B /\ ~S and A /\ ~S then agree under
        // the invariant, and so do the preservation goal
        // S \/ B against S \/ A and the variant
        // non-increasing goal, so the edge B ~> S
        // discharges exactly when A ~> S does -- and A was
        // already tried first, reaching S itself when it
        // proved. Pruning B's edge therefore cannot change
        // the outcome, the chain found, or the closest
        // reason: a pruned failure's reason is never the
        // first recorded, and never an SF1 reason the
        // earlier failure lacked. That last point is why
        // pruning stands down while a strong-fair instance
        // can discharge an edge by SF1 (its premise search
        // is shape-sensitive, and its reason is preferred),
        // and when a name in the model contains "SF1",
        // which the reason preference reads as a substring.
        // A merely weaker node -- stronger A reached, but
        // B does not imply A or S -- is not dominated: its
        // preservation goal is weaker, and it can be the
        // essential staging predicate.
        let pruningEnabled = (!allowSF1
            || !fairInstances.contains {
                $0.fairness == .strong
            })
            && !unique.contains { $0.name.contains("SF1") }
            && !model.variables.contains {
                $0.name.contains("SF1")
            }
            && !model.actions.contains {
                $0.name.contains("SF1")
            }
        var closestReason: String?
        var expandedBefore: [Int] = []
        while !frontier.isEmpty {
            // The dominators of each frontier node: earlier
            // expanded comparison predicates implying it.
            var dominators: [Int: [Int]] = [:]
            if pruningEnabled {
                for (position, node) in frontier.enumerated()
                where isComparisonPredicate(unique[node].expr) {
                    var list: [Int] = []
                    for earlier in expandedBefore
                        + frontier[..<position]
                    where earlier != node
                        && isComparisonPredicate(
                            unique[earlier].expr)
                        && predicateImplies(
                            unique[earlier].expr,
                            unique[node].expr)
                    {
                        list.append(earlier)
                    }
                    if !list.isEmpty {
                        dominators[node] = list
                    }
                }
            }
            // The goal edge from every frontier node first:
            // a chain reaching the goal at this level is
            // shortest however the other edges fall, and
            // trying it first avoids spending a full row of
            // edges from nodes that cannot reach it.
            if !visited.contains(goalIndex) {
                for from in frontier where from != goalIndex {
                    if isDominatedEdge(
                        from: from, to: goalIndex,
                        nodes: unique, dominators: dominators) {
                        continue
                    }
                    if case .proved(let proof) = proveEdge(
                        from: unique[from], to: unique[goalIndex],
                        allowSF1: allowSF1) {
                        parent[goalIndex] = (from, proof)
                        return .proved(chainProof(
                            parent: parent, goal: goalIndex,
                            nodes: unique))
                    }
                }
            }
            var next: [Int] = []
            for from in frontier {
                for to in unique.indices
                where to != from && !visited.contains(to)
                    && to != goalIndex {
                    if isDominatedEdge(
                        from: from, to: to,
                        nodes: unique, dominators: dominators) {
                        continue
                    }
                    switch proveEdge(
                        from: unique[from], to: unique[to],
                        allowSF1: allowSF1)
                    {
                    case .proved(let proof):
                        parent[to] = (from, proof)
                        if to == goalIndex {
                            return .proved(chainProof(
                                parent: parent, goal: goalIndex,
                                nodes: unique))
                        }
                        visited.insert(to)
                        next.append(to)
                    case .unproven(let reason):
                        // An SF1 premise failure is the
                        // closest obligation when strong
                        // fairness was in play; a generic
                        // enabledness failure from an earlier
                        // edge would bury it.
                        if closestReason == nil
                            || (reason.contains("SF1")
                                && !(closestReason?.contains("SF1")
                                    ?? false)) {
                            closestReason = reason
                        }
                    }
                }
            }
            expandedBefore += frontier
            frontier = next
        }
        return .unproven(
            reason: closestReason
                ?? "no chain of WF1/variant steps reaches the "
                    + "target through the candidate predicates")
    }

    /// Whether the edge `from ~> to` is dominated: some
    /// earlier-expanded node A implies `from`, and `from`
    /// implies A or `to`, so A ~> to was already tried
    /// with equivalent obligations (see the pruning
    /// comment in `proveLeadsTo`). Dominators are tried
    /// latest first: the closest predicate to `from` is
    /// the one whose disjunction with `to` it most
    /// readily implies.
    mutating func isDominatedEdge(
        from: Int, to: Int,
        nodes: [(name: String, expr: Expr)],
        dominators: [Int: [Int]]
    ) -> Bool {
        guard let list = dominators[from],
              isComparisonPredicate(nodes[to].expr)
        else { return false }
        for earlier in list.reversed() {
            let goal = Expr(
                .binary(
                    .or, nodes[earlier].expr, nodes[to].expr),
                line: nodes[to].expr.line)
            if predicateImplies(nodes[from].expr, goal) {
                return true
            }
        }
        return false
    }

    /// Whether `from` syntactically implies `to` under the
    /// invariant hypothesis: interval facts of the
    /// assumption conjuncts against a boolean combination
    /// of linear comparisons, with a disjunctive `from`
    /// split into its disjuncts (the candidate-or-target
    /// shape, whose disjunction the interval facts alone
    /// would drop). Only shapes the linear fragment would
    /// also decide are recognised, as in
    /// `syntacticImplication`.
    mutating func predicateImplies(
        _ from: Expr, _ to: Expr
    ) -> Bool {
        if from == to { return true }
        let key = SyntacticPair(from: from, to: to)
        if let cached = syntacticImplicationCache[key] {
            return cached
        }
        let outcome: Bool
        switch from.kind {
        case .label(_, let body):
            outcome = predicateImplies(body, to)
        case .binary(.or, let left, let right):
            outcome = predicateImplies(left, to)
                && predicateImplies(right, to)
        default:
            outcome = syntacticImplication(
                model: model,
                assumptions: invariantHypothesis + [from],
                goal: to)
        }
        syntacticImplicationCache[key] = outcome
        return outcome
    }

    /// Whether an expression is a boolean combination of
    /// linear comparisons: the shapes dominated-node
    /// pruning reasons about. A leaf comparison qualifies
    /// exactly when the syntactic fast path recognises it
    /// (it implies itself by interval facts); a nonlinear
    /// or enum-equality leaf does not.
    mutating func isComparisonPredicate(_ expr: Expr) -> Bool {
        if let cached = comparisonPredicateCache[expr] {
            return cached
        }
        let outcome: Bool
        switch expr.kind {
        case .label(_, let body):
            outcome = isComparisonPredicate(body)
        case .literal(.bool):
            outcome = true
        case .binary(let op, let left, let right):
            switch op {
            case .and, .or, .implies, .iff:
                outcome = isComparisonPredicate(left)
                    && isComparisonPredicate(right)
            case .equal, .notEqual, .less, .lessOrEqual,
                 .greater, .greaterOrEqual:
                outcome = syntacticImplication(
                    model: model, assumptions: [expr],
                    goal: expr)
            default:
                outcome = false
            }
        case .unary(.not, let inner):
            outcome = isComparisonPredicate(inner)
        default:
            outcome = false
        }
        comparisonPredicateCache[expr] = outcome
        return outcome
    }

    /// The user intermediates as chain nodes, operators
    /// expanded, named for the proof report.
    func userIntermediateNodes() -> [(name: String, expr: Expr)] {
        let operatorsByName = model.operatorsByName
        return userIntermediates.map { intermediate in
            (
                name: "user intermediate `\(intermediate.name)`",
                expr: expandOperators(
                    intermediate.expression,
                    operators: operatorsByName))
        }
    }

    /// One leg of a named chain: already implied, or one
    /// WF1/SF1/variant edge.
    mutating func proveChainLeg(
        from: (name: String, expr: Expr),
        to: (name: String, expr: Expr),
        allowSF1: Bool
    ) -> LeadsToOutcome {
        if proveImplicationCached(
            assumptions: invariantHypothesis + [from.expr],
            goal: to.expr).isProvedOutcome {
            return .proved(LeadsToProof(
                method: "it already holds wherever the "
                    + "source does",
                fairActions: [], obligations: 1))
        }
        return proveEdge(from: from, to: to, allowSF1: allowSF1)
    }

    func chainProof(
        parent: [Int: (from: Int, proof: LeadsToProof)],
        goal: Int,
        nodes: [(name: String, expr: Expr)]
    ) -> LeadsToProof {
        var steps: [(from: Int, to: Int, proof: LeadsToProof)] = []
        var current = goal
        while let step = parent[current] {
            steps.append((step.from, current, step.proof))
            current = step.from
        }
        steps.reverse()
        let method = steps.map { step in
            "\(nodes[step.from].name) ~> \(nodes[step.to].name) "
                + "by \(step.proof.method)"
        }.joined(separator: "; ")
        var proof = LeadsToProof(
            method: method,
            fairActions: steps.reduce(into: Set<String>()) {
                $0.formUnion($1.proof.fairActions)
            },
            obligations: steps.reduce(0) { $0 + $1.proof.obligations })
        proof.strongFairActions = steps.reduce(
            into: Set<String>()
        ) { $0.formUnion($1.proof.strongFairActions) }
        return proof
    }

    /// One chain edge `R ~> S`: WF1 with each fair instance,
    /// a variant with each fair instance, and SF1 where the
    /// instance is strongly fair and enabledness does not
    /// hold throughout.
    mutating func proveEdge(
        from: (name: String, expr: Expr),
        to: (name: String, expr: Expr),
        allowSF1: Bool
    ) -> LeadsToOutcome {
        let key = EdgeKey(
            allowSF1: allowSF1, from: from.expr, to: to.expr)
        if let cached = edgeCache[key] { return cached }
        let outcome = proveEdgeUncached(
            from: from, to: to, allowSF1: allowSF1)
        edgeCache[key] = outcome
        return outcome
    }

    mutating func proveEdgeUncached(
        from: (name: String, expr: Expr),
        to: (name: String, expr: Expr),
        allowSF1: Bool
    ) -> LeadsToOutcome {
        let notTarget = Expr(
            .unary(.not, to.expr), line: to.expr.line)
        let assumptions = invariantHypothesis + [from.expr]
        let pendingAssumptions = assumptions + [notTarget]
        var reasons: [String] = []

        for instance in fairInstances {
            let call = instance.action.callDescription(
                arguments: instance.arguments)
            guard let enabled = enabledExpression(
                action: instance.action,
                arguments: instance.arguments)
            else {
                reasons.append(
                    "ENABLED <<\(call)>> cannot be written as "
                        + "a state predicate (relational or "
                        + "trapping action)")
                continue
            }
            // Enabled until the target: WF1's obligation.
            // Strong fairness does not need it (SF1 below),
            // so a failure here only closes the weak rules.
            // The weak path reports the counterexample
            // state, so it asks for the full outcome; the
            // SF1 path reads only provedness.
            let canUseSF1 = allowSF1
                && instance.fairness == .strong
            let enabledAlways = proveImplicationCached(
                assumptions: pendingAssumptions,
                goal: enabled, provedOnly: canUseSF1)
            if !enabledAlways.isProvedOutcome && !canUseSF1 {
                reasons.append(
                    "\(call) is not provably enabled while "
                        + "\(from.name) holds and \(to.name) "
                        + "does not: "
                        + enabledAlways.reasonText)
                continue
            }
            // The SF1 enabledness premise, proved lazily
            // (see `sf1Proof`) and once per instance.
            var premiseOutcome: LeadsToOutcome?
            // Preservation, and the fair step reaches.
            let preservation = proveStepCached(
                assumptions: pendingAssumptions,
                goal: Expr(
                    .binary(.or, to.expr, from.expr),
                    line: to.expr.line),
                goalName: "\(to.name) or \(from.name)")
            if preservation.isProved {
                let fairStep = proveStepCached(
                    assumptions: pendingAssumptions,
                    goal: to.expr, goalName: to.name,
                    instances: [(instance.action, instance.arguments)],
                    includeStuttering: false)
                if fairStep.isProved {
                    if enabledAlways.isProvedOutcome {
                        return .proved(LeadsToProof(
                            method: "WF1 with fair \(call)",
                            fairActions: [instance.action.name],
                            obligations: 3))
                    }
                    if let proof = sf1Proof(
                        instance: instance, enabled: enabled,
                        from: from, to: to, notTarget: notTarget,
                        method: "preserved until the target, "
                            + "and the fair step reaches it",
                        obligations: 2,
                        premiseOutcome: &premiseOutcome)
                    {
                        return .proved(proof)
                    }
                } else {
                    reasons.append(
                        "a \(call) step does not provably reach "
                            + "\(to.name)")
                }
            }
            // Variant: bounded, non-increasing, and the fair
            // step decreases it or reaches the target. A
            // user-supplied ranking is tried first. The
            // obligations are asked cheapest-first: the
            // decreasing step ranges over the one fair
            // instance and refutes most candidates, while
            // non-increasing ranges over every action and
            // is the expensive half to prove; all three are
            // still required, so the outcome is unchanged.
            // Two refutations close the whole loop before
            // it starts: a refuted preservation step (a
            // step leaving both predicates) refutes every
            // variant's non-increasing step with the same
            // witness, and a failed SF1 enabledness premise
            // with enabledness unproved leaves no rule a
            // variant could discharge the edge by.
            let preservationRefuted: Bool
            if case .refuted = preservation {
                preservationRefuted = true
            } else {
                preservationRefuted = false
            }
            for variant in preservationRefuted
                ? [] : variantCandidates() {
                if !enabledAlways.isProvedOutcome,
                   case .unproven = premiseOutcome {
                    break
                }
                // Candidate pruning: a ranking the pending
                // assumptions already force below zero can
                // never discharge the bounded obligation
                // (it refutes or stays unproven, and either
                // way the candidate is skipped), so do not
                // spend the obligation on it. Only the
                // plain arithmetic rankings are checked;
                // indicator and count rankings are bounded
                // by construction and would only spend the
                // check.
                let plainRanking: Bool
                switch variant.expr.kind {
                case .identifier, .unary(.negate, _),
                     .binary(.add, _, _),
                     .binary(.subtract, _, _),
                     .binary(.multiply, _, _):
                    plainRanking = true
                default:
                    plainRanking = false
                }
                if plainRanking, variantForcedBelowZero(
                    pendingAssumptions: pendingAssumptions,
                    variant: variant.expr)
                {
                    continue
                }
                let bounded = proveImplicationCached(
                    assumptions: pendingAssumptions,
                    goal: Expr(
                        .binary(
                            .greaterOrEqual, variant.expr,
                            Expr(.literal(.int(0)), line: 0)),
                        line: variant.expr.line))
                guard bounded.isProvedOutcome else { continue }
                let binding = (
                    name: "__variantBefore", before: variant.expr)
                let boundName = Expr(
                    .identifier(binding.name), line: 0)
                let decreasing = proveStepCached(
                    assumptions: pendingAssumptions,
                    goal: Expr(
                        .binary(
                            .or, to.expr,
                            Expr(
                                .binary(
                                    .less, variant.expr, boundName),
                                line: 0)),
                        line: 0),
                    goalName: "\(to.name) or variant "
                        + "\(variant.name) decreasing",
                    instances: [(instance.action, instance.arguments)],
                    includeStuttering: false,
                    bindings: [binding])
                guard decreasing.isProved else { continue }
                let nonIncreasing = proveStepCached(
                    assumptions: pendingAssumptions,
                    goal: Expr(
                        .binary(
                            .or, to.expr,
                            Expr(
                                .binary(
                                    .and, from.expr,
                                    Expr(
                                        .binary(
                                            .lessOrEqual,
                                            variant.expr, boundName),
                                        line: 0)),
                                line: 0)),
                        line: 0),
                    goalName: "\(to.name) or \(from.name) with "
                        + "variant \(variant.name) not increasing",
                    bindings: [binding])
                if nonIncreasing.isProved {
                    if enabledAlways.isProvedOutcome {
                        return .proved(LeadsToProof(
                            method: "variant \(variant.name) with "
                                + "fair \(call)",
                            fairActions: [instance.action.name],
                            obligations: 4))
                    }
                    if let proof = sf1Proof(
                        instance: instance, enabled: enabled,
                        from: from, to: to, notTarget: notTarget,
                        method: "variant \(variant.name) "
                            + "decreases under the fair step",
                        obligations: 3,
                        premiseOutcome: &premiseOutcome)
                    {
                        return .proved(proof)
                    }
                }
            }
            if canUseSF1, !enabledAlways.isProvedOutcome,
               case .unproven(let reason) = premiseOutcome {
                reasons.append(
                    "SF1 with \(call) needs the action enabled "
                        + "infinitely often while \(from.name) "
                        + "holds and \(to.name) does not, which "
                        + "the obligations do not prove: "
                        + reason)
            } else {
                reasons.append(
                    "no variant candidate decreases under \(call) "
                        + "while \(from.name) holds")
            }
        }
        return .unproven(
            reason: reasons.first
                ?? "no fair action discharges \(from.name) ~> "
                    + "\(to.name)")
    }

    /// SF1's enabledness premise for one strongly fair
    /// instance: while the target has not held, the action
    /// is enabled again eventually (`R /\ ~S ~> ENABLED
    /// <<A>> \/ S`), so under strong fairness it cannot
    /// be starved by being switched off. The premise
    /// search uses only the weak rules, so it cannot circle
    /// back through strong fairness. Nil when the premise
    /// does not prove; the outcome is cached in
    /// `premiseOutcome` across the WF1 and variant forms.
    mutating func sf1Proof(
        instance: (
            action: AnalyzedAction, arguments: [Value],
            fairness: Fairness
        ),
        enabled: Expr,
        from: (name: String, expr: Expr),
        to: (name: String, expr: Expr),
        notTarget: Expr,
        method: String,
        obligations: Int,
        premiseOutcome: inout LeadsToOutcome?
    ) -> LeadsToProof? {
        guard instance.fairness == .strong else { return nil }
        if premiseOutcome == nil {
            let pending = Expr(
                .binary(.and, from.expr, notTarget),
                line: from.expr.line)
            let enabledOrTarget = Expr(
                .binary(.or, enabled, to.expr),
                line: to.expr.line)
            premiseOutcome = proveLeadsTo(
                from: pending, to: enabledOrTarget,
                allowSF1: false)
        }
        guard case .proved(let premise) = premiseOutcome
        else { return nil }
        let call = instance.action.callDescription(
            arguments: instance.arguments)
        var proof = LeadsToProof(
            method: "SF1 with strong-fair \(call) "
                + "(\(method); enabled infinitely "
                + "often: \(premise.method))",
            fairActions: premise.fairActions
                .union([instance.action.name]),
            obligations: obligations + premise.obligations)
        proof.strongFairActions = premise.strongFairActions
            .union([instance.action.name])
        return proof
    }

    /// `ENABLED <<A(arguments)>>_vars` as a state predicate:
    /// some path's guards hold and its assignments change a
    /// variable. Nil for relational paths and for guards or
    /// assignments that can trap, where the written form
    /// would not mean enabledness.
    mutating func enabledExpression(
        action: AnalyzedAction, arguments: [Value]
    ) -> Expr? {
        let key = EnabledKey(
            action: action.name, arguments: arguments)
        if let cached = enabledCache[key] { return cached }
        let expression = enabledExpressionUncached(
            action: action, arguments: arguments)
        enabledCache[key] = expression
        return expression
    }

    func enabledExpressionUncached(
        action: AnalyzedAction, arguments: [Value]
    ) -> Expr? {
        let operatorsByName = model.operatorsByName
        let parameterValues = Dictionary(
            uniqueKeysWithValues: zip(
                action.parameters.map(\.name), arguments))
        func prepared(_ expression: Expr) -> Expr? {
            let expanded = expandOperators(
                expression, operators: operatorsByName)
            if containsTrappingOperation(expanded, model: model) {
                return nil
            }
            return substituting(
                expanded, replacementFreeNames: [],
                replace: { name in
                    parameterValues[name].map {
                        Expr(.literal($0), line: expression.line, column: expression.column)
                    }
                })
        }
        var pathPredicates: [Expr] = []
        for path in action.paths {
            if !path.primeConstraints.isEmpty { return nil }
            var conjuncts: [Expr] = []
            for guardExpression in path.guards {
                guard let preparedGuard = prepared(guardExpression)
                else { return nil }
                conjuncts.append(preparedGuard)
            }
            var changes: [Expr] = []
            var definitelyChanges = false
            for assignment in path.assignments {
                guard let value = prepared(assignment.value)
                else { return nil }
                // An unchanged assignment never changes the
                // state; its `x # x` change term would only
                // put the enabledness predicate outside the
                // fragments that can decide it.
                if case .identifier(let read) = value.kind,
                   read == assignment.name {
                    continue
                }
                // An assignment that changes its variable in
                // every state (`b' = b + (IF ... THEN 2 ELSE
                // -1)`, an EXCEPT entry `@ - 1`) makes the
                // whole change conjunct true; spelling it
                // out would put the enabledness predicate
                // outside the fragments that can decide it,
                // for no information.
                if assignmentDefinitelyChanges(
                    name: assignment.name, value: value) {
                    definitelyChanges = true
                    continue
                }
                changes.append(Expr(
                    .binary(
                        .notEqual,
                        Expr(
                            .identifier(assignment.name),
                            line: assignment.value.line),
                        value),
                    line: assignment.value.line))
            }
            if !definitelyChanges {
                guard let changed = changes.reduce(nil as Expr?, {
                    partial, change in
                    partial.map {
                        Expr(
                            .binary(.or, $0, change),
                            line: change.line)
                    } ?? change
                }) else {
                    continue
                }
                conjuncts.append(changed)
            }
            if conjuncts.isEmpty {
                conjuncts.append(
                    Expr(.literal(.bool(true)), line: 0))
            }
            // No `true` seed: a literal conjunct's negation
            // is outside the linear fragment, which would
            // leave that branch undecided.
            pathPredicates.append(conjuncts.dropFirst().reduce(
                conjuncts[0]
            ) {
                Expr(.binary(.and, $0, $1), line: $1.line)
            })
        }
        return pathPredicates.reduce(nil as Expr?) { partial, path in
            partial.map {
                Expr(.binary(.or, $0, path), line: path.line)
            } ?? path
        }
    }


    /// Whether an assignment value differs from the
    /// variable's current value in every state: a nonzero
    /// literal offset (possibly conditional, every branch
    /// nonzero), or an EXCEPT/dictionary update moving one
    /// entry by a nonzero literal. The value has already
    /// been checked trap-free by `prepared`.
    func assignmentDefinitelyChanges(
        name: String, value: Expr
    ) -> Bool {
        func nonzeroLiteral(_ expr: Expr) -> Bool {
            if case .literal(.int(let amount)) = expr.kind {
                return amount != 0
            }
            if case .unary(.negate, let inner) = expr.kind {
                return nonzeroLiteral(inner)
            }
            if case .conditional(_, let then, let otherwise)
                = expr.kind {
                return nonzeroLiteral(then)
                    && nonzeroLiteral(otherwise)
            }
            return false
        }
        func offsetFrom(_ base: String, _ expr: Expr) -> Bool {
            switch expr.kind {
            case .binary(.add, let left, let right),
                 .binary(.subtract, let left, let right):
                if case .identifier(let read) = left.kind,
                   read == base {
                    return nonzeroLiteral(right)
                }
                if case .identifier(let read) = right.kind,
                   read == base, case .binary(.add, _, _) = expr.kind {
                    return nonzeroLiteral(left)
                }
                return false
            case .conditional(_, let then, let otherwise):
                return offsetFrom(base, then)
                    && offsetFrom(base, otherwise)
            default:
                return false
            }
        }
        switch value.kind {
        case .except(let base, let updates):
            guard case .identifier(let read) = base.kind,
                  read == name else { return false }
            return updates.contains { offsetFrom("@", $0.value) }
        case .dictionaryUpdate(let base, _, let updated):
            guard case .identifier(let read) = base.kind,
                  read == name,
                  case .binary(let op, let left, let right)
                    = updated.kind,
                  op == .add || op == .subtract,
                  nonzeroLiteral(right)
            else { return false }
            // The updated entry's old value, read back from
            // the base dictionary.
            switch left.kind {
            case .index(let inner, _), .tlaIndex(let inner, _),
                 .member(let inner, _):
                if case .identifier(let innerRead) = inner.kind {
                    return innerRead == name
                }
                return false
            default:
                return false
            }
        default:
            return offsetFrom(name, value)
        }
    }

    // MARK: Candidates

    /// Intermediate predicates: Bool operators, and
    /// variable/literal equalities (and disequalities) for
    /// literals the model compares variables against.

    mutating func predicateCandidates(
        target: Expr
    ) -> [(name: String, expr: Expr)] {
        // The candidate set is drawn from the model alone
        // (the target is not consulted), so it is computed
        // once per engine however many searches ask.
        if let predicateCandidateCache {
            return predicateCandidateCache
        }
        let candidates = predicateCandidatesUncached()
        predicateCandidateCache = candidates
        return candidates
    }

    func predicateCandidatesUncached(
    ) -> [(name: String, expr: Expr)] {
        let operatorsByName = model.operatorsByName
        var candidates: [(String, Expr)] = []
        for op in model.allOperators
        where op.parameters.isEmpty {
            // Action properties/constraints and views are
            // step or identity predicates, not staging
            // predicates. Everything else parameterless and
            // Bool is a candidate, helpers included: a TLA+
            // definition (`Inv == ...`) carries the helper
            // kind, and excluding it would hide exactly the
            // invariant-shaped staging predicate a theorem
            // proof chains through.
            if op.kind == .actionProperty
                || op.kind == .actionConstraint
                || op.kind == .view {
                continue
            }
            let expanded = expandOperators(
                op.expression, operators: operatorsByName)
            // A TLA+ definition like Next or Spec is not
            // a state predicate: prime or temporal
            // content would make the obligations mean
            // something else, so it is not a candidate.
            if containsPrime(expanded)
                || containsTemporalOperator(expanded)
                || firstImpureName(in: expanded) != nil
                || !isPredicateShapedExpression(expanded) {
                continue
            }
            candidates.append((op.name, expanded))
        }
        // Literals compared against each variable anywhere
        // in operators, guards, and assignments, plus the
        // initial values.
        var literals: [String: [Value]] = [:]
        func collect(_ expression: Expr) {
            if case .binary(let op, let left, let right)
                = expression.kind,
               [.equal, .notEqual, .less, .lessOrEqual,
                .greater, .greaterOrEqual].contains(op) {
                for (side, other) in [(left, right), (right, left)] {
                    if case .identifier(let name) = side.kind,
                       case .literal(let value) = other.kind,
                       model.variableIndex(of: name) != nil,
                       !(literals[name]?.contains(value) ?? false) {
                        literals[name, default: []].append(value)
                    }
                }
            }
            for child in expressionChildren(of: expression) {
                collect(child)
            }
        }
        for op in model.allOperators { collect(op.expression) }
        for action in model.actions {
            for path in action.paths {
                path.guards.forEach(collect)
                path.assignments.forEach { collect($0.value) }
            }
        }
        for (index, variable) in model.variables.enumerated() {
            if let initial = model.initialStates.first,
               index < initial.count,
               !(literals[variable.name]?.contains(initial[index])
                   ?? false) {
                literals[variable.name, default: []]
                    .append(initial[index])
            }
        }
        for variable in model.variables {
            for value in literals[variable.name] ?? [] {
                if case .int = value {
                    let identifier = Expr(
                        .identifier(variable.name),
                        line: variable.line)
                    let literal = Expr(
                        .literal(value), line: variable.line)
                    for (op, symbol) in [
                        (BinaryOperator.greater, ">"),
                        (.greaterOrEqual, ">="),
                        (.less, "<"),
                        (.lessOrEqual, "<="),
                    ] {
                        candidates.append((
                            "\(variable.name) \(symbol) \(value)",
                            Expr(
                                .binary(op, identifier, literal),
                                line: variable.line)))
                    }
                }
                let identifier = Expr(
                    .identifier(variable.name), line: variable.line)
                let literal = Expr(.literal(value), line: variable.line)
                candidates.append((
                    "\(variable.name) = \(value)",
                    Expr(
                        .binary(.equal, identifier, literal),
                        line: variable.line)))
                candidates.append((
                    "\(variable.name) # \(value)",
                    Expr(
                        .binary(.notEqual, identifier, literal),
                        line: variable.line)))
            }
            // A TLA+ variable has no declared type; one
            // compared against Bool literals is read as a
            // Bool all the same.
            let comparedToBool = (literals[variable.name] ?? [])
                .contains {
                    if case .bool = $0 { return true }
                    return false
                }
            if model.variableTypes[variable.name] == .bool
                || comparedToBool {
                candidates.append((
                    variable.name,
                    Expr(.identifier(variable.name), line: variable.line)))
                candidates.append((
                    "not \(variable.name)",
                    Expr(
                        .unary(
                            .not,
                            Expr(
                                .identifier(variable.name),
                                line: variable.line)),
                        line: variable.line)))
            }
        }
        // Deduplicate and cap: the chain search is quadratic
        // in candidates, each edge a handful of obligations.
        var unique: [(String, Expr)] = []
        for candidate in candidates
        where !unique.contains(where: { $0.1 == candidate.1 }) {
            unique.append(candidate)
        }
        return Array(unique.prefix(32))
    }

    /// Ranking candidates: the user-supplied variant first,
    /// then integer variables and computed properties and
    /// their negations, enum ordinals both ways, Bool
    /// variables as 0/1, collection counts, and indicators
    /// of variable/literal equalities the model compares
    /// against (a string state variable's progress toward
    /// one of its values).
    mutating func variantCandidates() -> [(name: String, expr: Expr)] {
        if let variantCandidateCache {
            return variantCandidateCache
        }
        let operatorsByName = model.operatorsByName
        var candidates: [(String, Expr)] = []
        if let userVariant {
            let expanded = expandOperators(
                userVariant.expression,
                operators: operatorsByName)
            if !containsPrime(expanded)
                && !containsTemporalOperator(expanded)
                && firstImpureName(in: expanded) == nil {
                candidates.append((
                    "user variant `\(userVariant.name)`",
                    expanded))
            }
        }
        func add(_ name: String, _ expr: Expr) {
            // A ranking the linear fragment cannot read
            // (a tuple definition, a record-valued variable
            // under its placeholder type) would only spend
            // obligations failing; skip it. The user variant
            // above is exempt: it was asked for by name.
            guard isLinearRanking(model: model, expression: expr)
            else { return }
            candidates.append((name, expr))
            candidates.append((
                "-\(name)",
                Expr(.unary(.negate, expr), line: expr.line, column: expr.column)))
        }
        for variable in model.variables {
            let identifier = Expr(
                .identifier(variable.name), line: variable.line)
            switch model.variableTypes[variable.name] {
            case .int:
                add(variable.name, identifier)
            case .bool:
                add(variable.name, Expr(
                    .conditional(
                        condition: identifier,
                        then: Expr(.literal(.int(1)), line: 0),
                        else: Expr(.literal(.int(0)), line: 0)),
                    line: variable.line))
            case .enumeration(let typeName, let cases)
            where cases.allSatisfy({ $0.payloads.isEmpty }):
                var ordinal = Expr(
                    .literal(.int(cases.count - 1)), line: 0)
                for (index, caseName) in cases.enumerated().reversed()
                where index < cases.count - 1 {
                    ordinal = Expr(
                        .conditional(
                            condition: Expr(
                                .binary(
                                    .equal, identifier,
                                    Expr(
                                        .literal(.enumeration(
                                            typeName: typeName,
                                            caseName: caseName.name)),
                                        line: 0)),
                                line: 0),
                            then: Expr(.literal(.int(index)), line: 0),
                            else: ordinal),
                        line: variable.line)
                }
                add("\(variable.name) ordinal", ordinal)
                var reversed = Expr(
                    .literal(.int(0)), line: 0)
                for (index, caseName) in cases.enumerated().reversed()
                where index < cases.count - 1 {
                    reversed = Expr(
                        .conditional(
                            condition: Expr(
                                .binary(
                                    .equal, identifier,
                                    Expr(
                                        .literal(.enumeration(
                                            typeName: typeName,
                                            caseName: caseName.name)),
                                        line: 0)),
                                line: 0),
                            then: Expr(
                                .literal(
                                    .int(cases.count - 1 - index)),
                                line: 0),
                            else: reversed),
                        line: variable.line)
                }
                candidates.append((
                    "\(variable.name) ordinal from last",
                    reversed))
            case .array, .set:
                add("\(variable.name).count", Expr(
                    .member(base: identifier, name: "count"),
                    line: variable.line))
            default:
                continue
            }
        }
        // Parameterless Int operators, helpers included: a
        // TLA+ definition (`AliceBalance == balances.alice`)
        // carries the helper kind, and is exactly the
        // ranking a record-field model needs.
        for op in model.allOperators
        where op.parameters.isEmpty
            && op.kind != .actionProperty
            && op.kind != .actionConstraint
            && op.kind != .view {
            let expanded = expandOperators(
                op.expression, operators: operatorsByName)
            if containsPrime(expanded)
                || containsTemporalOperator(expanded)
                || firstImpureName(in: expanded) != nil
                || isPredicateShapedExpression(expanded) {
                continue
            }
            add(op.name, expanded)
        }
        // Indicators of variable/literal equalities, for
        // state variables with no ordinal of their own
        // (a TLA+ string state, say): progress is reaching
        // or leaving one compared value.
        var comparedLiterals: [String: [Value]] = [:]
        func collectComparisons(_ expression: Expr) {
            if case .binary(let op, let left, let right)
                = expression.kind,
               op == .equal || op == .notEqual {
                for (side, other) in [(left, right), (right, left)] {
                    if case .identifier(let name) = side.kind,
                       case .literal(let value) = other.kind,
                       model.variableIndex(of: name) != nil,
                       !(comparedLiterals[name]?.contains(value)
                           ?? false) {
                        comparedLiterals[name, default: []]
                            .append(value)
                    }
                }
            }
            for child in expressionChildren(of: expression) {
                collectComparisons(child)
            }
        }
        for op in model.allOperators {
            collectComparisons(op.expression)
        }
        for action in model.actions {
            for path in action.paths {
                path.guards.forEach(collectComparisons)
                path.assignments.forEach {
                    collectComparisons($0.value)
                }
            }
        }
        for variable in model.variables {
            for value in comparedLiterals[variable.name] ?? [] {
                let identifier = Expr(
                    .identifier(variable.name),
                    line: variable.line)
                candidates.append((
                    "\(variable.name) is \(value)",
                    Expr(
                        .conditional(
                            condition: Expr(
                                .binary(
                                    .equal, identifier,
                                    Expr(
                                        .literal(value),
                                        line: variable.line)),
                                line: variable.line),
                            then: Expr(.literal(.int(1)), line: 0),
                            else: Expr(.literal(.int(0)), line: 0)),
                        line: variable.line)))
            }
        }
        var unique: [(String, Expr)] = []
        for candidate in candidates
        where !unique.contains(where: { $0.1 == candidate.1 }) {
            unique.append(candidate)
        }
        variantCandidateCache = unique
        return unique
    }

    // MARK: State predicates

    /// The exact initial states as one predicate, when
    /// there are few enough to write down.
    func initialPredicate() -> Expr? {
        guard !model.initialStates.isEmpty,
              model.initialStates.count <= 32
        else { return nil }
        let disjuncts = model.initialStates.map { state in
            zip(model.variables, state).map { variable, value in
                Expr(
                    .binary(
                        .equal,
                        Expr(
                            .identifier(variable.name),
                            line: variable.line),
                        Expr(.literal(value), line: variable.line)),
                    line: variable.line)
            }.reduce(nil as Expr?) { partial, conjunct in
                partial.map {
                    Expr(.binary(.and, $0, conjunct), line: conjunct.line)
                } ?? conjunct
            } ?? Expr(.literal(.bool(true)), line: 0)
        }
        return disjuncts.reduce(nil as Expr?) { partial, disjunct in
            partial.map {
                Expr(.binary(.or, $0, disjunct), line: disjunct.line)
            } ?? disjunct
        }
    }

    /// The proved invariant conjunction, or TRUE.
    func invariantPredicate() -> Expr {
        invariantHypothesis.dropFirst().reduce(
            invariantHypothesis.first
                ?? Expr(.literal(.bool(true)), line: 0)
        ) {
            Expr(.binary(.and, $0, $1), line: $1.line)
        }
    }

    // MARK: Checker fallback

    /// A lasso refutes; an exhausted graph proves for this
    /// finite model. Skipped where pruning would change the
    /// behavior set the proof is about.
    func checkerFallback(
        property: AnalyzedTemporalProperty,
        unprovenReason: String
    ) -> TemporalProofResult.Status {
        let pruned = model.viewName != nil
            || !model.symmetryPermutations.isEmpty
            || !model.refinements.isEmpty
        if pruned || model.assumeOnly {
            return .unproven(reason: unprovenReason)
        }
        let result: CheckResult
        do throws(TLAError) {
            result = try runCheck(
                model: model, maxStates: 10_000,
                checkDeadlock: false, options: CheckOptions())
        } catch {
            return .unproven(reason: unprovenReason)
        }
        switch result {
        case .temporalViolated(let violation)
        where violation.property == property.name:
            return .refuted(violation)
        case .noViolationExhausted(let explored)
        where model.constraints.isEmpty
            && model.actionConstraints.isEmpty:
            return .proved(
                method: "exhaustive finite graph (\(explored) "
                    + "states, SCC liveness check); the "
                    + "obligations did not discharge it: "
                    + unprovenReason)
        default:
            return .unproven(reason: unprovenReason)
        }
    }
}

extension ImplicationOutcome {
    var isProvedOutcome: Bool {
        if case .proved = self { return true }
        return false
    }

    var reasonText: String {
        switch self {
        case .proved:
            return "proved"
        case .refutedState(let state):
            let rendered = state.map { "\($0.name) = \($0.value)" }
                .joined(separator: ", ")
            return "counterexample state \(rendered)"
        case .unproven(let reason):
            return reason
        }
    }
}

/// Whether an expression can trap when evaluated, so that
/// writing it into an ENABLED predicate would not mean
/// enabledness. A subscript into a model dictionary at a
/// key of its total domain cannot trap: the dictionary
/// holds every key by construction.
func containsTrappingOperation(
    _ expression: Expr, model: AnalyzedModel
) -> Bool {
    switch expression.kind {
    case .binary(.divide, _, _), .binary(.remainder, _, _),
         .binary(.tlaDivide, _, _), .binary(.tlaRemainder, _, _),
         .tlaIndex, .unwrap, .trap, .choose:
        return true
    case .index(let base, let key):
        // A dictionary variable, or one updated in place
        // (sequential subscript assignments fold into
        // updates of the same total dictionary).
        func dictionaryKeys(of base: Expr) -> [Value]? {
            switch base.kind {
            case .identifier(let name):
                if case .dictionary(_, _, let keys) =
                    model.variableTypes[name]
                    ?? model.constantTypes[name] {
                    return keys
                }
                return nil
            case .dictionaryUpdate(let inner, _, _):
                return dictionaryKeys(of: inner)
            default:
                return nil
            }
        }
        if let keys = dictionaryKeys(of: base),
           case .literal(let value) = key.kind,
           keys.contains(value) {
            return expressionChildren(of: base).contains {
                containsTrappingOperation($0, model: model)
            } || containsTrappingOperation(key, model: model)
        }
        return true
    case .member(_, let name) where name == "first":
        return true
    default:
        return expressionChildren(of: expression).contains {
            containsTrappingOperation($0, model: model)
        }
    }
}

extension AnalyzedModel {
    func variableIndex(of name: String) -> Int? {
        variables.firstIndex { $0.name == name }
    }
}
