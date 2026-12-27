/// A single execution path through an action: guard conditions that must
/// hold for the action to be enabled, and the resulting assignments.
/// Assignment right-hand sides refer to the pre-state (sequential Swift
/// semantics are compiled away by substitution).
struct ActionPath: Equatable, Sendable {
    var guards: [Expr] = []
    var assignments: [(name: String, value: Expr)] = []
    /// `if let` / `guard let` bindings: name -> unwrapped pre-state
    /// expression, substituted wherever the name is read.
    var bindings: [(name: String, value: Expr)] = []
    var localTypes: [String: ValueType] = [:]
    /// Locals declared with `var` (assignable). `let` bindings, loop
    /// variables, parameters, and `if let` bindings are not in here.
    var mutableLocals: Set<String> = []
    /// The path hit a bare `return`: later statements do not run on it.
    var terminated = false
    /// The path hit a `break` / `continue` not yet consumed
    /// by its target loop or switch: later statements in
    /// the jumped-over region do not run on it, as after a
    /// `return`, until the target consumes it.
    var jump: Jump?

    enum Jump: Equatable, Sendable {
        case breakJump(label: String?)
        case continueJump(label: String?)

        var label: String? {
            switch self {
            case .breakJump(let label), .continueJump(let label):
                return label
            }
        }

        var isBreak: Bool {
            if case .breakJump = self { return true }
            return false
        }
    }

    /// Nothing more runs on this path until a loop or
    /// switch consumes its jump (a return is never
    /// consumed).
    var inactive: Bool { terminated || jump != nil }
    /// Relational conjuncts over primed variables (`x' > x`,
    /// `x' \in S`), from the TLA+ frontend. When non-empty the
    /// successor states are the predicate solver's solutions for
    /// these plus the assignments and UNCHANGED variables, instead
    /// of the single assignment successor.
    var primeConstraints: [Expr] = []
    var unchangedNames: [String] = []

    static func == (lhs: ActionPath, rhs: ActionPath) -> Bool {
        lhs.guards == rhs.guards
            && lhs.primeConstraints == rhs.primeConstraints
            && lhs.unchangedNames == rhs.unchangedNames
            && lhs.terminated == rhs.terminated
            && lhs.jump == rhs.jump
            && lhs.localTypes == rhs.localTypes
            && lhs.mutableLocals == rhs.mutableLocals
            && lhs.assignments.count == rhs.assignments.count
            && zip(lhs.assignments, rhs.assignments).allSatisfy { $0.name == $1.name && $0.value == $1.value }
            && lhs.bindings.count == rhs.bindings.count
            && zip(lhs.bindings, rhs.bindings).allSatisfy { $0.name == $1.name && $0.value == $1.value }
    }

    /// Everything substituted into a read on this path: bindings and
    /// already-assigned state variables, both referring to the pre-state.
    var substitutions: [(name: String, value: Expr)] {
        bindings + assignments
    }
}

/// How many iterations a `while` / `repeat`-`while` loop
/// unrolls at analysis time, as a `for` range unrolls at
/// most 100 iterations. A loop that has not exited at the
/// cap traps: the check crashes with a trace naming the
/// limit, rather than silently truncating the loop's
/// transitions (which could hide a violation) or disabling
/// the action. In the generated TLA+ the cap path's trap
/// prints as FALSE, so TLC sees no successor there where
/// the checker crashes -- the checker is the stricter of
/// the two, as with integer overflow.
let whileUnrollLimit = 100

func whileUnrollTrapMessage(repeatFirst: Bool) -> String {
    "\(repeatFirst ? "repeat-while" : "while") loop did not exit "
        + "within \(whileUnrollLimit) unrolled iterations; the loop "
        + "is unrolled at analysis time, so bound it (a counter, a "
        + "queue length, a flag the body clears) or spell it as a "
        + "'for' over a finite sequence"
}

/// How many iterations a `for` over a dynamic array
/// unrolls at analysis time, as a `while` loop does: each
/// index branches on the length condition against the
/// array as it stood at loop entry, and an array longer
/// than the cap traps instead of silently truncating the
/// iteration.
let dynamicArrayUnrollLimit = 100

func dynamicArrayTrapMessage() -> String {
    "for loop over a dynamic array did not finish within "
        + "\(dynamicArrayUnrollLimit) unrolled iterations; the "
        + "array is longer than the unroll cap, and the loop is "
        + "unrolled at analysis time, so bound the array's length "
        + "(a capacity guard) or iterate a finite sequence"
}

/// An action parameter with its type resolved (an enum parameter's domain
/// is the enum's cases).
struct AnalyzedParameter: Equatable, Sendable {
    let label: String?
    let name: String
    /// The interned id of `name`, for environment writes
    /// without hashing (see Interning.swift).
    let nameID: Int
    let type: ValueType
    let line: Int

    init(
        label: String?, name: String, type: ValueType, line: Int,
        domainOverride: [Value]? = nil, nameID: Int? = nil
    ) {
        self.label = label
        self.name = name
        self.nameID = nameID ?? NameInterner.id(for: name)
        self.type = type
        self.line = line
        self.domainOverride = domainOverride
    }
    /// An explicit finite domain: a TLA+ action's
    /// `\E x \in S : ...` binder, the source frontend's
    /// `@bounded` tag, the DSL's `Param(..., in:)`, or the
    /// macros' `@Bounded`. Nil means the domain comes from the
    /// type (the tla-ts bounds).
    var domainOverride: [Value]?

    var domain: [Value] { domainOverride ?? type.domain }
}

enum Fairness: Equatable, Sendable {
    case weak
    case strong
}

struct AnalyzedAction: Equatable, Sendable {
    let name: String
    /// Mutable so the DSL frontend can attach an explicit
    /// parameter bound (`domainOverride`) after analysis.
    var parameters: [AnalyzedParameter]
    var paths: [ActionPath]
    let line: Int
    var fairness: Fairness?

    /// The call as it appears in a counterexample trace, with Swift argument
    /// labels: `deposit(amount: -3)`, `deposit(-3)`, `deposit(by: -3)`.
    func callDescription(arguments: borrowing [Value]) -> String {
        guard !parameters.isEmpty else { return name }
        // Index in place: zipping copied each parameter (its
        // strings and domain) per call description.
        let parts = parameters.indices.map { index in
            parameters[index].label.map {
                "\($0): \(arguments[index])"
            } ?? "\(arguments[index])"
        }
        return "\(name)(\(parts.joined(separator: ", ")))"
    }
}

struct AnalyzedInvariant: Equatable, Sendable {
    let name: String
    var expression: Expr
    let line: Int
    /// A `.cfg PROPERTY` state predicate: TLC checks it only in
    /// the initial state and reports a temporal violation, unlike
    /// `[]P`, which is checked in every state.
    var initialOnly = false
    var isProperty = false
}

/// One captured environment binding, keyed by interned
/// name id: installation on each invocation used to
/// re-intern every captured name through the interner lock
/// and hash it into string dictionaries, which the
/// timeout-model profiles showed per LET / LAMBDA call.
/// Captures are collected once, by id, and installed by id.
struct CapturedValue: Equatable, Sendable {
    let id: Int
    let value: Value
}

/// One captured operator binding, by interned name id
/// (see `CapturedValue`). The box in scope is kept
/// itself: installing a capture per call used to
/// allocate a fresh box around a copy of the operator
/// and drop its memoised value (slice 132).
struct CapturedOperator: Equatable, Sendable {
    let id: Int
    let box: OperatorBox

    var binding: AnalyzedOperator { box.value }

    static func == (
        left: CapturedOperator, right: CapturedOperator
    ) -> Bool {
        left.id == right.id && left.box.value == right.box.value
    }
}

/// A pure helper, a computed property, or an invariant, analysed to a
/// single expression and emitted as a TLA+ operator. Helpers take
/// parameters and read no state; computed properties and invariants
/// take none and may read state.
struct AnalyzedOperator: Equatable, Sendable {
    enum Kind: Equatable, Sendable {
        case helper
        case computed
        case invariant
        /// A Bool predicate carrying a temporal tag; the predicate is
        /// an operator, the property is checked over executions.
        case temporal
        /// A Bool predicate carrying `@constraint`; it cuts the search
        /// instead of being checked.
        case constraint
        /// A Bool predicate carrying `@always`: a rule about steps,
        /// reading the after state plainly and the before state
        /// through `before.<variable>` identifiers in its expression.
        case actionProperty
        /// A Bool predicate carrying `@actionConstraint`: transitions
        /// where it is false are pruned from the search.
        case actionConstraint
        /// A `@view` operator: its value, not the concrete state,
        /// is what deduplicates explored states.
        case view
    }

    let name: String
    /// The interned id of `name` (see Interning.swift).
    let nameID: Int
    let kind: Kind
    let parameters: [AnalyzedParameter]
    let returnType: ValueType
    var expression: Expr
    let line: Int
    /// For a step predicate, the before parameter's name: its
    /// expression reads `before.<variable>` identifiers.
    var beforeParameterName: String?
    /// Operator parameters by name, with their arities, for a TLA+
    /// definition like `Apply(f(_), a) == f(a)`. The argument is a
    /// LAMBDA or an operator name, bound in the operator table for
    /// the duration of the call, not evaluated to a value.
    var operatorParameters: [String: Int] = [:]
    /// Operator bindings captured where this operator was
    /// passed as an argument (a LAMBDA, or an operator name):
    /// the names its body references, resolved in the scope
    /// where the argument was written, rebound for the
    /// duration of each invocation. Without this, resolution
    /// is dynamic: `FoldLeft(op(_,_), ...)` passing
    /// `LAMBDA x, y : op(y, x)` to a callee whose operator
    /// parameter is also named `op` rebinds the body's `op`
    /// to the LAMBDA itself and recurses forever. Empty for
    /// operators that were never passed as arguments.
    var capturedOperators: [CapturedOperator] = []
    /// Environment values captured where a LAMBDA or a lazy
    /// function-constructor argument was written, for the
    /// names its body references, rebound for the duration of
    /// each invocation (parameters override them). The
    /// constructor case is `FoldLeftDomain(op, base, seq) ==
    /// FoldLeft(op, base, [i \in DOMAIN seq |-> i])`: the
    /// constructor stays lazy so `f[1]` need not enumerate
    /// its domain, but its `seq` is the caller's parameter,
    /// not the callee's same-named lazy parameter, which
    /// would otherwise evaluate the constructor in terms of
    /// itself forever.
    var capturedEnvironment: [CapturedValue] = []
    /// A parameterless LET binding: its first successful
    /// evaluation within the LET's scope is memoised in
    /// the OperatorBox, as a lexical binding's value is
    /// fixed for that scope. This is what makes a
    /// common-subexpression LET (composeActionPaths)
    /// evaluate once instead of per read.
    var cacheFirstValue = false

    init(
        name: String, kind: Kind, parameters: [AnalyzedParameter],
        returnType: ValueType, expression: Expr, line: Int,
        beforeParameterName: String? = nil,
        operatorParameters: [String: Int] = [:],
        nameID: Int? = nil
    ) {
        self.name = name
        self.nameID = nameID ?? NameInterner.id(for: name)
        self.kind = kind
        self.parameters = parameters
        self.returnType = returnType
        self.expression = expression
        self.line = line
        self.beforeParameterName = beforeParameterName
        self.operatorParameters = operatorParameters
    }

    var signature: OperatorSignature {
        OperatorSignature(parameters: parameters, returnType: returnType)
    }
}

enum TemporalKind: Equatable, Sendable {
    case eventually
    case alwaysEventually
    case eventuallyAlways
    case leadsTo
    /// `[](P => []Q)`: once P holds, Q holds forever after
    /// (SyncTerminationDetection's Quiescence). The
    /// predicate is P, the target is Q.
    case alwaysImpliesAlways
}

/// A user-supplied intermediate predicate for a temporal
/// proof chain (`@via` and its spellings).
struct ViaPredicate: Equatable, Sendable {
    let name: String
    let expression: Expr
}

struct AnalyzedTemporalProperty: Equatable, Sendable {
    let name: String
    let kind: TemporalKind
    let targetName: String?
    let line: Int
    /// A user-supplied ranking for temporal proof
    /// (`@variant` and its DSL/macro spellings): an integer
    /// state expression the prover tries before its
    /// automatic variant candidates. Proof-only; the
    /// checker and code generation ignore it.
    var variantName: String? = nil
    var variantExpression: Expr? = nil
    /// User-supplied intermediate predicates for the
    /// leads-to proof chain (`@via` and its DSL/macro
    /// spellings), in chain order: Bool state expressions
    /// the prover tries ahead of its automatic candidates.
    /// Proof-only, as the variant is.
    var viaPredicates: [ViaPredicate] = []
    /// `P => <>Q`: the property only binds when P holds in
    /// the initial state. Names a synthetic operator holding
    /// P; nil for the unconditional forms.
    var initialPredicateName: String? = nil
    /// `[]<><<A>>_e` / `<><<A>>_e`: the step formula A in
    /// step form (plain names read the after state,
    /// `before.<variable>` the before state) and the
    /// subscript expression e, evaluated in each state. The
    /// predicate operator holds TRUE everywhere; the property
    /// is that A-steps (A true, e changed) recur / occur.
    var stepExpression: Expr? = nil
    var stepSubscriptExpression: Expr? = nil
    /// `[]<>P \/ []<><<A>>_e` (the expansion of weak
    /// fairness, MCLiveWriteThroughCache): the predicate
    /// operator holds P, not TRUE, and the violating cycle
    /// must stay in the ¬P states as well as avoid A-steps.
    /// Without this flag a step property's allowed subgraph
    /// is every state.
    var stepPredicateRestricts: Bool = false

    /// The TLA+ definition name for the property itself, distinct from
    /// the predicate operator of the same base name.
    func definitionName(siblingCount: Int) -> String {
        guard siblingCount > 1 else { return "\(name)Property" }
        switch kind {
        case .eventually: return "\(name)EventuallyProperty"
        case .alwaysEventually: return "\(name)AlwaysEventuallyProperty"
        case .eventuallyAlways: return "\(name)EventuallyAlwaysProperty"
        case .leadsTo: return "\(name)LeadsTo\(targetName ?? "")Property"
        case .alwaysImpliesAlways:
            return "\(name)AlwaysImpliesAlwaysProperty"
        }
    }
}

struct OperatorSignature: Equatable, Sendable {
    let parameters: [AnalyzedParameter]
    let returnType: ValueType
}

/// One `@refines` mapping: the tagged function returns a dictionary
/// literal whose string keys are the abstract module's variables
/// and whose values are expressions over the concrete state, as
/// tla-ts's mapping function returns an object. `abstract` is
/// filled in by resolution against the supplied files
/// (Refinement.swift); analysis alone does not read files.
struct AnalyzedRefinement: Sendable {
    let name: String
    let target: String
    let specName: String?
    var fields: [(name: String, expression: Expr, type: ValueType?)]
    let line: Int
    var abstract: ResolvedRefinement?
}

/// The abstract contract a refinement maps to, resolved from a
/// `.tla` module (with its sibling `.cfg` constants) or a `.swift`
/// model. For a `.tla` target the specification is the named
/// `Spec` operator when one is given (its fairness and temporal
/// conjuncts transfer to the concrete graph), otherwise the
/// `Init` / `Next` pair. For a `.swift` target the abstract model
/// is checked on its own and the concrete model must refine its
/// reachable-state graph (the tla-ts `.tla.ts` semantics), so
/// `temporalProperties` and fairness do not transfer; a `@view`
/// on the abstract model makes the view's record fields the
/// abstract variables, with the step relation taken from the
/// explored graph.
struct ResolvedRefinement: Sendable {
    let moduleName: String
    /// Abstract variables in mapping order (the abstract model's
    /// declaration order).
    let variables: [String]
    let initName: String
    let nextName: String
    let specName: String?
    var model: AnalyzedModel
    /// Whether mapped values are normalised to TLA+ representation
    /// (enum cases become strings, `nil` becomes the `Null` model
    /// value), for a `.tla` target.
    let isTLA: Bool
    /// Constant substitutions for the generated `INSTANCE ... WITH`
    /// (a `.tla` target's `.cfg` constants), in declaration order.
    let constantSubstitutions: [(name: String, value: Expr)]
    /// For a `.swift` target with `@view`: the explored abstract
    /// graph's step relation over view states, as
    /// (before, after) pairs. Nil otherwise.
    var viewEdges: [(before: [Value], after: [Value])]?
}

/// Fairness over a general action formula, `WF_e(A)` where e
/// is a subset of the variables (the cat's `WF_cat_box`) or A
/// is not a disjunct of Next (a conjunction, an existential
/// over one): the TLA+ frontend's formula fairness. Enabled
/// means `A /\ e' /= e` is satisfiable in the state (the
/// predicate solver decides); taken means a step satisfies A
/// and changes e. Fairness that names Next disjuncts over
/// every variable stays on the actions themselves.
struct FormulaFairness: Equatable, Sendable {
    struct Instance: Equatable, Sendable {
        /// The quantified binder values, for identity.
        let arguments: [Value]
        /// The action formula with binders substituted, in
        /// primed form for the solver.
        let action: Expr
        /// The same formula in step form for taken checks.
        let step: Expr
        /// The subscript expression with binders substituted.
        let subscriptExpression: Expr
        /// Enabled-check form: primed mapped expressions
        /// (a refinement's `(SeqToSet(S))'`) replaced by
        /// primed fresh names in `mappedNames`, solved as
        /// abstract next values. Nil when the action has
        /// no primed mapped expression.
        var enabledAction: Expr?
        /// The subscript with mapped components replaced
        /// by the same fresh names, for the changed test
        /// against `subscriptExpression`'s current value.
        var enabledSubscript: Expr?
        var mappedNames: [String] = []
    }

    let name: String
    let fairness: Fairness
    let instances: [Instance]
}

/// A validated model, ready for code generation and checking.
struct AnalyzedModel: Sendable {
    let enums: [EnumDecl]
    let variables: [VariableDecl]
    let variableTypes: [String: ValueType]
    /// Every initial state, in Init's domain order. The Swift
    /// frontend always produces exactly one.
    let initialStates: [[Value]]

    var initialValues: [Value] { initialStates.first ?? [] }
    let constants: [ConstantDecl]
    let constantValues: [String: Value]
    /// `constantValues` as an evaluation environment, built
    /// once when the model is analysed: rebuilding (and
    /// re-interning) it for every state was measurable in the
    /// benchmarks. Set at each construction site; copies of
    /// the model (the prepared model) carry it along.
    var constantEnvironment = Environment()
    /// `variables`' interned ids, in order, built with
    /// `constantEnvironment` at each construction site so
    /// `environment(for:model:)` does not rebuild the list per
    /// state. Empty where a construction site did not set it;
    /// the caller falls back to mapping `variables`.
    var variableIDs: [Int] = []
    /// The interned ids of `before.<variable>`, in
    /// `variables` order, built with `variableIDs`:
    /// step-predicate evaluation binds the before
    /// state under those names per generated edge,
    /// and interpolating plus re-interning each name
    /// there took the interner lock per edge
    /// (slice 162). Empty where a construction site
    /// did not set it; callers fall back to interning.
    var beforeVariableIDs: [Int] = []
    let constantTypes: [String: ValueType]
    var actions: [AnalyzedAction]
    var invariants: [AnalyzedInvariant]
    let temporalProperties: [AnalyzedTemporalProperty]
    /// Names of `@constraint` predicates, in declaration order.
    let constraints: [String]
    /// Names of `@always` action properties, in declaration order.
    let actionProperties: [String]
    /// Names of `@actionConstraint` predicates, in declaration order.
    let actionConstraints: [String]
    /// Names of `.cfg` POSTCONDITION predicates, evaluated after the
    /// search with no state (TLC semantics). Only the TLA+ frontend
    /// produces these.
    var postconditions: [String] = []
    /// The `@view` / cfg VIEW operator name, if any: state identity
    /// is its value (permuted by the symmetry, when both are given).
    var viewName: String?
    /// The SYMMETRY permutations, each applied as given (TLC does
    /// not compose them). Empty means no symmetry reduction.
    var symmetryPermutations: [Permutation] = []
    /// The `.cfg ALIAS` expression, evaluated per trace state for
    /// display only (TLC semantics): a record's fields replace the
    /// state in traces, a non-record is ignored, and an evaluation
    /// failure adds `_ALIASEvalError` beside the state.
    var aliasExpression: Expr?
    /// `.cfg _POSSIBLE` predicates: each must hold in some
    /// generated state, or the run fails at the end (TLC's
    /// reachability tracking).
    var possiblePredicates: [String] = []
    /// `.cfg _RL_REWARD` operator, evaluated per simulated state
    /// under `sched=rl`.
    var rewardName: String?
    /// `@refines` mappings, in declaration order. Resolved against
    /// the supplied files before checking or code generation.
    var refinements: [AnalyzedRefinement] = []
    /// Fairness over general action formulas (see
    /// `FormulaFairness`); only the TLA+ frontend produces it.
    var formulaFairness: [FormulaFairness] = []
    /// Spec assumptions `<>[][A]_e` (FiniteMonotonic's
    /// FairSpec): from some point every step satisfies A
    /// or leaves e unchanged. They restrict the fair
    /// cycles liveness checking considers; they are not
    /// properties to prove. Step form plus subscript.
    var specStepAssumptions: [(
        step: Expr, subscriptExpression: Expr
    )] = []
    /// An ASSUME-only module: the assumptions were evaluated in
    /// lowering and there is no state graph to explore (TLC runs
    /// it as a complete, successful check with no states).
    var assumeOnly = false
    /// Whether the spec has a next-state relation. INIT-only and
    /// ASSUME-only specs have none; deadlock does not apply to
    /// them under `-dfid` (TLC reports success after the initial
    /// states).
    var hasNextRelation = true
    /// The Init definition's name, for `TLCGet("spec").inits`.
    var specInitName: String?
    /// Operators to emit before `Init`, in dependency order: every
    /// helper and computed property, plus an invariant that something
    /// else references (it must be defined before its use). An
    /// unreferenced invariant keeps its place after `Spec`, as in the
    /// tla-ts README shape.
    var operators: [AnalyzedOperator]
    /// Every operator, for evaluation (a referenced invariant is here
    /// whether or not it was promoted into `operators`).
    var allOperators: [AnalyzedOperator]

    var operatorsByName: [String: AnalyzedOperator] {
        Dictionary(uniqueKeysWithValues: allOperators.map { ($0.name, $0) })
    }

    /// The evaluation operator table, keyed by interned id.
    var operatorTable: OperatorTable {
        var table = OperatorTable(allOperators)
        table.constantNames = Set(constantValues.keys)
        table.constantValues = constantValues
        return table
    }

    var types: [String: ValueType] {
        variableTypes.merging(constantTypes) { _, constant in constant }
    }
}

private let reservedNames: Set<String> = [
    "Init", "Next", "Spec", "vars", "TRUE", "FALSE",
    "MODULE", "EXTENDS", "VARIABLES", "CONSTANTS", "UNCHANGED",
    "IF", "THEN", "ELSE", "LET", "IN", "CASE", "OTHER", "Null",
    // The element-sum helpers code generation emits.
    "ElementSumSeq", "ElementSumSet", "ElementSumValues",
    // The string case-conversion helpers code generation emits.
    "UppercasedString", "LowercasedString",
]

func analyze(_ inputModel: Model) throws(TLAError) -> AnalyzedModel {
    // Nested-struct state properties desugar to flat field
    // variables first (see NestedStructs.swift), so every
    // later pass sees only the flat spelling.
    let model = try expandingNestedStructs(inputModel)
    var declared: [String: Int] = [:]
    func declare(name: String, line: Int) throws(TLAError) {
        if reservedNames.contains(name) {
            throw TLAError.semantic(line: line, message: "'\(name)' is reserved in the generated TLA+ module")
        }
        if let firstLine = declared[name] {
            throw TLAError.semantic(
                line: line,
                message: "'\(name)' is already declared on line \(firstLine)"
            )
        }
        declared[name] = line
    }
    if let structName = model.structName {
        try declare(name: structName, line: model.structLine)
    }
    for enumDecl in model.enums { try declare(name: enumDecl.name, line: enumDecl.line) }
    for variable in model.variables { try declare(name: variable.name, line: variable.line) }
    for constant in model.constants { try declare(name: constant.name, line: constant.line) }
    for function in model.functions { try declare(name: function.name, line: function.line) }
    for computed in model.computed { try declare(name: computed.name, line: computed.line) }

    var enums: [String: EnumDecl] = [:]
    for enumDecl in model.enums {
        if ["Int", "Bool", "String"].contains(enumDecl.name) {
            throw TLAError.semantic(
                line: enumDecl.line,
                message: "enum '\(enumDecl.name)' shadows the built-in type of the same name"
            )
        }
        if let unsupported = enumDecl.unsupported {
            throw TLAError.semantic(line: enumDecl.line, message: unsupported)
        }
        if enumDecl.cases.isEmpty {
            throw TLAError.semantic(
                line: enumDecl.line,
                message: "enum '\(enumDecl.name)' has no cases; its domain would be empty"
            )
        }
        var seenCases: Set<String> = []
        for enumCase in enumDecl.cases
        where !seenCases.insert(enumCase.name).inserted {
            throw TLAError.semantic(
                line: enumDecl.line,
                message: "enum '\(enumDecl.name)' declares case '\(enumCase.name)' twice"
            )
        }
        for enumCase in enumDecl.cases {
            var seenLabels: Set<String> = []
            for (index, payload) in enumCase.payloads.enumerated() {
                let field = payload.label ?? "arg\(index + 1)"
                if field == "tag" {
                    throw TLAError.semantic(
                        line: enumCase.line,
                        message: "enum case '\(enumCase.name)' has an "
                            + "associated value labelled 'tag'; "
                            + "'tag' is the record field the case "
                            + "itself prints as in TLA+, so rename "
                            + "the label")
                }
                if !seenLabels.insert(field).inserted {
                    throw TLAError.semantic(
                        line: enumCase.line,
                        message: "enum case '\(enumCase.name)' declares "
                            + "the associated value label "
                            + "'\(field)' twice")
                }
            }
        }
        // Resolve every enum's payload types once here, so a
        // recursive or unsupported payload is an error even
        // when nothing else mentions the enum.
        _ = try enumValueType(
            enumDecl,
            enums: Dictionary(
                model.enums.map { ($0.name, $0) },
                uniquingKeysWith: { first, _ in first }))
        enums[enumDecl.name] = enumDecl
        // A nested enum also resolves under its qualified
        // spellings (`Job.Phase`, `Self.Phase` inside the
        // struct); the flat name stays the identity, so the
        // spellings are one domain.
        if enumDecl.parentName != nil {
            enums[enumDecl.qualifiedName] = enumDecl
            enums["Self.\(enumDecl.name)"] = enumDecl
        }
    }

    // Constants may refer to earlier constants only.
    var constantValues: [String: Value] = [:]
    var constantTypes: [String: ValueType] = [:]
    var resolvedConstants: [ConstantDecl] = []
    for constant in model.constants {
        var annotation: ValueType?
        if let written = constant.annotation {
            annotation = try resolveAnnotation(written, line: constant.line, enums: enums)
        }
        let resolved = try resolveEnumLiterals(
            constant.value, expected: annotation, types: constantTypes, enums: enums
        )
        let inferred = try inferType(of: resolved, types: constantTypes, enums: enums)
        let value = try evaluate(resolved, environment: Environment(constantValues))
        let type = try reconciledType(
            name: constant.name, annotation: annotation, inferred: inferred,
            value: value, line: constant.line, enums: enums
        )
        constantValues[constant.name] = normalized(value, as: type)
        constantTypes[constant.name] = type
        resolvedConstants.append(ConstantDecl(
            name: constant.name, annotation: constant.annotation, value: resolved, line: constant.line
        ))
    }

    // Initial values may refer to constants, not to other variables.
    var variableTypes: [String: ValueType] = [:]
    var initialValues: [Value] = []
    var resolvedVariables: [VariableDecl] = []
    for variable in model.variables {
        var annotation: ValueType?
        if let written = variable.annotation {
            annotation = try resolveAnnotation(written, line: variable.line, enums: enums)
        }
        let resolved = try resolveEnumLiterals(
            variable.initial, expected: annotation, types: constantTypes, enums: enums
        )
        let inferred = try inferType(of: resolved, types: constantTypes, enums: enums)
        let value = try evaluate(resolved, environment: Environment(constantValues))
        let type = try reconciledType(
            name: variable.name, annotation: annotation, inferred: inferred,
            value: value, line: variable.line, enums: enums
        )
        initialValues.append(normalized(value, as: type))
        variableTypes[variable.name] = type
        resolvedVariables.append(VariableDecl(
            name: variable.name, annotation: variable.annotation, initial: resolved, line: variable.line
        ))
    }

    let allTypes = variableTypes.merging(constantTypes) { _, constant in constant }
    let variableNames = Set(model.variables.map(\.name))
    let constantNames = Set(model.constants.map(\.name))
    let computedNames = Set(model.computed.map(\.name))
    let functionNames = Set(model.functions.map(\.name))

    // Tags: temporal and constraint tags annotate a parameterless Bool
    // predicate, fairness tags annotate an action. Anything else is a
    // semantic error, so a misplaced tag cannot silently do nothing.
    func rejectTags(_ tags: [DeclTag], on what: String) throws(TLAError) {
        if let tag = tags.first {
            throw TLAError.semantic(
                line: tag.line,
                message: "tag '@\(tag.name)' cannot annotate \(what); tags go "
                    + "above an action (@fair, @strongFair, @bounded), "
                    + "a Bool "
                    + "predicate (@eventually, @alwaysEventually, "
                    + "@eventuallyAlways, @leadsTo, @constraint, "
                    + "@always, @actionConstraint), a parameterless "
                    + "function or computed property (@view, "
                    + "@refines), or an enum (@symmetric)"
            )
        }
    }
    // `@symmetric` on an enum makes its cases interchangeable, as
    // tla-ts tags a literal union; it is the only enum tag.
    var symmetricEnums: [EnumDecl] = []
    for enumDecl in model.enums {
        for tag in enumDecl.tags where tag.name != "symmetric" {
            throw TLAError.semantic(
                line: tag.line,
                message: "tag '@\(tag.name)' cannot annotate an enum; "
                    + "only @symmetric goes above an enum, marking its "
                    + "cases interchangeable"
            )
        }
        if enumDecl.tags.count > 1 {
            throw TLAError.semantic(
                line: enumDecl.tags[1].line,
                message: "duplicate tag '@symmetric' on '\(enumDecl.name)'"
            )
        }
        if !enumDecl.tags.isEmpty {
            symmetricEnums.append(enumDecl)
            // A symmetric case prints as a TLA+ model-value constant,
            // so its name joins the module's declared names.
            if enumDecl.hasPayloads {
                throw TLAError.semantic(
                    line: enumDecl.line,
                    message: "@symmetric cannot annotate enum "
                        + "'\(enumDecl.name)': its cases carry "
                        + "associated values, and a SYMMETRY set "
                        + "permutes model values, not records")
            }
            for caseName in enumDecl.caseNames {
                try declare(name: caseName, line: enumDecl.line)
            }
            if declared[enumDecl.name + "Symmetry"] != nil {
                throw TLAError.semantic(
                    line: enumDecl.line,
                    message: "'\(enumDecl.name)Symmetry' is already declared, "
                        + "and @symmetric on '\(enumDecl.name)' generates "
                        + "a TLA+ definition of that name; rename one of them"
                )
            }
        }
    }
    for variable in model.variables {
        try rejectTags(variable.tags, on: "a state variable")
    }
    for constant in model.constants { try rejectTags(constant.tags, on: "a constant") }
    let temporalTagNames: Set<String> = [
        "eventually", "alwaysEventually", "eventuallyAlways", "leadsTo",
    ]
    func validatePredicateTags(
        _ tags: [DeclTag], name: String
    ) throws(TLAError) {
        var seen: Set<String> = []
        for tag in tags {
            let key = tag.name + "/" + (tag.argument ?? "")
            guard seen.insert(key).inserted else {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "duplicate tag '@\(tag.name)' on '\(name)'"
                )
            }
            if tag.name == "view" || tag.name == "symmetric"
                || tag.name == "refines" {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "@\(tag.name) cannot combine with a predicate "
                        + "tag on '\(name)'; a view projects the state "
                        + "for deduplication, @refines maps it to an "
                        + "abstract contract, and @symmetric goes above "
                        + "an enum"
                )
            }
            if tag.name == "fair" || tag.name == "strongFair"
                || tag.name == "bounded" {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "@\(tag.name) can only annotate an action; "
                        + "'\(name)' is a Bool predicate"
                )
            }
        }
        if let stepTag = tags.first(where: {
            $0.name == "always" || $0.name == "actionConstraint"
        }), tags.count > 1 {
            throw TLAError.semantic(
                line: stepTag.line,
                message: "'\(name)' cannot combine @\(stepTag.name) with "
                    + "another tag; a step predicate is checked or "
                    + "pruned on transitions, not over states or runs"
            )
        }
        let variantTags = tags.filter { $0.name == "variant" }
        if variantTags.count > 1 {
            throw TLAError.semantic(
                line: variantTags[1].line,
                message: "duplicate tag '@variant' on '\(name)'; "
                    + "one ranking expression per temporal property"
            )
        }
        if let variantTag = variantTags.first,
           !tags.contains(where: {
               temporalTagNames.contains($0.name)
           }) {
            throw TLAError.semantic(
                line: variantTag.line,
                message: "@variant on '\(name)' must accompany a "
                    + "temporal tag (@eventually, "
                    + "@alwaysEventually, @eventuallyAlways, or "
                    + "@leadsTo); it ranks the states for that "
                    + "property's proof and means nothing alone"
            )
        }
        if let viaTag = tags.first(where: { $0.name == "via" }),
           !tags.contains(where: {
               temporalTagNames.contains($0.name)
           }) {
            throw TLAError.semantic(
                line: viaTag.line,
                message: "@via on '\(name)' must accompany a "
                    + "temporal tag (@eventually, "
                    + "@alwaysEventually, @eventuallyAlways, or "
                    + "@leadsTo); it names an intermediate "
                    + "predicate for that property's proof chain "
                    + "and means nothing alone"
            )
        }
        if tags.contains(where: { $0.name == "invariant" }),
           tags.count > 1 {
            throw TLAError.semantic(
                line: tags.first { $0.name == "invariant" }?.line,
                message: "'\(name)' cannot combine @invariant "
                    + "with another tag; an invariant is checked "
                    + "in every state")
        }
        if tags.contains(where: { $0.name == "constraint" }),
           tags.contains(where: { temporalTagNames.contains($0.name) }) {
            throw TLAError.semantic(
                line: tags.first?.line,
                message: "'\(name)' cannot be both a @constraint and a "
                    + "temporal property; a constraint cuts the search, "
                    + "a property is checked over it"
            )
        }
    }
    func fairness(of function: FunctionDecl) throws(TLAError) -> Fairness? {
        var seen: Set<String> = []
        for tag in function.tags {
            // `@bounded` repeats, once per parameter; a second
            // tag for the same parameter is rejected where the
            // domains are resolved, with the parameter named.
            if tag.name == "bounded" { continue }
            guard seen.insert(tag.name).inserted else {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "duplicate tag '@\(tag.name)' on '\(function.name)'"
                )
            }
            if tag.name == "always" || tag.name == "actionConstraint" {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "@\(tag.name) can only annotate a Bool predicate "
                        + "taking the state before the step; "
                        + "'\(function.name)' is an action"
                )
            }
            if tag.name == "view" {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "@view can only annotate a parameterless "
                        + "function or computed property returning the "
                        + "projected state; '\(function.name)' is an action"
                )
            }
            if tag.name == "symmetric" {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "@symmetric can only annotate an enum; "
                        + "'\(function.name)' is an action"
                )
            }
            if tag.name == "refines" {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "@refines can only annotate a parameterless "
                        + "function or computed property returning the "
                        + "refinement mapping as [String: Any]; "
                        + "'\(function.name)' is an action"
                )
            }
            if temporalTagNames.contains(tag.name) || tag.name == "constraint"
                || tag.name == "invariant" {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "@\(tag.name) can only annotate a Bool predicate "
                        + "without parameters; '\(function.name)' is an action"
                )
            }
            if tag.name == "variant" || tag.name == "via" {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "@\(tag.name) can only annotate a "
                        + "temporal predicate, beside its "
                        + "temporal tag; "
                        + "'\(function.name)' is an action"
                )
            }
        }
        let hasFair = function.tags.contains { $0.name == "fair" }
        let hasStrongFair = function.tags.contains { $0.name == "strongFair" }
        if hasFair && hasStrongFair {
            throw TLAError.semantic(
                line: function.line,
                message: "'\(function.name)' has both @fair and @strongFair; "
                    + "keep only @strongFair, which is the stronger promise"
            )
        }
        if hasStrongFair { return .strong }
        if hasFair { return .weak }
        return nil
    }

    // Classify functions: no return (or `-> Void`) is an action, a
    // parameterless `-> Bool` is an invariant, anything else returning
    // is a pure helper.
    func isInvariant(_ function: FunctionDecl) -> Bool {
        function.returnsBool && function.parameters.isEmpty
            && (function.tags.isEmpty
                || (function.tags.count == 1
                    && function.tags[0].name == "invariant"))
    }
    func isTaggedPredicate(_ function: FunctionDecl) -> Bool {
        function.returnsBool && function.parameters.isEmpty && !function.tags.isEmpty
            && stepTag(of: function) == nil
            && !function.tags.contains { $0.name == "view" }
    }
    /// The mapping return type: a dictionary literal keyed by the
    /// abstract variables' names, as tla-ts's mapping function
    /// returns an object. `[String: Any]` is the Swift spelling
    /// that admits heterogeneous field types (and a single field,
    /// which a labelled tuple cannot spell).
    func isMappingAnnotation(_ annotation: TypeAnnotation?) -> Bool {
        annotation == .dictionary(key: .named("String"), value: .named("Any"))
    }
    /// A `@refines` mapping function: parameterless, returning the
    /// mapping dictionary.
    func isRefinementFunction(_ function: FunctionDecl) -> Bool {
        function.parameters.isEmpty
            && function.tags.count == 1 && function.tags[0].name == "refines"
            && isMappingAnnotation(function.returnAnnotation)
    }
    /// A `@view` function: parameterless, returning the projected
    /// state (any type, Bool included).
    func isViewFunction(_ function: FunctionDecl) -> Bool {
        function.returnAnnotation != nil && function.parameters.isEmpty
            && function.tags.count == 1 && function.tags[0].name == "view"
    }
    /// The `@always` / `@actionConstraint` tag on a function, if any:
    /// a predicate about steps, taking the before state.
    func stepTag(of function: FunctionDecl) -> DeclTag? {
        function.tags.first { $0.name == "always" || $0.name == "actionConstraint" }
    }
    func isStepPredicate(_ function: FunctionDecl) -> Bool {
        function.returnsBool && stepTag(of: function) != nil
    }
    func isAction(_ function: FunctionDecl) -> Bool {
        function.returnAnnotation == nil || function.returnAnnotation == .named("Void")
    }
    for function in model.functions {
        if isAction(function) {
            _ = try fairness(of: function)
        } else if isViewFunction(function) || isRefinementFunction(function) {
            // Nothing to validate beyond the shape the classifier
            // already pins; duplicates are caught below.
        } else if function.tags.contains(where: { $0.name == "refines" }) {
            let tag = function.tags.first { $0.name == "refines" }!
            throw TLAError.semantic(
                line: tag.line,
                message: "@refines on '\(function.name)' must annotate a "
                    + "parameterless function returning the refinement "
                    + "mapping as [String: Any], e.g. 'func "
                    + "\(function.name)() -> [String: Any] { "
                    + "[\"count\": count] }'"
            )
        } else if isStepPredicate(function) {
            try validatePredicateTags(function.tags, name: function.name)
        } else if isTaggedPredicate(function) {
            try validatePredicateTags(function.tags, name: function.name)
        } else if let tag = function.tags.first {
            if tag.name == "bounded" {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "@bounded can only annotate an action; "
                        + "'\(function.name)' returns a value, so its "
                        + "parameters are a helper's, called with the "
                        + "arguments the model passes"
                )
            }
            if function.returnsBool, !function.parameters.isEmpty,
               tag.name != "always", tag.name != "actionConstraint" {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "@\(tag.name) predicate '\(function.name)' cannot "
                        + "take parameters; a temporal property is about "
                        + "states, so it reads state directly"
                )
            }
            throw TLAError.semantic(
                line: tag.line,
                message: "tag '@\(tag.name)' cannot annotate '\(function.name)'; "
                    + "tags go above an action or a Bool predicate "
                    + "without parameters"
            )
        }
        if function.isMutating, !isAction(function) {
            throw TLAError.semantic(
                line: function.line,
                message: "'\(function.name)' returns a value, so it cannot be 'mutating'; "
                    + "helpers and invariants are pure"
            )
        }
        if function.inStruct, isAction(function), !function.isMutating,
           bodyAssignsToState(function.body, variableNames: variableNames) {
            throw TLAError.semantic(
                line: function.line,
                message: "method '\(function.name)' assigns to a stored property "
                    + "but is not marked 'mutating'"
            )
        }
    }

    // Operator signatures first, so bodies may call operators declared
    // later in the file (mutual calls included; cycles are rejected
    // when the bodies are analysed).
    var definitions: [String: OperatorDefinition] = [:]
    var signatures: [String: OperatorSignature] = [:]
    for function in model.functions
    where !isAction(function) && !isRefinementFunction(function) {
        if isViewFunction(function),
           isMappingAnnotation(function.returnAnnotation) {
            // A record view: extracted below like a refinement
            // mapping. The signature is a placeholder so other
            // declarations can name it.
            signatures[function.name] = OperatorSignature(
                parameters: [], returnType: .record(fields: []))
            continue
        }
        let returnType = try resolveAnnotation(
            function.returnAnnotation!, line: function.line, enums: enums
        )
        if let tag = stepTag(of: function), isStepPredicate(function) {
            // A step predicate: the before parameter is not a domain
            // parameter, so it does not go through analyzeParameters.
            let step = try analyzeStepSignature(
                function, tag: tag, variableTypes: variableTypes,
                variableNames: variableNames, constantNames: constantNames,
                computedNames: computedNames, functionNames: functionNames,
                enums: enums
            )
            definitions[function.name] = OperatorDefinition(
                name: function.name,
                kind: tag.name == "always" ? .actionProperty : .actionConstraint,
                parameters: [], returnType: returnType,
                body: step.body, line: function.line,
                beforeTypes: step.beforeTypes,
                beforeParameterName: step.parameterName
            )
            signatures[function.name] = OperatorSignature(
                parameters: [], returnType: returnType
            )
            continue
        }
        let parameters = try analyzeParameters(
            function, variableNames: variableNames, constantNames: constantNames,
            computedNames: computedNames, functionNames: functionNames, enums: enums
        )
        let kind: AnalyzedOperator.Kind
        if isViewFunction(function) {
            kind = .view
        } else if isInvariant(function) {
            kind = .invariant
        } else if isTaggedPredicate(function) {
            kind = function.tags.contains { $0.name == "constraint" }
                ? .constraint : .temporal
        } else {
            kind = .helper
        }
        definitions[function.name] = OperatorDefinition(
            name: function.name, kind: kind, parameters: parameters,
            returnType: returnType, body: function.body, line: function.line
        )
        signatures[function.name] = OperatorSignature(
            parameters: parameters, returnType: returnType
        )
    }
    var computedTypes: [String: ValueType] = [:]
    for computed in model.computed {
        if computed.tags.count == 1, computed.tags[0].name == "refines" {
            guard isMappingAnnotation(computed.annotation) else {
                throw TLAError.semantic(
                    line: computed.tags[0].line,
                    message: "@refines on '\(computed.name)' must annotate "
                        + "a computed property returning the refinement "
                        + "mapping as [String: Any]"
                )
            }
            continue
        }
        if computed.tags.contains(where: { $0.name == "refines" }) {
            throw TLAError.semantic(
                line: computed.tags.first { $0.name == "refines" }!.line,
                message: "@refines cannot combine with another tag on "
                    + "'\(computed.name)'"
            )
        }
        if computed.tags.count == 1, computed.tags[0].name == "view",
           isMappingAnnotation(computed.annotation) {
            computedTypes[computed.name] = .record(fields: [])
            signatures[computed.name] = OperatorSignature(
                parameters: [], returnType: .record(fields: []))
            continue
        }
        let type = try resolveAnnotation(computed.annotation, line: computed.line, enums: enums)
        computedTypes[computed.name] = type
        let kind: AnalyzedOperator.Kind
        if computed.tags.isEmpty {
            kind = .computed
        } else if computed.tags.count == 1, computed.tags[0].name == "view" {
            kind = .view
        } else if type == .bool {
            try validatePredicateTags(computed.tags, name: computed.name)
            if let alwaysTag = computed.tags.first(where: { $0.name == "always" }) {
                throw TLAError.semantic(
                    line: alwaysTag.line,
                    message: "@always on '\(computed.name)' needs the state "
                        + "before the step, which a computed property cannot "
                        + "take; write a function, e.g. "
                        + "'func \(computed.name)(before: (count: Int)) -> Bool'"
                )
            }
            if computed.tags.contains(where: { $0.name == "invariant" }) {
                kind = .invariant
            } else if computed.tags.contains(where: { $0.name == "actionConstraint" }) {
                kind = .actionConstraint
            } else {
                kind = computed.tags.contains { $0.name == "constraint" }
                    ? .constraint : .temporal
            }
        } else if let tag = computed.tags.first {
            throw TLAError.semantic(
                line: tag.line,
                message: "tag '@\(tag.name)' cannot annotate '\(computed.name)'; "
                    + "tags go above an action or a Bool predicate"
            )
        } else {
            kind = .computed
        }
        definitions[computed.name] = OperatorDefinition(
            name: computed.name, kind: kind, parameters: [],
            returnType: type, body: computed.body, line: computed.line
        )
        signatures[computed.name] = OperatorSignature(parameters: [], returnType: type)
    }
    let invariantTypes = Dictionary(uniqueKeysWithValues:
        definitions.values
            .filter {
                $0.kind == .invariant || $0.kind == .temporal
                    || $0.kind == .constraint || $0.kind == .actionProperty
                    || $0.kind == .actionConstraint
            }
            .map { ($0.name, ValueType.bool) }
    )
    let viewTypes = Dictionary(uniqueKeysWithValues:
        definitions.values
            .filter { $0.kind == .view }
            .map { ($0.name, $0.returnType) }
    )
    var stateTypes = allTypes
        .merging(computedTypes) { _, computed in computed }
        .merging(invariantTypes) { _, invariant in invariant }
        .merging(viewTypes) { _, view in view }

    // Record views (`@view` returning [String: Any]): the
    // dictionary literal is the projected state, field by field,
    // as tla-ts's view returns an object. This is also the shape
    // an abstract `.swift` refinement target's view takes. The
    // fields are extracted and typed before the other operators
    // are analysed, so a body may read a field (`view.count`,
    // `view["count"]`) at the field's own type; views are
    // typed in declaration order, so a view may read an
    // earlier view's fields.
    let recordViewDecls: [(name: String, body: [Stmt], line: Int)] =
        model.functions.filter {
            isViewFunction($0) && isMappingAnnotation($0.returnAnnotation)
        }.map { ($0.name, $0.body, $0.line) }
        + model.computed.filter {
            $0.tags.count == 1 && $0.tags[0].name == "view"
                && isMappingAnnotation($0.annotation)
        }.map { ($0.name, $0.body, $0.line) }
    var recordViewOperators: [AnalyzedOperator] = []
    for decl in recordViewDecls {
        var bindings: [(name: String, value: Expr)] = []
        var literal: [DictionaryLiteralEntry]?
        for (index, statement) in decl.body.enumerated() {
            let isLast = index == decl.body.count - 1
            switch statement.kind {
            case .localDecl(let localName, _, let value, _):
                bindings.append((name: localName, value: try resolveEnumLiterals(
                    substituting(value, assignments: bindings),
                    expected: nil, types: stateTypes, enums: enums,
                    operators: signatures)))
            case .expression(let value), .returnValue(let value):
                guard isLast,
                      case .dictionaryLiteral(let entries) = value.kind
                else {
                    throw TLAError.semantic(
                        line: statement.line,
                        message: "@view '\(decl.name)' returning "
                            + "[String: Any] must return a dictionary "
                            + "literal keyed by the projected fields")
                }
                literal = entries
            default:
                throw TLAError.semantic(
                    line: statement.line,
                    message: "@view '\(decl.name)' returning "
                        + "[String: Any] must be local bindings then "
                        + "a returned dictionary literal")
            }
        }
        guard let literal, !literal.isEmpty else {
            throw TLAError.semantic(
                line: decl.line,
                message: "@view '\(decl.name)' returning [String: Any] "
                    + "must return a non-empty dictionary literal")
        }
        var entries: [DictionaryLiteralEntry] = []
        var fields: [RecordFieldType] = []
        for entry in literal {
            guard case .literal(.string(let field)) = entry.key.kind else {
                throw TLAError.semantic(
                    line: entry.key.line,
                    message: "@view '\(decl.name)' keys must be "
                        + "string literals naming the projected fields")
            }
            guard !fields.contains(where: { $0.name == field }) else {
                throw TLAError.semantic(
                    line: entry.key.line,
                    message: "@view '\(decl.name)' projects field "
                        + "'\(field)' twice")
            }
            let value = try resolveEnumLiterals(
                substituting(entry.value, assignments: bindings),
                expected: nil, types: stateTypes, enums: enums,
                operators: signatures)
            entries.append(DictionaryLiteralEntry(
                key: entry.key, value: value))
            fields.append(RecordFieldType(
                name: field,
                type: try inferType(
                    of: value, types: stateTypes, enums: enums,
                    operators: signatures)))
        }
        let recordType = ValueType.record(fields: fields)
        stateTypes[decl.name] = recordType
        signatures[decl.name] = OperatorSignature(
            parameters: [], returnType: recordType)
        recordViewOperators.append(AnalyzedOperator(
            name: decl.name, kind: .view, parameters: [],
            returnType: recordType,
            expression: Expr(.dictionaryLiteral(entries), line: decl.line),
            line: decl.line))
    }

    var allOperators = try analyzeOperators(
        definitions: definitions, signatures: signatures,
        stateTypes: stateTypes, constantTypes: constantTypes,
        variableNames: variableNames, constantNames: constantNames,
        computedNames: computedNames, functionNames: functionNames, enums: enums,
        constantValues: constantValues
    )
    allOperators.append(contentsOf: recordViewOperators)

    let invariants = allOperators
        .filter { $0.kind == .invariant }
        .map { AnalyzedInvariant(name: $0.name, expression: $0.expression, line: $0.line) }

    // `@refines` mappings: a dictionary literal keyed by the
    // abstract variables' names. Field expressions are analysed
    // like a computed property's body (state, constants, computed
    // properties, and helpers are in scope).
    var refinements: [AnalyzedRefinement] = []
    let refinementDecls: [(name: String, body: [Stmt], tags: [DeclTag], line: Int)] =
        model.functions.filter(isRefinementFunction)
            .map { ($0.name, $0.body, $0.tags, $0.line) }
        + model.computed.filter {
            $0.tags.count == 1 && $0.tags[0].name == "refines"
        }.map { ($0.name, $0.body, $0.tags, $0.line) }
    for decl in refinementDecls.sorted(by: { $0.line < $1.line }) {
        let tag = decl.tags[0]
        let parts = (tag.argument ?? "").split(separator: " ")
        guard parts.count == 1 || parts.count == 2 else {
            throw TLAError.semantic(
                line: tag.line,
                message: "@refines must name an abstract .tla or .swift "
                    + "file, e.g. '/// @refines ./AbstractBank.tla'"
            )
        }
        if declared[decl.name + "Property"] != nil {
            throw TLAError.semantic(
                line: decl.line,
                message: "'\(decl.name)Property' is already declared, "
                    + "and @refines on '\(decl.name)' generates a TLA+ "
                    + "definition of that name; rename one of them"
            )
        }
        // Local bindings, then the returned dictionary literal;
        // locals substitute into the fields, as in a pure body.
        var bindings: [(name: String, value: Expr)] = []
        var literal: [DictionaryLiteralEntry]?
        for (index, statement) in decl.body.enumerated() {
            let isLast = index == decl.body.count - 1
            switch statement.kind {
            case .localDecl(let localName, _, let value, _):
                let resolved = try resolveEnumLiterals(
                    substituting(value, assignments: bindings),
                    expected: nil, types: stateTypes, enums: enums,
                    operators: signatures
                )
                bindings.append((name: localName, value: resolved))
            case .expression(let value), .returnValue(let value):
                guard isLast,
                      case .dictionaryLiteral(let entries) = value.kind
                else {
                    throw TLAError.semantic(
                        line: statement.line,
                        message: "@refines mapping '\(decl.name)' must "
                            + "return a dictionary literal keyed by the "
                            + "abstract variables, e.g. "
                            + "'[\"balances\": balances]'"
                    )
                }
                literal = entries
            default:
                throw TLAError.semantic(
                    line: statement.line,
                    message: "@refines mapping '\(decl.name)' must be "
                        + "local bindings then a returned dictionary "
                        + "literal keyed by the abstract variables"
                )
            }
        }
        guard let literal, !literal.isEmpty else {
            throw TLAError.semantic(
                line: decl.line,
                message: "@refines mapping '\(decl.name)' must return "
                    + "a dictionary literal with one field per "
                    + "abstract variable"
            )
        }
        var fields: [(name: String, expression: Expr, type: ValueType?)] = []
        for entry in literal {
            guard case .literal(.string(let fieldName)) = entry.key.kind
            else {
                throw TLAError.semantic(
                    line: entry.key.line,
                    message: "@refines mapping '\(decl.name)' keys must "
                        + "be string literals naming the abstract "
                        + "variables"
                )
            }
            guard !fields.contains(where: { $0.name == fieldName }) else {
                throw TLAError.semantic(
                    line: entry.key.line,
                    message: "@refines mapping '\(decl.name)' maps "
                        + "'\(fieldName)' twice"
                )
            }
            let resolved = try resolveEnumLiterals(
                substituting(entry.value, assignments: bindings),
                expected: nil, types: stateTypes, enums: enums,
                operators: signatures
            )
            let type = try inferType(
                of: resolved, types: stateTypes, enums: enums,
                operators: signatures
            )
            fields.append((name: fieldName, expression: resolved, type: type))
        }
        refinements.append(AnalyzedRefinement(
            name: decl.name,
            target: String(parts[0]),
            specName: parts.count == 2 ? String(parts[1]) : nil,
            fields: fields, line: decl.line
        ))
    }

    var temporalProperties: [AnalyzedTemporalProperty] = []
    var viewNames: [(name: String, line: Int)] = []
    var constraintNames: [String] = []
    var actionPropertyNames: [(name: String, line: Int)] = []
    var actionConstraintNames: [(name: String, line: Int)] = []
    let taggedDeclarations: [(name: String, tags: [DeclTag])] =
        model.functions.map { ($0.name, $0.tags) }
        + model.computed.map { ($0.name, $0.tags) }
    // A `@variant` ranking beside a temporal tag: parsed
    // (source text) or carried as a term (DSL/macros),
    // resolved and type-checked here so a ranking that
    // names nothing or is not an integer is a semantic
    // error, not a silent unproven property.
    func resolveVariant(
        _ tags: [DeclTag], name: String
    ) throws(TLAError) -> (name: String, expression: Expr)? {
        guard let tag = tags.first(where: { $0.name == "variant" })
        else { return nil }
        let parsed: Expr
        let displayName: String
        if let expression = tag.expression {
            parsed = expression
            displayName = tag.argument
                ?? renderVariantExpression(expression)
        } else if let argument = tag.argument {
            parsed = try parseStandaloneExpression(
                argument, line: tag.line)
            displayName = argument
        } else {
            throw TLAError.semantic(
                line: tag.line,
                message: "@variant on '\(name)' must give a "
                    + "ranking expression, e.g. "
                    + "'/// @variant a + b'")
        }
        let resolved = try resolveEnumLiterals(
            parsed, expected: .int, types: stateTypes,
            enums: enums, operators: signatures)
        let type = try inferType(
            of: resolved, types: stateTypes, enums: enums,
            operators: signatures)
        guard type == .int else {
            throw TLAError.semantic(
                line: tag.line,
                message: "@variant on '\(name)' must rank "
                    + "states by an integer expression; "
                    + "'\(displayName)' is not one")
        }
        return (displayName, resolved)
    }
    // `@via` intermediates beside a temporal tag, in tag
    // order: parsed or carried as terms, resolved and
    // type-checked as Bool state predicates here, as the
    // variant is.
    func resolveVia(
        _ tags: [DeclTag], name: String
    ) throws(TLAError) -> [ViaPredicate] {
        try tags.filter { $0.name == "via" }.map {
            tag throws(TLAError) in
            let parsed: Expr
            let displayName: String
            if let expression = tag.expression {
                parsed = expression
                displayName = tag.argument
                    ?? renderVariantExpression(expression)
            } else if let argument = tag.argument {
                parsed = try parseStandaloneExpression(
                    argument, line: tag.line)
                displayName = argument
            } else {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "@via on '\(name)' must give an "
                        + "intermediate predicate, e.g. "
                        + "'/// @via a == 0'")
            }
            let resolved = try resolveEnumLiterals(
                parsed, expected: .bool, types: stateTypes,
                enums: enums, operators: signatures)
            let type = try inferType(
                of: resolved, types: stateTypes, enums: enums,
                operators: signatures)
            guard type == .bool else {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "@via on '\(name)' must name a "
                        + "Bool state predicate; "
                        + "'\(displayName)' is not one")
            }
            return ViaPredicate(
                name: displayName, expression: resolved)
        }
    }
    for declaration in taggedDeclarations {
        let variant = try resolveVariant(
            declaration.tags, name: declaration.name)
        let via = try resolveVia(
            declaration.tags, name: declaration.name)
        func temporalProperty(
            _ kind: TemporalKind, targetName: String?,
            line: Int
        ) -> AnalyzedTemporalProperty {
            var property = AnalyzedTemporalProperty(
                name: declaration.name, kind: kind,
                targetName: targetName, line: line)
            property.variantName = variant?.name
            property.variantExpression = variant?.expression
            property.viaPredicates = via
            return property
        }
        for tag in declaration.tags {
            switch tag.name {
            case "eventually":
                temporalProperties.append(temporalProperty(
                    .eventually, targetName: nil, line: tag.line))
            case "alwaysEventually":
                temporalProperties.append(temporalProperty(
                    .alwaysEventually, targetName: nil,
                    line: tag.line))
            case "eventuallyAlways":
                temporalProperties.append(temporalProperty(
                    .eventuallyAlways, targetName: nil,
                    line: tag.line))
            case "leadsTo":
                guard let target = tag.argument else { continue }
                guard target != declaration.name else {
                    throw TLAError.semantic(
                        line: tag.line,
                        message: "@leadsTo on '\(declaration.name)' names itself; "
                            + "name the predicate that must eventually hold"
                    )
                }
                guard let targetDefinition = definitions[target],
                      targetDefinition.parameters.isEmpty,
                      targetDefinition.returnType == .bool,
                      targetDefinition.kind == .computed
                        || targetDefinition.kind == .invariant
                        || targetDefinition.kind == .temporal else {
                    throw TLAError.semantic(
                        line: tag.line,
                        message: "@leadsTo names '\(target)', which is not a "
                            + "Bool predicate without parameters (a computed "
                            + "property, an invariant, or a temporal predicate)"
                    )
                }
                temporalProperties.append(temporalProperty(
                    .leadsTo, targetName: target, line: tag.line))
            case "view":
                viewNames.append((declaration.name, tag.line))
            case "constraint":
                constraintNames.append(declaration.name)
            case "always":
                actionPropertyNames.append((declaration.name, tag.line))
            case "actionConstraint":
                actionConstraintNames.append((declaration.name, tag.line))
            default:
                break
            }
        }
    }
    if viewNames.count > 1 {
        throw TLAError.semantic(
            line: viewNames[1].line,
            message: "only one @view is allowed ('\(viewNames[0].name)' "
                + "and '\(viewNames[1].name)'); a model has one "
                + "projection for deduplication"
        )
    }
    temporalProperties.sort { $0.line < $1.line }
    let propertyCounts = Dictionary(
        grouping: temporalProperties, by: \.name
    ).mapValues(\.count)
    for property in temporalProperties {
        let definitionName = property.definitionName(
            siblingCount: propertyCounts[property.name] ?? 1
        )
        if declared[definitionName] != nil {
            throw TLAError.semantic(
                line: property.line,
                message: "'\(definitionName)' is already declared, and the "
                    + "temporal property on '\(property.name)' generates a "
                    + "TLA+ definition of that name; rename one of them"
            )
        }
    }

    var actions: [AnalyzedAction] = []
    for function in model.functions where isAction(function) {
        var action = try analyzeAction(
            function, model: model, types: stateTypes, enums: enums,
            constantValues: constantValues, signatures: signatures,
            computedNames: computedNames, functionNames: functionNames
        )
        action.fairness = try fairness(of: function)
        actions.append(action)
    }

    // A step predicate is not a state predicate: an action reading
    // one by name has no meaning (its before state is the step's).
    let stepPredicateNames = Set(
        actionPropertyNames.map(\.name) + actionConstraintNames.map(\.name)
    )
    for action in actions {
        for path in action.paths {
            for expression in path.guards + path.assignments.map(\.value) {
                var calls: Set<String> = []
                var identifiers: Set<String> = []
                collectNames(in: expression, calls: &calls, identifiers: &identifiers)
                if let name = calls.union(identifiers)
                    .intersection(stepPredicateNames).sorted().first {
                    throw TLAError.semantic(
                        line: action.line,
                        message: "action '\(action.name)' references '\(name)', "
                            + "which is a step predicate (@always / "
                            + "@actionConstraint), not a state predicate"
                    )
                }
            }
        }
    }

    // An invariant something else references must be defined before
    // that use, so it is promoted into the operator block before Init
    // (and not repeated after Spec).
    var referenced: Set<String> = []
    for analyzedOperator in allOperators {
        var calls: Set<String> = []
        var identifiers: Set<String> = []
        collectNames(in: analyzedOperator.expression, calls: &calls, identifiers: &identifiers)
        referenced.formUnion(calls.union(identifiers).subtracting([analyzedOperator.name]))
    }
    for action in actions {
        for path in action.paths {
            for expression in path.guards + path.assignments.map(\.value) {
                var calls: Set<String> = []
                var identifiers: Set<String> = []
                collectNames(in: expression, calls: &calls, identifiers: &identifiers)
                referenced.formUnion(calls.union(identifiers))
            }
        }
    }
    for refinement in refinements {
        for field in refinement.fields {
            var calls: Set<String> = []
            var identifiers: Set<String> = []
            collectNames(
                in: field.expression, calls: &calls,
                identifiers: &identifiers)
            referenced.formUnion(calls.union(identifiers))
        }
    }
    let emittedOperators = allOperators.filter {
        ($0.kind != .invariant && $0.kind != .temporal && $0.kind != .constraint
            && $0.kind != .actionProperty && $0.kind != .actionConstraint
            && $0.kind != .view)
            || (referenced.contains($0.name)
                && $0.kind != .actionProperty && $0.kind != .actionConstraint)
    }

    // Symmetry permutations: every permutation of each @symmetric
    // enum's cases, composed across enums (their values are
    // disjoint, so composition is the product group). A .cfg
    // SYMMETRY set is applied as given instead; see Symmetry.swift.
    var symmetryPermutations: [Permutation] = [[]]
    for enumDecl in symmetricEnums {
        let cases = enumDecl.caseNames.map {
            Value.enumeration(typeName: enumDecl.name, caseName: $0)
        }
        let permutations = allPermutations(of: cases)
        guard symmetryPermutations.count * permutations.count
                <= symmetryPermutationLimit else {
            throw TLAError.semantic(
                line: enumDecl.line,
                message: "@symmetric on '\(enumDecl.name)' makes more "
                    + "than \(symmetryPermutationLimit) permutations; "
                    + "canonicalising every state over that many is "
                    + "not supported"
            )
        }
        symmetryPermutations = symmetryPermutations.flatMap { existing in
            permutations.map { existing + $0 }
        }
    }
    if symmetricEnums.isEmpty {
        symmetryPermutations = []
    }

    var analyzed = AnalyzedModel(
        enums: model.enums,
        variables: resolvedVariables,
        variableTypes: variableTypes,
        initialStates: [initialValues],
        constants: resolvedConstants,
        constantValues: constantValues,
        constantTypes: constantTypes,
        actions: actions,
        invariants: invariants,
        temporalProperties: temporalProperties,
        constraints: constraintNames,
        actionProperties: actionPropertyNames.sorted { $0.line < $1.line }.map(\.name),
        actionConstraints: actionConstraintNames.sorted { $0.line < $1.line }.map(\.name),
        operators: emittedOperators,
        allOperators: allOperators
    )
    analyzed.constantEnvironment = Environment(constantValues)
    analyzed.variableIDs = resolvedVariables.map(\.nameID)
    analyzed.beforeVariableIDs = resolvedVariables.map {
        NameInterner.id(for: "before.\($0.name)")
    }
    analyzed.viewName = viewNames.first?.name
    analyzed.symmetryPermutations = symmetryPermutations
    analyzed.refinements = refinements
    return analyzed
}

private struct OperatorDefinition {
    let name: String
    let kind: AnalyzedOperator.Kind
    let parameters: [AnalyzedParameter]
    let returnType: ValueType
    let body: [Stmt]
    let line: Int
    /// For a step predicate: `before.<variable>` types, keyed by the
    /// rewritten identifier the body reads.
    var beforeTypes: [String: ValueType] = [:]
    /// The before parameter's name, so a local cannot shadow it.
    var beforeParameterName: String?
}

/// Validates an `@always` / `@actionConstraint` signature and rewrites
/// `before.<variable>` reads in the body to `before.<variable>`
/// identifiers, so the rest of analysis and evaluation treat the
/// before state as extra environment entries. The plain variable
/// names keep reading the after state, as in tla-ts.
private func analyzeStepSignature(
    _ function: FunctionDecl,
    tag: DeclTag,
    variableTypes: [String: ValueType],
    variableNames: Set<String>,
    constantNames: Set<String>,
    computedNames: Set<String>,
    functionNames: Set<String>,
    enums: [String: EnumDecl]
) throws(TLAError) -> (
    body: [Stmt], beforeTypes: [String: ValueType], parameterName: String?
) {
    let example = variableNames.sorted().first.map {
        "func \(function.name)(before: (\($0): \(variableTypes[$0]?.swiftName ?? "Int"))) -> Bool"
    } ?? "func \(function.name)(before: (count: Int)) -> Bool"
    if function.parameters.isEmpty {
        if tag.name == "always" {
            throw TLAError.semantic(
                line: tag.line,
                message: "remove @always from '\(function.name)': a Bool "
                    + "predicate without parameters is already checked in "
                    + "every state. @always is a rule about steps and "
                    + "takes the state before the step, e.g. '\(example)'"
            )
        }
        // `@actionConstraint` without `before` reads the after state.
        return (function.body, [:], nil)
    }
    guard function.parameters.count == 1 else {
        throw TLAError.semantic(
            line: function.parameters[1].line,
            message: "@\(tag.name) predicate '\(function.name)' takes the "
                + "state before the step as one parameter, e.g. '\(example)'"
        )
    }
    let parameter = function.parameters[0]
    if reservedNames.contains(parameter.name)
        || variableNames.contains(parameter.name)
        || constantNames.contains(parameter.name)
        || computedNames.contains(parameter.name)
        || functionNames.contains(parameter.name)
        || enums[parameter.name] != nil {
        throw TLAError.semantic(
            line: parameter.line,
            message: "the before parameter '\(parameter.name)' collides "
                + "with a top-level declaration of the same name; "
                + "rename the parameter (conventionally 'before')"
        )
    }
    guard case .tuple(let fields) = parameter.annotation else {
        throw TLAError.semantic(
            line: parameter.line,
            message: "@\(tag.name) predicate '\(function.name)' takes the "
                + "state before the step as a labelled tuple of state "
                + "variables, e.g. '\(example)'"
        )
    }
    var beforeTypes: [String: ValueType] = [:]
    var fieldNames: Set<String> = []
    for field in fields {
        guard let fieldLabel = field.label else {
            throw TLAError.semantic(
                line: field.line,
                message: "the before tuple of '\(function.name)' must "
                    + "label each state variable, e.g. '\(example)'")
        }
        guard fieldNames.insert(fieldLabel).inserted else {
            throw TLAError.semantic(
                line: field.line,
                message: "the before tuple of '\(function.name)' lists "
                    + "'\(fieldLabel)' twice"
            )
        }
        guard let variableType = variableTypes[fieldLabel] else {
            if computedNames.contains(fieldLabel) {
                throw TLAError.semantic(
                    line: field.line,
                    message: "'\(fieldLabel)' is a computed property, not "
                        + "a state variable; the before tuple lists state "
                        + "variables (read the computed property plainly "
                        + "for the after state)"
                )
            }
            throw TLAError.semantic(
                line: field.line,
                message: "'\(fieldLabel)' is not a state variable; the "
                    + "before tuple lists the state variables read from "
                    + "before the step"
            )
        }
        let fieldType = try resolveAnnotation(
            field.annotation, line: field.line, enums: enums
        )
        guard sameTypeIgnoringDictionaryKeys(fieldType, variableType) else {
            throw TLAError.semantic(
                line: field.line,
                message: "before.\(fieldLabel) is \(fieldType.swiftName) "
                    + "but '\(fieldLabel)' is \(variableType.swiftName); "
                    + "the before tuple must spell each state variable "
                    + "with its type"
            )
        }
        beforeTypes["\(parameter.name).\(fieldLabel)"] = variableType
    }
    let body = try rewritingBeforeAccesses(
        in: function.body, parameter: parameter.name, fields: fieldNames,
        variableNames: variableNames, functionName: function.name
    )
    return (body, beforeTypes, parameter.name)
}

/// Dictionary types compare by key and value type only: a written
/// `[String: Int]` annotation does not carry the key domain the
/// initial value fixed.
private func sameTypeIgnoringDictionaryKeys(
    _ left: ValueType, _ right: ValueType
) -> Bool {
    switch (left, right) {
    case (.dictionary(let leftKey, let leftValue, _),
          .dictionary(let rightKey, let rightValue, _)):
        return sameTypeIgnoringDictionaryKeys(leftKey, rightKey)
            && sameTypeIgnoringDictionaryKeys(leftValue, rightValue)
    case (.optional(let leftWrapped), .optional(let rightWrapped)):
        return sameTypeIgnoringDictionaryKeys(leftWrapped, rightWrapped)
    case (.array(let leftElement), .array(let rightElement)),
         (.set(let leftElement), .set(let rightElement)):
        return sameTypeIgnoringDictionaryKeys(leftElement, rightElement)
    case (.record(let leftFields), .record(let rightFields)):
        // Tuple labels are access spelling, not identity.
        return leftFields.count == rightFields.count
            && zip(leftFields, rightFields).allSatisfy {
                $0.name == $1.name
                    && sameTypeIgnoringDictionaryKeys(
                        $0.type ?? .int, $1.type ?? .int)
            }
    default:
        return left == right
    }
}

/// Rewrites `before.<variable>` to the identifier `before.<variable>`
/// throughout a step predicate body. Any other use of the parameter
/// (the whole tuple at once, assigning to it) is a semantic error:
/// the before state is read field by field, like tla-ts's `prev`.
private func rewritingBeforeAccesses(
    in body: [Stmt],
    parameter: String,
    fields: Set<String>,
    variableNames: Set<String>,
    functionName: String
) throws(TLAError) -> [Stmt] {
    func fieldIdentifier(_ field: String, line: Int, column: Int = 0) throws(TLAError) -> Expr {
        if fields.contains(field) {
            return Expr(
                .identifier("\(parameter).\(field)"),
                line: line, column: column)
        }
        if variableNames.contains(field) {
            throw TLAError.semantic(
                line: line,
                message: "'\(parameter).\(field)' is read but '\(field)' "
                    + "is not listed in the before tuple of "
                    + "'\(functionName)'; add it to the tuple type"
            )
        }
        throw TLAError.semantic(
            line: line,
            message: "'\(parameter).\(field)' does not name a state "
                + "variable; the before tuple lists the variables read "
                + "from before the step"
        )
    }
    func rewrite(_ expression: Expr) throws(TLAError) -> Expr {
        switch expression.kind {
        case .memberAccess(let typeName, let caseName) where typeName == parameter:
            return try fieldIdentifier(caseName, line: expression.line, column: expression.column)
        case .member(let base, let name):
            if case .identifier(let baseName) = base.kind, baseName == parameter {
                return try fieldIdentifier(name, line: expression.line, column: expression.column)
            }
            return Expr(
                .member(base: try rewrite(base), name: name), line: expression.line, column: expression.column
            )
        case .identifier(let name) where name == parameter:
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "the before state '\(parameter)' can only be "
                    + "read field by field, e.g. '\(parameter).\(fields.sorted().first ?? "count")'"
            )
        case .literal, .memberAccess, .nilLiteral:
            return expression
        case .unary(let unaryOperator, let inner):
            return Expr(.unary(unaryOperator, try rewrite(inner)), line: expression.line, column: expression.column)
        case .binary(let binaryOperator, let left, let right):
            return Expr(
                .binary(binaryOperator, try rewrite(left), try rewrite(right)),
                line: expression.line, column: expression.column
            )
        case .dictionaryLiteral(let entries):
            return Expr(.dictionaryLiteral(try entries.map { (entry) throws(TLAError) in
                DictionaryLiteralEntry(key: try rewrite(entry.key), value: try rewrite(entry.value))
            }), line: expression.line, column: expression.column)
        case .index(let base, let key):
            return Expr(
                .index(base: try rewrite(base), key: try rewrite(key)),
                line: expression.line, column: expression.column
            )
        case .dictionaryUpdate(let base, let key, let value):
            return Expr(.dictionaryUpdate(
                base: try rewrite(base), key: try rewrite(key), value: try rewrite(value)
            ), line: expression.line, column: expression.column)
        case .coalesce(let left, let right):
            return Expr(
                .coalesce(try rewrite(left), try rewrite(right)), line: expression.line, column: expression.column
            )
        case .unwrap(let inner):
            return Expr(.unwrap(try rewrite(inner)), line: expression.line, column: expression.column)
        case .arrayLiteral(let elements):
            return Expr(.arrayLiteral(try elements.map { (element) throws(TLAError) in try rewrite(element) }), line: expression.line, column: expression.column)
        case .setLiteral(let elements):
            return Expr(.setLiteral(try elements.map { (element) throws(TLAError) in try rewrite(element) }), line: expression.line, column: expression.column)
        case .tupleLiteral(let elements):
            return Expr(.tupleLiteral(try elements.map { (element) throws(TLAError) in
                CallArgument(label: element.label, value: try rewrite(element.value))
            }), line: expression.line, column: expression.column)
        case .allSatisfy(let base, let predicate):
            return Expr(
                .allSatisfy(
                    base: try rewrite(base),
                    predicate: try rewrite(predicate)),
                line: expression.line, column: expression.column)
        case .call(let base, let method, let arguments):
            if case .identifier(let baseName) = base.kind, baseName == parameter {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "the before state '\(parameter)' can only be "
                        + "read field by field, e.g. "
                        + "'\(parameter).\(fields.sorted().first ?? "count")'"
                )
            }
            return Expr(.call(
                base: try rewrite(base), method: method,
                arguments: try arguments.map { (argument) throws(TLAError) in try rewrite(argument) }
            ), line: expression.line, column: expression.column)
        case .append(let base, let element):
            return Expr(
                .append(base: try rewrite(base), element: try rewrite(element)),
                line: expression.line, column: expression.column
            )
        case .tail(let base):
            return Expr(.tail(base: try rewrite(base)), line: expression.line, column: expression.column)
        case .arrayUpdate(let base, let index, let value):
            return Expr(.arrayUpdate(
                base: try rewrite(base), index: try rewrite(index),
                value: try rewrite(value)
            ), line: expression.line, column: expression.column)
        case .setInsert(let base, let element):
            return Expr(
                .setInsert(base: try rewrite(base), element: try rewrite(element)),
                line: expression.line, column: expression.column
            )
        case .setRemove(let base, let element):
            return Expr(
                .setRemove(base: try rewrite(base), element: try rewrite(element)),
                line: expression.line, column: expression.column
            )
        case .conditional(let condition, let thenExpr, let elseExpr):
            return Expr(.conditional(
                condition: try rewrite(condition),
                then: try rewrite(thenExpr), else: try rewrite(elseExpr)
            ), line: expression.line, column: expression.column)
        case .functionCall(let name, let arguments):
            return Expr(.functionCall(name: name, arguments: try arguments.map { (argument) throws(TLAError) in
                CallArgument(label: argument.label, value: try rewrite(argument.value))
            }), line: expression.line, column: expression.column)
        case .identifier:
            return expression
        case .enumCase(let typeName, let caseName, let arguments):
            return Expr(.enumCase(
                typeName: typeName, caseName: caseName,
                arguments: try arguments.map {
                    (argument) throws(TLAError) in
                    CallArgument(
                        label: argument.label,
                        value: try rewrite(argument.value))
                }), line: expression.line, column: expression.column)
        case .enumPayload(let base, let caseName, let index):
            return Expr(.enumPayload(
                base: try rewrite(base), caseName: caseName,
                index: index), line: expression.line, column: expression.column)
        case .enumCaseMatch(let subject, let typeName, let caseName):
            return Expr(.enumCaseMatch(
                subject: try rewrite(subject), typeName: typeName,
                caseName: caseName), line: expression.line, column: expression.column)
        case .quantified, .setBuilder, .functionConstructor, .functionSet, .recordSet, .except, .tlaIndex, .choose, .letIn, .prime, .unchanged, .always, .eventually, .leadsTo, .actionBox, .actionDiamond, .fairness, .trap, .lambda, .enabled, .label, .subexpression, .subexpressionApply, .actionCompose:
            return expression
        }
    }
    func rewriteBody(_ statements: [Stmt]) throws(TLAError) -> [Stmt] {
        try statements.map { (statement) throws(TLAError) in
            switch statement.kind {
            case .assign(let name, let value):
                if name == parameter {
                    throw TLAError.semantic(
                        line: statement.line,
                        message: "cannot assign to the before state "
                            + "'\(parameter)'; a step predicate only reads it"
                    )
                }
                return Stmt(
                    .assign(name: name, value: try rewrite(value)), line: statement.line
                )
            case .assignIndex(let name, let key, let value):
                if name == parameter {
                    throw TLAError.semantic(
                        line: statement.line,
                        message: "cannot assign to the before state "
                            + "'\(parameter)'; a step predicate only reads it"
                    )
                }
                return Stmt(.assignIndex(
                    name: name, key: try rewrite(key), value: try rewrite(value)
                ), line: statement.line)
            case .ifElse(let condition, let thenBody, let elseBody):
                return Stmt(.ifElse(
                    condition: try rewrite(condition),
                    thenBody: try rewriteBody(thenBody),
                    elseBody: try rewriteBody(elseBody)
                ), line: statement.line)
            case .guardElse(let conditions, let elseBody):
                return Stmt(.guardElse(
                    conditions: try conditions.map { (condition) throws(TLAError) in try rewrite(condition) },
                    elseBody: try rewriteBody(elseBody)
                ), line: statement.line)
            case .ifLet(let name, let value, let thenBody, let elseBody):
                return Stmt(.ifLet(
                    name: name, value: try rewrite(value),
                    thenBody: try rewriteBody(thenBody),
                    elseBody: try rewriteBody(elseBody)
                ), line: statement.line)
            case .guardLet(let name, let value, let elseBody):
                return Stmt(.guardLet(
                    name: name, value: try rewrite(value),
                    elseBody: try rewriteBody(elseBody)
                ), line: statement.line)
            case .switchStmt(let subject, let cases):
                return Stmt(.switchStmt(
                    subject: try rewrite(subject),
                    cases: try cases.map { (switchCase) throws(TLAError) in
                        SwitchCase(
                            patterns: try switchCase.patterns?.map {
                                (pattern) throws(TLAError) in
                                SwitchPattern(
                                    expr: try rewrite(pattern.expr),
                                    bindings: pattern.bindings)
                            },
                            body: try rewriteBody(switchCase.body), line: switchCase.line
                        )
                    }
                ), line: statement.line, label: statement.label)
            case .localDecl(let name, let annotation, let value, let isMutable):
                if name == parameter {
                    throw TLAError.semantic(
                        line: statement.line,
                        message: "local binding '\(name)' collides with the "
                            + "before parameter; rename the binding"
                    )
                }
                return Stmt(.localDecl(
                    name: name, annotation: annotation,
                    value: try rewrite(value), isMutable: isMutable
                ), line: statement.line)
            case .forIn(let name, let iterable, let loopBody):
                let rewrittenIterable: ForIterable
                switch iterable {
                case .expression(let expression):
                    rewrittenIterable = .expression(try rewrite(expression))
                case .range(let lower, let upper, let inclusive):
                    rewrittenIterable = .range(
                        lower: try rewrite(lower), upper: try rewrite(upper),
                        inclusive: inclusive
                    )
                }
                return Stmt(.forIn(
                    name: name, iterable: rewrittenIterable,
                    body: try rewriteBody(loopBody)
                ), line: statement.line, label: statement.label)
            case .whileLoop(let clauses, let loopBody, let repeatFirst):
                let rewrittenClauses = try clauses.map {
                    (clause) throws(TLAError) -> ConditionClause in
                    switch clause {
                    case .expression(let condition):
                        return .expression(try rewrite(condition))
                    case .binding(let name, let value, let clauseLine):
                        if name == parameter {
                            throw TLAError.semantic(
                                line: clauseLine,
                                message: "binding '\(name)' collides with the "
                                    + "before parameter; rename the binding"
                            )
                        }
                        return .binding(
                            name: name, value: try rewrite(value),
                            line: clauseLine)
                    }
                }
                return Stmt(.whileLoop(
                    clauses: rewrittenClauses,
                    body: try rewriteBody(loopBody),
                    repeatFirst: repeatFirst
                ), line: statement.line, label: statement.label)
            case .returnVoid, .breakJump, .continueJump:
                return statement
            case .returnValue(let value):
                return Stmt(.returnValue(try rewrite(value)), line: statement.line)
            case .expression(let value):
                return Stmt(.expression(try rewrite(value)), line: statement.line)
            }
        }
    }
    return try rewriteBody(body)
}

/// Whether a method body assigns to (or mutates) a stored property,
/// for the `mutating` requirement. Locals shadowing is already an
/// error, so a name match is a stored property.
private func bodyAssignsToState(_ body: [Stmt], variableNames: Set<String>) -> Bool {
    for statement in body {
        switch statement.kind {
        case .assign(let name, _), .assignIndex(let name, _, _):
            if variableNames.contains(name) { return true }
        case .expression(let expression):
            if case .call(let base, let method, _) = expression.kind,
               ["append", "removeFirst", "insert", "remove"].contains(method),
               case .identifier(let name) = base.kind,
               variableNames.contains(name) {
                return true
            }
        case .ifElse(_, let thenBody, let elseBody):
            if bodyAssignsToState(thenBody, variableNames: variableNames)
                || bodyAssignsToState(elseBody, variableNames: variableNames) {
                return true
            }
        case .ifLet(_, _, let thenBody, let elseBody):
            if bodyAssignsToState(thenBody, variableNames: variableNames)
                || bodyAssignsToState(elseBody, variableNames: variableNames) {
                return true
            }
        case .switchStmt(_, let cases):
            if cases.contains(where: { bodyAssignsToState($0.body, variableNames: variableNames) }) {
                return true
            }
        case .forIn(_, _, let loopBody), .whileLoop(_, let loopBody, _):
            if bodyAssignsToState(loopBody, variableNames: variableNames) { return true }
        case .localDecl, .guardElse, .guardLet, .returnVoid, .returnValue,
             .breakJump, .continueJump:
            break
        }
    }
    return false
}

/// Every helper call and identifier an expression mentions.
func collectNames(in expression: Expr, calls: inout Set<String>, identifiers: inout Set<String>) {
    switch expression.kind {
    case .literal, .memberAccess, .nilLiteral:
        break
    case .identifier(let name):
        identifiers.insert(name)
    case .functionCall(let name, let arguments):
        calls.insert(name)
        for argument in arguments {
            collectNames(in: argument.value, calls: &calls, identifiers: &identifiers)
        }
    case .conditional(let condition, let thenExpr, let elseExpr):
        collectNames(in: condition, calls: &calls, identifiers: &identifiers)
        collectNames(in: thenExpr, calls: &calls, identifiers: &identifiers)
        collectNames(in: elseExpr, calls: &calls, identifiers: &identifiers)
    case .unary(_, let inner), .unwrap(let inner), .tail(let inner):
        collectNames(in: inner, calls: &calls, identifiers: &identifiers)
    case .binary(_, let left, let right), .coalesce(let left, let right):
        collectNames(in: left, calls: &calls, identifiers: &identifiers)
        collectNames(in: right, calls: &calls, identifiers: &identifiers)
    case .index(let base, let key), .append(let base, let key),
         .setInsert(let base, let key), .setRemove(let base, let key):
        collectNames(in: base, calls: &calls, identifiers: &identifiers)
        collectNames(in: key, calls: &calls, identifiers: &identifiers)
    case .dictionaryLiteral(let entries):
        for entry in entries {
            collectNames(in: entry.key, calls: &calls, identifiers: &identifiers)
            collectNames(in: entry.value, calls: &calls, identifiers: &identifiers)
        }
    case .arrayLiteral(let elements), .setLiteral(let elements):
        for element in elements {
            collectNames(in: element, calls: &calls, identifiers: &identifiers)
        }
    case .tupleLiteral(let elements):
        for element in elements {
            collectNames(in: element.value, calls: &calls, identifiers: &identifiers)
        }
    case .member(let base, _):
        collectNames(in: base, calls: &calls, identifiers: &identifiers)
    case .call(let base, _, let arguments):
        collectNames(in: base, calls: &calls, identifiers: &identifiers)
        for argument in arguments {
            collectNames(in: argument, calls: &calls, identifiers: &identifiers)
        }
    case .allSatisfy(let base, let predicate):
        collectNames(in: base, calls: &calls, identifiers: &identifiers)
        // The element `$0` is bound by the closure, not a
        // name the model declares.
        var predicateIdentifiers: Set<String> = []
        collectNames(
            in: predicate, calls: &calls,
            identifiers: &predicateIdentifiers)
        identifiers.formUnion(
            predicateIdentifiers.subtracting(["$0"]))
    case .dictionaryUpdate(let base, let key, let value),
         .arrayUpdate(let base, let key, let value):
        collectNames(in: base, calls: &calls, identifiers: &identifiers)
        collectNames(in: key, calls: &calls, identifiers: &identifiers)
        collectNames(in: value, calls: &calls, identifiers: &identifiers)
    case .quantified(_, let binders, let body),
         .functionConstructor(let binders, let body):
        for binder in binders {
            collectNames(in: binder.domain, calls: &calls, identifiers: &identifiers)
        }
        collectNames(in: body, calls: &calls, identifiers: &identifiers)
    case .setBuilder(let element, let binders, let predicate):
        collectNames(in: element, calls: &calls, identifiers: &identifiers)
        for binder in binders {
            collectNames(in: binder.domain, calls: &calls, identifiers: &identifiers)
        }
        if let predicate {
            collectNames(in: predicate, calls: &calls, identifiers: &identifiers)
        }
    case .functionSet(let domain, let codomain), .leadsTo(let domain, let codomain):
        collectNames(in: domain, calls: &calls, identifiers: &identifiers)
        collectNames(in: codomain, calls: &calls, identifiers: &identifiers)
    case .recordSet(let fields):
        for field in fields {
            collectNames(in: field.domain, calls: &calls, identifiers: &identifiers)
        }
    case .except(let base, let updates):
        collectNames(in: base, calls: &calls, identifiers: &identifiers)
        for update in updates {
            for component in update.path {
                if case .key(let key) = component {
                    collectNames(in: key, calls: &calls, identifiers: &identifiers)
                }
            }
            collectNames(in: update.value, calls: &calls, identifiers: &identifiers)
        }
    case .tlaIndex(let base, let key):
        collectNames(in: base, calls: &calls, identifiers: &identifiers)
        collectNames(in: key, calls: &calls, identifiers: &identifiers)
    case .choose(let binder, let body):
        collectNames(in: binder.domain, calls: &calls, identifiers: &identifiers)
        collectNames(in: body, calls: &calls, identifiers: &identifiers)
    case .letIn(let bindings, let body):
        for binding in bindings {
            collectNames(in: binding.value, calls: &calls, identifiers: &identifiers)
        }
        collectNames(in: body, calls: &calls, identifiers: &identifiers)
    case .prime(let inner), .unchanged(let inner), .always(let inner),
         .eventually(let inner):
        collectNames(in: inner, calls: &calls, identifiers: &identifiers)
    case .actionBox(let body, let subscriptExpression, _),
         .actionDiamond(let body, let subscriptExpression):
        collectNames(in: body, calls: &calls, identifiers: &identifiers)
        collectNames(in: subscriptExpression, calls: &calls, identifiers: &identifiers)
    case .fairness(_, let subscriptExpression, let action):
        collectNames(in: subscriptExpression, calls: &calls, identifiers: &identifiers)
        collectNames(in: action, calls: &calls, identifiers: &identifiers)
    case .trap:
        break
    case .lambda(_, let body), .label(_, let body),
         .subexpression(let body, _):
        collectNames(in: body, calls: &calls, identifiers: &identifiers)
    case .subexpressionApply(let base, let arguments):
        collectNames(in: base, calls: &calls, identifiers: &identifiers)
        for argument in arguments {
            collectNames(in: argument, calls: &calls, identifiers: &identifiers)
        }
    case .actionCompose(let left, let right):
        collectNames(in: left, calls: &calls, identifiers: &identifiers)
        collectNames(in: right, calls: &calls, identifiers: &identifiers)
    case .enabled(let inner):
        collectNames(in: inner, calls: &calls, identifiers: &identifiers)
    case .enumCase(_, _, let arguments):
        for argument in arguments {
            collectNames(
                in: argument.value, calls: &calls,
                identifiers: &identifiers)
        }
    case .enumPayload(let base, _, _),
         .enumCaseMatch(let base, _, _):
        collectNames(in: base, calls: &calls, identifiers: &identifiers)
    }
}

/// The interned-id form of `collectNames`, for the
/// evaluator's capture paths: a LET evaluation or
/// operator argument used to collect the body's names
/// into string sets (hashing every name, per successor)
/// and then re-intern each captured name through the
/// interner lock to install it. Identifiers and calls
/// already carry their ids, so collection and
/// installation never touch a string. The walk mirrors
/// `collectNames` case for case.
private let dollarZeroNameID = NameInterner.id(for: "$0")

/// The lazy-function environment marker, built once:
/// LET evaluation installed a fresh model value per
/// binding per evaluation (slice 132).
let lazyFunctionMarker = Value.modelValue("\u{1}lazyFunction")

/// How an environment value reads as an identifier:
/// a plain value, the lazy-function marker (evaluate
/// the operator definition instead), or a deferred
/// argument error to rethrow on use. Classified
/// borrowing, so the indexed-identifier path can ask
/// without copying the bound function out of the
/// environment (slice 139); the marker test is the
/// single byte test the identifier case already paid.
enum IdentifierBinding {
    case plain
    case lazyFunction
    case deferred(String)
}

@inline(__always)
func identifierBinding(
    of value: borrowing Value
) -> IdentifierBinding {
    // Switch borrowed: copying the value retained
    // a bound function's entry buffer at every
    // indexed identifier read (slice 149).
    switch value {
    case .modelValue(let marker)
        where marker.utf8.first == 1:
        if marker.hasPrefix("\u{1}deferred:") {
            return .deferred(
                String(marker.dropFirst(10)))
        }
        if marker == "\u{1}lazyFunction" {
            return .lazyFunction
        }
        return .plain
    default:
        return .plain
    }
}

/// Whether an identifier read resolves to the
/// operator definition: unbound in the
/// environment, or bound to the lazy-function
/// marker a LET installs. A plain or deferred
/// binding shadows the definition, so a fast
/// path that would apply the definition's
/// constructor must not take it (slice 149: a
/// binder shadowing a constructor operator at
/// a nested index read the operator's body
/// instead of the bound function).
func identifierReadsOperatorDefinition(
    id: Int, environment: borrowing Environment
) -> Bool {
    guard let index = environment.index(ofID: id)
    else { return true }
    if case .lazyFunction = identifierBinding(
        of: environment.entries[index].value) {
        return true
    }
    return false
}

/// The EXCEPT `@` name id, interned once: applying
/// an EXCEPT re-interned it through the lock per
/// leaf (slice 132).
let atNameID = NameInterner.id(for: "@")

/// The infinite-set name ids, interned once:
/// every binder-domain evaluation asked whether
/// the domain was `Nat` / `Int` / `STRING` by
/// string comparison, then copied the bound
/// value out of the environment (retaining a
/// domain set's buffer) only to test it for nil
/// (slice 149).
private let natNameID = NameInterner.id(for: "Nat")
private let intNameID = NameInterner.id(for: "Int")
private let stringNameID = NameInterner.id(for: "STRING")

/// The name when `expression` is an unbound
/// `Nat` / `Int` / `STRING` identifier -- the
/// infinite set a binder cannot enumerate --
/// decided by interned id and an environment
/// index probe that copies no value.
@inline(__always)
func unboundInfiniteSetName(
    _ expression: borrowing Expr,
    environment: borrowing Environment,
    operators: borrowing OperatorTable
) -> String? {
    guard case .identifier(let name) = expression.kind,
          expression.nameID == natNameID
              || expression.nameID == intNameID
              || expression.nameID == stringNameID,
          environment.index(ofID: expression.nameID) == nil,
          !operators.contains(id: expression.nameID)
    else { return nil }
    return name
}

func collectNameIDs(in expression: borrowing Expr, calls: inout [Int], identifiers: inout [Int]) {
    // A body's distinct names are few: a small array
    // with linear dedup replaces two SipHash sets
    // built per LET / LAMBDA capture (slice 132).
    func insert(_ id: Int, into ids: inout [Int]) {
        if !ids.contains(id) { ids.append(id) }
    }
    switch expression.kind {
    case .literal, .memberAccess, .nilLiteral:
        break
    case .identifier:
        insert(expression.nameID, into: &identifiers)
    case .functionCall(_, let arguments):
        insert(expression.nameID, into: &calls)
        for argument in arguments {
            collectNameIDs(in: argument.value, calls: &calls, identifiers: &identifiers)
        }
    case .conditional(let condition, let thenExpr, let elseExpr):
        collectNameIDs(in: condition, calls: &calls, identifiers: &identifiers)
        collectNameIDs(in: thenExpr, calls: &calls, identifiers: &identifiers)
        collectNameIDs(in: elseExpr, calls: &calls, identifiers: &identifiers)
    case .unary(_, let inner), .unwrap(let inner), .tail(let inner):
        collectNameIDs(in: inner, calls: &calls, identifiers: &identifiers)
    case .binary(_, let left, let right), .coalesce(let left, let right):
        collectNameIDs(in: left, calls: &calls, identifiers: &identifiers)
        collectNameIDs(in: right, calls: &calls, identifiers: &identifiers)
    case .index(let base, let key), .append(let base, let key),
         .setInsert(let base, let key), .setRemove(let base, let key):
        collectNameIDs(in: base, calls: &calls, identifiers: &identifiers)
        collectNameIDs(in: key, calls: &calls, identifiers: &identifiers)
    case .dictionaryLiteral(let entries):
        for entry in entries {
            collectNameIDs(in: entry.key, calls: &calls, identifiers: &identifiers)
            collectNameIDs(in: entry.value, calls: &calls, identifiers: &identifiers)
        }
    case .arrayLiteral(let elements), .setLiteral(let elements):
        for element in elements {
            collectNameIDs(in: element, calls: &calls, identifiers: &identifiers)
        }
    case .tupleLiteral(let elements):
        for element in elements {
            collectNameIDs(in: element.value, calls: &calls, identifiers: &identifiers)
        }
    case .member(let base, _):
        collectNameIDs(in: base, calls: &calls, identifiers: &identifiers)
    case .call(let base, _, let arguments):
        collectNameIDs(in: base, calls: &calls, identifiers: &identifiers)
        for argument in arguments {
            collectNameIDs(in: argument, calls: &calls, identifiers: &identifiers)
        }
    case .allSatisfy(let base, let predicate):
        collectNameIDs(in: base, calls: &calls, identifiers: &identifiers)
        // The element `$0` is bound by the closure, not a
        // name the model declares.
        var predicateIdentifiers: [Int] = []
        collectNameIDs(
            in: predicate, calls: &calls,
            identifiers: &predicateIdentifiers)
        for id in predicateIdentifiers
        where id != dollarZeroNameID {
            insert(id, into: &identifiers)
        }
    case .dictionaryUpdate(let base, let key, let value),
         .arrayUpdate(let base, let key, let value):
        collectNameIDs(in: base, calls: &calls, identifiers: &identifiers)
        collectNameIDs(in: key, calls: &calls, identifiers: &identifiers)
        collectNameIDs(in: value, calls: &calls, identifiers: &identifiers)
    case .quantified(_, let binders, let body),
         .functionConstructor(let binders, let body):
        for binder in binders {
            collectNameIDs(in: binder.domain, calls: &calls, identifiers: &identifiers)
        }
        collectNameIDs(in: body, calls: &calls, identifiers: &identifiers)
    case .setBuilder(let element, let binders, let predicate):
        collectNameIDs(in: element, calls: &calls, identifiers: &identifiers)
        for binder in binders {
            collectNameIDs(in: binder.domain, calls: &calls, identifiers: &identifiers)
        }
        if let predicate {
            collectNameIDs(in: predicate, calls: &calls, identifiers: &identifiers)
        }
    case .functionSet(let domain, let codomain), .leadsTo(let domain, let codomain):
        collectNameIDs(in: domain, calls: &calls, identifiers: &identifiers)
        collectNameIDs(in: codomain, calls: &calls, identifiers: &identifiers)
    case .recordSet(let fields):
        for field in fields {
            collectNameIDs(in: field.domain, calls: &calls, identifiers: &identifiers)
        }
    case .except(let base, let updates):
        collectNameIDs(in: base, calls: &calls, identifiers: &identifiers)
        for update in updates {
            for component in update.path {
                if case .key(let key) = component {
                    collectNameIDs(in: key, calls: &calls, identifiers: &identifiers)
                }
            }
            collectNameIDs(in: update.value, calls: &calls, identifiers: &identifiers)
        }
    case .tlaIndex(let base, let key):
        collectNameIDs(in: base, calls: &calls, identifiers: &identifiers)
        collectNameIDs(in: key, calls: &calls, identifiers: &identifiers)
    case .choose(let binder, let body):
        collectNameIDs(in: binder.domain, calls: &calls, identifiers: &identifiers)
        collectNameIDs(in: body, calls: &calls, identifiers: &identifiers)
    case .letIn(let bindings, let body):
        for binding in bindings {
            collectNameIDs(in: binding.value, calls: &calls, identifiers: &identifiers)
        }
        collectNameIDs(in: body, calls: &calls, identifiers: &identifiers)
    case .prime(let inner), .unchanged(let inner), .always(let inner),
         .eventually(let inner):
        collectNameIDs(in: inner, calls: &calls, identifiers: &identifiers)
    case .actionBox(let body, let subscriptExpression, _),
         .actionDiamond(let body, let subscriptExpression):
        collectNameIDs(in: body, calls: &calls, identifiers: &identifiers)
        collectNameIDs(in: subscriptExpression, calls: &calls, identifiers: &identifiers)
    case .fairness(_, let subscriptExpression, let action):
        collectNameIDs(in: subscriptExpression, calls: &calls, identifiers: &identifiers)
        collectNameIDs(in: action, calls: &calls, identifiers: &identifiers)
    case .trap:
        break
    case .lambda(_, let body), .label(_, let body),
         .subexpression(let body, _):
        collectNameIDs(in: body, calls: &calls, identifiers: &identifiers)
    case .subexpressionApply(let base, let arguments):
        collectNameIDs(in: base, calls: &calls, identifiers: &identifiers)
        for argument in arguments {
            collectNameIDs(in: argument, calls: &calls, identifiers: &identifiers)
        }
    case .actionCompose(let left, let right):
        collectNameIDs(in: left, calls: &calls, identifiers: &identifiers)
        collectNameIDs(in: right, calls: &calls, identifiers: &identifiers)
    case .enabled(let inner):
        collectNameIDs(in: inner, calls: &calls, identifiers: &identifiers)
    case .enumCase(_, _, let arguments):
        for argument in arguments {
            collectNameIDs(
                in: argument.value, calls: &calls,
                identifiers: &identifiers)
        }
    case .enumPayload(let base, _, _),
         .enumCaseMatch(let base, _, _):
        collectNameIDs(in: base, calls: &calls, identifiers: &identifiers)
    }
}


private func collectNames(
    in body: [Stmt], calls: inout Set<String>, identifiers: inout Set<String>
) {
    for statement in body {
        switch statement.kind {
        case .assign(_, let value), .returnValue(let value), .expression(let value),
             .localDecl(_, _, let value, _):
            collectNames(in: value, calls: &calls, identifiers: &identifiers)
        case .assignIndex(_, let key, let value):
            collectNames(in: key, calls: &calls, identifiers: &identifiers)
            collectNames(in: value, calls: &calls, identifiers: &identifiers)
        case .ifElse(let condition, let thenBody, let elseBody):
            collectNames(in: condition, calls: &calls, identifiers: &identifiers)
            collectNames(in: thenBody, calls: &calls, identifiers: &identifiers)
            collectNames(in: elseBody, calls: &calls, identifiers: &identifiers)
        case .guardElse(let conditions, let elseBody):
            for condition in conditions {
                collectNames(in: condition, calls: &calls, identifiers: &identifiers)
            }
            collectNames(in: elseBody, calls: &calls, identifiers: &identifiers)
        case .ifLet(_, let value, let thenBody, let elseBody):
            collectNames(in: value, calls: &calls, identifiers: &identifiers)
            collectNames(in: thenBody, calls: &calls, identifiers: &identifiers)
            collectNames(in: elseBody, calls: &calls, identifiers: &identifiers)
        case .guardLet(_, let value, let elseBody):
            collectNames(in: value, calls: &calls, identifiers: &identifiers)
            collectNames(in: elseBody, calls: &calls, identifiers: &identifiers)
        case .switchStmt(let subject, let cases):
            collectNames(in: subject, calls: &calls, identifiers: &identifiers)
            for switchCase in cases {
                for pattern in switchCase.patterns ?? [] {
                    collectNames(
                        in: pattern.expr, calls: &calls,
                        identifiers: &identifiers)
                }
                collectNames(in: switchCase.body, calls: &calls, identifiers: &identifiers)
            }
        case .forIn(_, let iterable, let loopBody):
            switch iterable {
            case .expression(let expression):
                collectNames(in: expression, calls: &calls, identifiers: &identifiers)
            case .range(let lower, let upper, _):
                collectNames(in: lower, calls: &calls, identifiers: &identifiers)
                collectNames(in: upper, calls: &calls, identifiers: &identifiers)
            }
            collectNames(in: loopBody, calls: &calls, identifiers: &identifiers)
        case .whileLoop(let clauses, let loopBody, _):
            for clause in clauses {
                switch clause {
                case .expression(let condition):
                    collectNames(
                        in: condition, calls: &calls,
                        identifiers: &identifiers)
                case .binding(_, let value, _):
                    collectNames(
                        in: value, calls: &calls, identifiers: &identifiers)
                }
            }
            collectNames(in: loopBody, calls: &calls, identifiers: &identifiers)
        case .returnVoid, .breakJump, .continueJump:
            break
        }
    }
}

/// Analyses every operator body in dependency order (callee before
/// caller, so the TLA+ definitions are in a valid order). A cycle is
/// recursion, which is a semantic error: a TLA+ operator cannot call
/// itself, and an unbounded recursion has no finite model meaning.
private func analyzeOperators(
    definitions: [String: OperatorDefinition],
    signatures: [String: OperatorSignature],
    stateTypes: [String: ValueType],
    constantTypes: [String: ValueType],
    variableNames: Set<String>,
    constantNames: Set<String>,
    computedNames: Set<String>,
    functionNames: Set<String>,
    enums: [String: EnumDecl],
    constantValues: [String: Value]
) throws(TLAError) -> [AnalyzedOperator] {
    var analyzed: [String: AnalyzedOperator] = [:]
    var order: [AnalyzedOperator] = []
    var visiting: [String] = []

    func visit(_ name: String) throws(TLAError) {
        if analyzed[name] != nil { return }
        guard let definition = definitions[name] else { return }
        if let cycleStart = visiting.firstIndex(of: name) {
            let cycle = Array(visiting[cycleStart...]) + [name]
            throw TLAError.semantic(
                line: definition.line,
                message: "recursive definition: \(cycle.joined(separator: " -> ")); "
                    + "recursion is not supported in helpers, computed properties, "
                    + "or invariants"
            )
        }
        visiting.append(name)
        defer { visiting.removeLast() }

        var calls: Set<String> = []
        var identifiers: Set<String> = []
        collectNames(in: definition.body, calls: &calls, identifiers: &identifiers)
        let parameterNames = Set(definition.parameters.map(\.name))
        // Locals declared in the body are not dependencies.
        var localNames: Set<String> = []
        for statement in definition.body {
            if case .localDecl(let localName, _, _, _) = statement.kind {
                localNames.insert(localName)
            }
        }
        if definition.kind == .helper {
            // Pure: arguments, constants, and other helpers only.
            for identifier in identifiers.sorted()
            where variableNames.contains(identifier) {
                throw TLAError.semantic(
                    line: definition.line,
                    message: "helper '\(name)' reads state variable '\(identifier)'; "
                        + "helpers are pure (arguments and constants only). "
                        + "Use a computed property for a value derived from state"
                )
            }
            for dependency in calls.union(identifiers).sorted() {
                if let dependencyDefinition = definitions[dependency],
                   dependencyDefinition.kind != .helper {
                    throw TLAError.semantic(
                        line: definition.line,
                        message: "helper '\(name)' uses '\(dependency)', which reads state; "
                            + "helpers are pure (arguments and constants only)"
                    )
                }
            }
        }
        for dependency in calls.union(identifiers).sorted() {
            if let dependencyDefinition = definitions[dependency],
               dependencyDefinition.kind == .actionProperty
                || dependencyDefinition.kind == .actionConstraint {
                throw TLAError.semantic(
                    line: definition.line,
                    message: "'\(name)' references '\(dependency)', which "
                        + "is a step predicate (@always / "
                        + "@actionConstraint), not a state predicate"
                )
            }
        }
        let dependencies = calls.union(identifiers)
            .subtracting(parameterNames).subtracting(localNames)
            .filter { definitions[$0] != nil }
        // Declaration order among dependencies, for deterministic output.
        for dependency in dependencies.sorted(by: {
            (definitions[$0]?.line ?? 0) < (definitions[$1]?.line ?? 0)
        }) {
            try visit(dependency)
        }

        let baseTypes: [String: ValueType]
        if definition.kind == .helper {
            baseTypes = constantTypes.merging(
                Dictionary(uniqueKeysWithValues: definition.parameters.map { ($0.name, $0.type) })
            ) { _, parameter in parameter }
        } else {
            baseTypes = stateTypes.merging(definition.beforeTypes) { _, before in before }
        }
        let expression = try analyzePureBody(
            definition, baseTypes: baseTypes, signatures: signatures,
            variableNames: variableNames, constantNames: constantNames,
            computedNames: computedNames, functionNames: functionNames, enums: enums,
            constantValues: constantValues
        )
        let analyzedOperator = AnalyzedOperator(
            name: name, kind: definition.kind, parameters: definition.parameters,
            returnType: definition.returnType, expression: expression, line: definition.line,
            beforeParameterName: definition.beforeParameterName
        )
        analyzed[name] = analyzedOperator
        order.append(analyzedOperator)
    }

    for definition in definitions.values.sorted(by: { $0.line < $1.line }) {
        try visit(definition.name)
    }
    return order
}

/// A mutating collection call in statement position
/// (`seen.append(step)`): it computes no returned value.
func isLocalMutationCall(_ expression: Expr) -> Bool {
    guard case .call(_, let method, _) = expression.kind else {
        return false
    }
    return ["append", "removeFirst", "insert", "remove"]
        .contains(method)
}

/// A helper / computed property / invariant body, desugared to
/// the one expression it means. Local bindings substitute, as
/// in actions; `if` / `switch` branches that return become
/// conditionals, a `guard` else is the value on the failing
/// path, a switch case that assigns a local falls through to
/// the statements after the switch, and a `for` loop unrolls
/// over its finite sequence (accumulating into a local, or
/// returning early). A dynamic set cannot be iterated here:
/// its order is unspecified, and one returned value cannot
/// branch over the orders as an action's paths do. Every path
/// must return; a path that finishes without returning, a
/// `guard` else that falls through, and assigning to anything
/// but a local `var` are semantic errors.
private func analyzePureBody(
    _ definition: OperatorDefinition,
    baseTypes: [String: ValueType],
    signatures: [String: OperatorSignature],
    variableNames: Set<String>,
    constantNames: Set<String>,
    computedNames: Set<String>,
    functionNames: Set<String>,
    enums: [String: EnumDecl],
    constantValues: [String: Value]
) throws(TLAError) -> Expr {
    let kindName: String
    switch definition.kind {
    case .helper: kindName = "helper"
    case .computed: kindName = "computed property"
    case .invariant: kindName = "invariant"
    case .temporal: kindName = "temporal predicate"
    case .constraint: kindName = "constraint predicate"
    case .actionProperty: kindName = "action property"
    case .actionConstraint: kindName = "action constraint"
    case .view: kindName = "view"
    }
    var parameterNames = Set(definition.parameters.map(\.name))
    if let beforeParameterName = definition.beforeParameterName {
        parameterNames.insert(beforeParameterName)
    }
    let context = AnalysisContext(
        variableNames: variableNames,
        constantNames: constantNames,
        computedNames: computedNames,
        functionNames: functionNames,
        parameterNames: parameterNames,
        types: baseTypes,
        enums: enums,
        constantValues: constantValues,
        operators: signatures
    )

    /// The locals in scope at a point in the body: their
    /// substituted values, types, and which are `var`s.
    struct Env {
        var bindings: [(name: String, value: Expr)] = []
        var localTypes: [String: ValueType] = [:]
        var mutableLocals: Set<String> = []

        /// The environment as the enclosing block sees it once
        /// this block ends: locals declared inside go out of
        /// scope, assignments to outer `var`s stay.
        func stripping(to outer: Set<String>) -> Env {
            Env(
                bindings: bindings.filter { outer.contains($0.name) },
                localTypes: localTypes.filter { outer.contains($0.key) },
                mutableLocals: mutableLocals.intersection(outer)
            )
        }

        mutating func setBinding(_ name: String, _ value: Expr) {
            if let existing = bindings.firstIndex(where: { $0.name == name }) {
                bindings[existing] = (name: name, value: value)
            } else {
                bindings.append((name: name, value: value))
            }
        }
    }

    func currentTypes(_ env: Env) -> [String: ValueType] {
        baseTypes.merging(env.localTypes) { _, local in local }
    }

    func checkLocalName(
        _ name: String, line: Int, env: Env
    ) throws(TLAError) {
        if reservedNames.contains(name) || variableNames.contains(name)
            || constantNames.contains(name) || computedNames.contains(name)
            || functionNames.contains(name) || enums[name] != nil
            || parameterNames.contains(name) || env.localTypes[name] != nil {
            throw TLAError.semantic(
                line: line,
                message: "local binding '\(name)' collides with an existing name; "
                    + "rename the binding (locals do not shadow in a model)"
            )
        }
    }

    func resolve(
        _ value: Expr, expected: ValueType?, env: Env
    ) throws(TLAError) -> Expr {
        try resolveEnumLiterals(
            substituting(value, assignments: env.bindings),
            expected: expected, types: currentTypes(env), enums: enums,
            operators: signatures
        )
    }

    func checkValueType(
        _ resolved: Expr, expected: ValueType, env: Env, line: Int,
        nilMessage: String? = nil,
        describe: (ValueType) -> String
    ) throws(TLAError) {
        // A bare nil infers as unknown; without its own
        // check it passed every expected type.
        if case .nilLiteral = resolved.kind, !isOptional(expected),
           let nilMessage {
            throw TLAError.semantic(
                line: resolved.line,
                column: resolved.column > 0 ? resolved.column : nil,
                message: nilMessage)
        }
        let inferred = try inferType(
            of: resolved, types: currentTypes(env), enums: enums,
            operators: signatures
        )
        if let inferred, !assignmentCompatible(expected: expected, actual: inferred) {
            throw TLAError.semantic(
                line: line,
                column: resolved.column > 0 ? resolved.column : nil,
                message: describe(inferred))
        }
    }

    func returnExpression(
        _ value: Expr, env: Env, line: Int
    ) throws(TLAError) -> Expr {
        let resolved = try resolve(value, expected: definition.returnType, env: env)
        try checkValueType(
            resolved, expected: definition.returnType, env: env, line: line
        ) { inferred in
            "\(kindName) '\(definition.name)' must return "
                + "\(definition.returnType.swiftName), found \(inferred.swiftName)"
        }
        if case .nilLiteral = resolved.kind, !isOptional(definition.returnType) {
            throw TLAError.semantic(
                line: line,
                message: "\(kindName) '\(definition.name)' cannot return nil; "
                    + "its type is \(definition.returnType.swiftName)"
            )
        }
        return resolved
    }

    func conditionExpression(
        _ value: Expr, env: Env, keyword: String
    ) throws(TLAError) -> Expr {
        let resolved = try resolve(value, expected: .bool, env: env)
        let type = try inferType(
            of: resolved, types: currentTypes(env), enums: enums,
            operators: signatures
        )
        if case .nilLiteral = resolved.kind {
            throw TLAError.semantic(
                line: value.line,
                column: value.column > 0 ? value.column : nil,
                message: "'\(keyword)' condition must be Bool, found nil"
            )
        }
        if let type, type != .bool {
            throw TLAError.semantic(
                line: value.line,
                column: value.column > 0 ? value.column : nil,
                message: "'\(keyword)' condition must be Bool, found \(type.swiftName)"
            )
        }
        return resolved
    }

    /// Validates an `if let` / `guard let` binding in a pure
    /// body and returns the resolved optional expression and
    /// its wrapped type.
    func optionalBinding(
        name: String, value: Expr, env: Env, line: Int
    ) throws(TLAError) -> (resolved: Expr, wrapped: ValueType) {
        try checkLocalName(name, line: line, env: env)
        let resolved = try resolve(value, expected: nil, env: env)
        // A `while let` re-checks its binding after the body
        // assigned nil to the optional: the substituted
        // value is then the nil literal, whose type is
        // unknown, so fall back to the written expression's
        // type for the wrapped type.
        var type = try inferType(
            of: resolved, types: currentTypes(env), enums: enums,
            operators: signatures
        )
        if type == nil {
            type = try inferType(
                of: try resolveEnumLiterals(
                    value, expected: nil, types: currentTypes(env),
                    enums: enums, operators: signatures),
                types: currentTypes(env), enums: enums,
                operators: signatures
            )
        }
        guard let type, case .optional(let wrapped) = type else {
            throw TLAError.semantic(
                line: line,
                message: "'if let' / 'guard let' / 'while let' requires an optional value, found "
                    + (type?.swiftName ?? "nil")
            )
        }
        return (resolved, wrapped)
    }

    var expansionCount = 0

    /// One enclosing loop or switch while compiling its
    /// body: where a `break` targeting it goes (the rest
    /// of the block after it) and where a `continue` goes
    /// (the next iteration; nil for a switch). Handlers
    /// compile with the frames outside this one in scope,
    /// so a jump in the code they compile targets the
    /// statements enclosing this one.
    struct JumpFrame {
        let label: String?
        let isLoop: Bool
        let onBreak: (Env) throws(TLAError) -> Expr?
        let onContinue: ((Env) throws(TLAError) -> Expr?)?
    }

    var jumpFrames: [JumpFrame] = []

    func withJumpFrame(
        label: String?, isLoop: Bool,
        onBreak: @escaping (Env) throws(TLAError) -> Expr?,
        onContinue: ((Env) throws(TLAError) -> Expr?)? = nil,
        body: () throws(TLAError) -> Expr?
    ) throws(TLAError) -> Expr? {
        let outer = jumpFrames
        func scoped(
            _ handler: @escaping (Env) throws(TLAError) -> Expr?
        ) -> (Env) throws(TLAError) -> Expr? {
            { branchEnv in
                let saved = jumpFrames
                jumpFrames = outer
                defer { jumpFrames = saved }
                return try handler(branchEnv)
            }
        }
        jumpFrames.append(JumpFrame(
            label: label, isLoop: isLoop,
            onBreak: scoped(onBreak),
            onContinue: onContinue.map(scoped)))
        defer { jumpFrames.removeLast() }
        return try body()
    }

    /// Compiles a block to the expression it returns, with
    /// `continuation` compiling whatever runs after the block
    /// on a path that falls through it. Nil means some path
    /// finishes without returning.
    func compileBlock(
        _ statements: [Stmt], env: Env,
        continuation: @escaping (Env) throws(TLAError) -> Expr?
    ) throws(TLAError) -> Expr? {
        expansionCount += 1
        if expansionCount > 100_000 {
            throw TLAError.semantic(
                line: definition.line,
                message: "\(kindName) '\(definition.name)' expands to too many "
                    + "branch paths; simplify its branches or loops"
            )
        }
        guard let statement = statements.first else {
            return try continuation(env)
        }
        let rest = Array(statements.dropFirst())
        // The continuation after a branch: the rest of this
        // block, with the branch's own locals out of scope.
        func afterBranch(
            _ branchEnv: Env
        ) throws(TLAError) -> Expr? {
            try compileBlock(
                rest, env: branchEnv.stripping(to: Set(env.localTypes.keys)),
                continuation: continuation)
        }

        switch statement.kind {
        case .localDecl(let name, let annotation, let value, let isMutable):
            try checkLocalName(name, line: statement.line, env: env)
            var expected: ValueType?
            if let annotation {
                expected = try resolveAnnotation(
                    annotation, line: statement.line, enums: enums)
            }
            let resolved = try resolve(value, expected: expected, env: env)
            let inferred = try inferType(
                of: resolved, types: currentTypes(env), enums: enums,
                operators: signatures
            )
            guard let type = expected ?? inferred else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "cannot infer the type of local '\(name)'; add a type annotation"
                )
            }
            if let inferred, !assignmentCompatible(expected: type, actual: inferred) {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "local '\(name)' is annotated \(type.swiftName) "
                        + "but its value is \(inferred.swiftName)"
                )
            }
            var next = env
            next.bindings.append((name: name, value: resolved))
            next.localTypes[name] = type
            if isMutable { next.mutableLocals.insert(name) }
            return try compileBlock(rest, env: next, continuation: continuation)
        case .assign(let name, let value):
            guard let localType = env.localTypes[name] else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "\(kindName) '\(definition.name)' cannot assign to '\(name)'; "
                        + "only a local 'var' may be assigned in a pure body"
                )
            }
            guard env.mutableLocals.contains(name) else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "cannot assign to '\(name)'; it is a 'let' binding"
                )
            }
            let resolved = try resolve(value, expected: localType, env: env)
            try checkValueType(
                resolved, expected: localType, env: env, line: statement.line,
                nilMessage: "cannot assign nil to '\(name)' "
                    + "of type \(localType.swiftName)"
            ) { inferred in
                "cannot assign \(inferred.swiftName) to '\(name)' "
                    + "of type \(localType.swiftName)"
            }
            var next = env
            next.setBinding(name, resolved)
            return try compileBlock(rest, env: next, continuation: continuation)
        case .assignIndex(let name, let key, let value):
            let rootName = String(
                name.split(separator: ".").first ?? "")
            guard let localType = env.localTypes[rootName] else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "\(kindName) '\(definition.name)' cannot assign to "
                        + "'\(name)[...]'; only a local 'var' may be assigned "
                        + "in a pure body"
                )
            }
            guard env.mutableLocals.contains(rootName) else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "cannot assign to '\(name)[...]'; '\(rootName)' is a 'let' binding"
                )
            }
            let keyType: ValueType
            let valueType: ValueType
            let isArray: Bool
            var recordField: RecordFieldType?
            switch localType {
            case .dictionary(let dictionaryKey, let dictionaryValue, _):
                keyType = dictionaryKey
                valueType = dictionaryValue
                isArray = false
            case .array(let element):
                keyType = .int
                valueType = element
                isArray = true
            case .record:
                let target = try recordAssignTarget(
                    name: name, key: key, type: localType,
                    line: statement.line)
                guard let target else {
                    throw TLAError.semantic(
                        line: statement.line,
                        message: "cannot assign into '\(name)' "
                            + "by subscript; assign a tuple "
                            + "element by label or position")
                }
                recordField = target.field
                keyType = .string
                valueType = target.field.type!
                isArray = false
            default:
                throw TLAError.semantic(
                    line: statement.line,
                    message: "'\(name)' is not a dictionary or array local; "
                        + "declare it like 'var \(name): [Account: Int] = [...]' "
                        + "or 'var \(name): [Int] = []'"
                )
            }
            let resolvedKey: Expr
            if let recordField {
                resolvedKey = Expr(
                    .literal(.string(recordField.name)),
                    line: statement.line)
            } else {
                resolvedKey = try resolve(
                    key, expected: keyType, env: env)
            }
            if recordField == nil {
                _ = try inferType(
                    of: Expr(
                        .index(
                            base: Expr(.identifier(rootName), line: statement.line),
                            key: resolvedKey),
                        line: statement.line),
                    types: currentTypes(env), enums: enums, operators: signatures)
            }
            let resolvedValue = try resolve(value, expected: valueType, env: env)
            try checkValueType(
                resolvedValue, expected: valueType, env: env, line: statement.line,
                nilMessage: "cannot assign nil to '\(name)[...]' "
                    + "of type \(valueType.swiftName)"
            ) { inferred in
                "cannot assign \(inferred.swiftName) to '\(name)[...]' "
                    + "of type \(valueType.swiftName)"
            }
            let base = substituting(
                Expr(.identifier(rootName), line: statement.line),
                assignments: env.bindings)
            let update = isArray
                ? Expr(
                    .arrayUpdate(base: base, index: resolvedKey, value: resolvedValue),
                    line: statement.line)
                : Expr(
                    .dictionaryUpdate(base: base, key: resolvedKey, value: resolvedValue),
                    line: statement.line)
            var next = env
            next.setBinding(rootName, update)
            return try compileBlock(rest, env: next, continuation: continuation)
        case .expression(let expression):
            // A mutating collection call on a local `var`:
            // `seen.append(step)`. Anything else in statement
            // position computes a value nobody reads.
            guard case .call(let base, let method, let arguments) = expression.kind,
                  ["append", "removeFirst", "insert", "remove"].contains(method),
                  case .identifier(let name) = base.kind,
                  let localType = env.localTypes[name]
            else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "expression statements in \(kindName) '\(definition.name)' "
                        + "are not supported; return a value, assign a local, "
                        + "or call append / removeFirst / insert / remove on one"
                )
            }
            guard env.mutableLocals.contains(name) else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "cannot mutate '\(name)'; it is a 'let' binding"
                )
            }
            let elementType: ValueType
            switch (method, localType) {
            case ("append", .array(let element)),
                 ("removeFirst", .array(let element)),
                 ("insert", .set(let element)),
                 ("remove", .set(let element)):
                elementType = element
            case ("append", _), ("removeFirst", _):
                throw TLAError.semantic(
                    line: statement.line,
                    message: "'\(method)' requires an array, but '\(name)' is "
                        + "\(localType.swiftName)"
                )
            default:
                throw TLAError.semantic(
                    line: statement.line,
                    message: "'\(method)' requires a set, but '\(name)' is "
                        + "\(localType.swiftName)"
                )
            }
            let expectedArguments = method == "removeFirst" ? 0 : 1
            guard arguments.count == expectedArguments else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "'\(method)' takes \(expectedArguments) argument(s), "
                        + "found \(arguments.count)"
                )
            }
            var resolvedArgument: Expr?
            if let argument = arguments.first {
                let resolved = try resolve(argument, expected: elementType, env: env)
                try checkValueType(
                    resolved, expected: elementType, env: env, line: statement.line,
                    nilMessage: "'\(method)' argument cannot be nil; "
                        + "'\(name)' holds \(elementType.swiftName)"
                ) { inferred in
                    "'\(method)' argument is \(inferred.swiftName) "
                        + "but '\(name)' holds \(elementType.swiftName)"
                }
                resolvedArgument = resolved
            }
            let current = substituting(
                Expr(.identifier(name), line: statement.line),
                assignments: env.bindings)
            let updated: Expr
            switch method {
            case "append":
                updated = Expr(
                    .append(base: current, element: resolvedArgument!),
                    line: statement.line)
            case "removeFirst":
                updated = Expr(.tail(base: current), line: statement.line)
            case "insert":
                updated = Expr(
                    .setInsert(base: current, element: resolvedArgument!),
                    line: statement.line)
            default:
                updated = Expr(
                    .setRemove(base: current, element: resolvedArgument!),
                    line: statement.line)
            }
            var next = env
            next.setBinding(name, updated)
            return try compileBlock(rest, env: next, continuation: continuation)
        case .returnValue(let value):
            guard rest.isEmpty else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "\(kindName) '\(definition.name)' returns a value here, "
                        + "so the statements after it would never run"
                )
            }
            return try returnExpression(value, env: env, line: statement.line)
        case .returnVoid:
            throw TLAError.semantic(
                line: statement.line,
                message: "\(kindName) '\(definition.name)' must return a "
                    + "\(definition.returnType.swiftName) value; a bare 'return' "
                    + "returns nothing"
            )
        case .breakJump(let label), .continueJump(let label):
            let isBreak: Bool
            if case .breakJump = statement.kind {
                isBreak = true
            } else {
                isBreak = false
            }
            // Statements after the jump in this block never
            // run, but they are still checked, as an action's
            // unreachable statements are.
            if !rest.isEmpty {
                _ = try compileBlock(
                    rest, env: env, continuation: { _ in nil })
            }
            // validateJumps has checked the target exists.
            let frame = label == nil
                ? (isBreak
                    ? jumpFrames.last
                    : jumpFrames.last(where: { $0.isLoop }))
                : jumpFrames.last(where: { $0.label == label })
            guard let frame else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "'\(isBreak ? "break" : "continue")' "
                        + "outside a loop or switch")
            }
            if isBreak {
                return try frame.onBreak(env)
            }
            guard let onContinue = frame.onContinue else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "'continue' cannot target a switch")
            }
            return try onContinue(env)
        case .ifElse(let condition, let thenBody, let elseBody):
            let resolved = try conditionExpression(
                condition, env: env, keyword: "if")
            guard let thenExpr = try compileBlock(
                thenBody, env: env, continuation: afterBranch),
                let elseExpr = try compileBlock(
                    elseBody, env: env, continuation: afterBranch)
            else { return nil }
            return Expr(
                .conditional(condition: resolved, then: thenExpr, else: elseExpr),
                line: statement.line)
        case .ifLet(let name, let value, let thenBody, let elseBody):
            let (resolved, wrapped) = try optionalBinding(
                name: name, value: value, env: env, line: statement.line)
            var thenEnv = env
            thenEnv.bindings.append((
                name: name,
                value: Expr(.unwrap(resolved), line: statement.line)))
            thenEnv.localTypes[name] = wrapped
            guard let thenExpr = try compileBlock(
                thenBody, env: thenEnv, continuation: afterBranch),
                let elseExpr = try compileBlock(
                    elseBody, env: env, continuation: afterBranch)
            else { return nil }
            return Expr(
                .conditional(
                    condition: Expr(
                        .binary(
                            .notEqual, resolved,
                            Expr(.nilLiteral, line: statement.line)),
                        line: statement.line),
                    then: thenExpr, else: elseExpr),
                line: statement.line)
        case .guardElse(let conditions, let elseBody):
            guard let elseExpr = try compileBlock(
                elseBody, env: env, continuation: { _ in nil })
            else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "a 'guard' else block in \(kindName) "
                        + "'\(definition.name)' must return a value; it "
                        + "cannot fall through to the rest of the body"
                )
            }
            guard let successExpr = try compileBlock(
                rest, env: env, continuation: continuation)
            else { return nil }
            var result = successExpr
            for condition in conditions.reversed() {
                let resolved = try conditionExpression(
                    condition, env: env, keyword: "guard")
                result = Expr(
                    .conditional(
                        condition: resolved, then: result, else: elseExpr),
                    line: statement.line)
            }
            return result
        case .guardLet(let name, let value, let elseBody):
            let (resolved, wrapped) = try optionalBinding(
                name: name, value: value, env: env, line: statement.line)
            guard let elseExpr = try compileBlock(
                elseBody, env: env, continuation: { _ in nil })
            else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "a 'guard let' else block in \(kindName) "
                        + "'\(definition.name)' must return a value; it "
                        + "cannot fall through to the rest of the body"
                )
            }
            var successEnv = env
            successEnv.bindings.append((
                name: name,
                value: Expr(.unwrap(resolved), line: statement.line)))
            successEnv.localTypes[name] = wrapped
            guard let successExpr = try compileBlock(
                rest, env: successEnv, continuation: continuation)
            else { return nil }
            return Expr(
                .conditional(
                    condition: Expr(
                        .binary(
                            .notEqual, resolved,
                            Expr(.nilLiteral, line: statement.line)),
                        line: statement.line),
                    then: successExpr, else: elseExpr),
                line: statement.line)
        case .switchStmt(let subject, let cases):
            var path = ActionPath()
            path.bindings = env.bindings
            path.localTypes = env.localTypes
            let guards = try switchCaseGuards(
                subject: subject, cases: cases, into: path,
                line: statement.line, context: context)
            var caseExprs: [Expr] = []
            for (switchCase, patternGuard) in zip(cases, guards) {
                var caseEnv = env
                for binding in patternGuard.bindings {
                    caseEnv.bindings.append(
                        (name: binding.name, value: binding.value))
                    caseEnv.localTypes[binding.name] = binding.type
                }
                let caseExprValue = try withJumpFrame(
                    label: statement.label, isLoop: false,
                    onBreak: afterBranch
                ) { () throws(TLAError) -> Expr? in
                    try compileBlock(
                        switchCase.body, env: caseEnv,
                        continuation: afterBranch)
                }
                guard let caseExpr = caseExprValue else { return nil }
                caseExprs.append(caseExpr)
            }
            // The default case, wherever it stands, is the
            // fallback; without one the switch is exhaustive,
            // so the last case is.
            let defaultIndex = guards.firstIndex { $0.isDefault }
            var result = caseExprs[defaultIndex ?? caseExprs.count - 1]
            for index in cases.indices.reversed() {
                if index == defaultIndex { continue }
                if defaultIndex == nil, index == cases.count - 1 { continue }
                guard let guardCondition = guards[index].guard else { continue }
                result = Expr(
                    .conditional(
                        condition: guardCondition, then: caseExprs[index],
                        else: result),
                    line: cases[index].line)
            }
            return result
        case .forIn(let name, let iterable, let body):
            if name != "_",
               reservedNames.contains(name) || variableNames.contains(name)
                || constantNames.contains(name) || computedNames.contains(name)
                || functionNames.contains(name) || parameterNames.contains(name)
                || enums[name] != nil || env.localTypes[name] != nil {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "loop variable '\(name)' collides with an existing name; "
                        + "rename it (locals do not shadow in a model)"
                )
            }
            var path = ActionPath()
            path.bindings = env.bindings
            path.localTypes = env.localTypes
            let elements: [(Expr, ValueType)]
            switch try forExpansion(
                iterable: iterable, into: path, line: statement.line,
                context: context
            ) {
            case .elements(let staticElements):
                elements = staticElements
            case .dynamicArray(let resolved, let elementType):
                // Each index branches on the length condition
                // against the entry snapshot; exiting at any
                // depth runs the rest of the block in that
                // depth's environment, and an array longer
                // than the cap traps instead of returning a
                // truncated value.
                func iterate(
                    index: Int, env loopEnv: Env
                ) throws(TLAError) -> Expr? {
                    let condition = dynamicArrayLengthCondition(
                        resolved: resolved, index: index,
                        line: statement.line)
                    guard let elseExpr = try compileBlock(
                        rest,
                        env: loopEnv.stripping(
                            to: Set(env.localTypes.keys)),
                        continuation: continuation)
                    else { return nil }
                    if index >= dynamicArrayUnrollLimit {
                        return Expr(
                            .conditional(
                                condition: condition,
                                then: Expr(
                                    .trap(dynamicArrayTrapMessage()),
                                    line: statement.line),
                                else: elseExpr),
                            line: statement.line)
                    }
                    var iterationEnv = loopEnv
                    if name != "_" {
                        iterationEnv.bindings.append((
                            name: name,
                            value: dynamicArrayElement(
                                resolved: resolved, index: index,
                                line: statement.line)))
                        iterationEnv.localTypes[name] = elementType
                    }
                    func nextIteration(
                        _ branchEnv: Env
                    ) throws(TLAError) -> Expr? {
                        try iterate(
                            index: index + 1,
                            env: branchEnv.stripping(
                                to: Set(loopEnv.localTypes.keys)))
                    }
                    let thenExprValue = try withJumpFrame(
                        label: statement.label, isLoop: true,
                        onBreak: { (branchEnv: Env) throws(TLAError) -> Expr? in
                            try compileBlock(
                                rest,
                                env: branchEnv.stripping(
                                    to: Set(env.localTypes.keys)),
                                continuation: continuation)
                        },
                        onContinue: nextIteration
                    ) { () throws(TLAError) -> Expr? in
                        try compileBlock(
                            body, env: iterationEnv,
                            continuation: nextIteration)
                    }
                    guard let thenExpr = thenExprValue else { return nil }
                    return Expr(
                        .conditional(
                            condition: condition, then: thenExpr,
                            else: elseExpr),
                        line: statement.line)
                }
                return try iterate(index: 0, env: env)
            case .dynamicSet(_, let elementType):
                throw TLAError.semantic(
                    line: statement.line,
                    message: "iterating a Set<\(elementType.swiftName)> in "
                        + "\(kindName) '\(definition.name)' is not supported; "
                        + "its iteration order is unspecified, and one "
                        + "returned value cannot branch over the orders as "
                        + "an action does. Iterate allCases, a literal, or "
                        + "a range instead"
                )
            }
            // Unroll from the last iteration backwards: each
            // iteration's continuation is the next iteration,
            // then the rest of the block.
            var next: (Env) throws(TLAError) -> Expr? = { loopEnv in
                try compileBlock(rest, env: loopEnv, continuation: continuation)
            }
            for (element, elementType) in elements.reversed() {
                let following = next
                next = { (loopEnv: Env) throws(TLAError) -> Expr? in
                    var iterationEnv = loopEnv
                    if name != "_" {
                        iterationEnv.bindings.append(
                            (name: name, value: element))
                        iterationEnv.localTypes[name] = elementType
                    }
                    func nextIteration(
                        _ branchEnv: Env
                    ) throws(TLAError) -> Expr? {
                        try following(branchEnv.stripping(
                            to: Set(loopEnv.localTypes.keys)))
                    }
                    return try withJumpFrame(
                        label: statement.label, isLoop: true,
                        onBreak: { (branchEnv: Env) throws(TLAError) -> Expr? in
                            try compileBlock(
                                rest,
                                env: branchEnv.stripping(
                                    to: Set(env.localTypes.keys)),
                                continuation: continuation)
                        },
                        onContinue: nextIteration
                    ) { () throws(TLAError) -> Expr? in
                        try compileBlock(
                            body, env: iterationEnv,
                            continuation: nextIteration)
                    }
                }
            }
            return try next(env)
        case .whileLoop(let clauses, let body, let repeatFirst):
            // Unroll: each iteration branches on the clauses
            // (left to right, a later clause reading an
            // earlier binding), the body runs with the
            // bindings in scope, and falling through the body
            // is the next iteration. Exiting at any depth
            // runs the rest of the block in that depth's
            // environment. At the unroll cap a loop that
            // still has not exited traps instead of
            // returning a truncated value.
            func exitExpr(_ loopEnv: Env) throws(TLAError) -> Expr? {
                try compileBlock(
                    rest,
                    env: loopEnv.stripping(to: Set(env.localTypes.keys)),
                    continuation: continuation)
            }
            func iterate(
                depth: Int, env loopEnv: Env, checkFirst: Bool
            ) throws(TLAError) -> Expr? {
                if !checkFirst {
                    func nextIteration(
                        _ branchEnv: Env
                    ) throws(TLAError) -> Expr? {
                        try iterate(
                            depth: depth + 1,
                            env: branchEnv.stripping(
                                to: Set(loopEnv.localTypes.keys)),
                            checkFirst: true)
                    }
                    return try withJumpFrame(
                        label: statement.label, isLoop: true,
                        onBreak: exitExpr,
                        onContinue: nextIteration
                    ) { () throws(TLAError) -> Expr? in
                        try compileBlock(
                            body, env: loopEnv,
                            continuation: nextIteration)
                    }
                }
                func apply(
                    _ remaining: ArraySlice<ConditionClause>,
                    env clauseEnv: Env
                ) throws(TLAError) -> Expr? {
                    guard let clause = remaining.first else {
                        if depth >= whileUnrollLimit {
                            return Expr(
                                .trap(whileUnrollTrapMessage(
                                    repeatFirst: repeatFirst)),
                                line: statement.line)
                        }
                        func nextIteration(
                            _ branchEnv: Env
                        ) throws(TLAError) -> Expr? {
                            try iterate(
                                depth: depth + 1,
                                env: branchEnv.stripping(
                                    to: Set(loopEnv.localTypes.keys)),
                                checkFirst: true)
                        }
                        return try withJumpFrame(
                            label: statement.label, isLoop: true,
                            onBreak: exitExpr,
                            onContinue: nextIteration
                        ) { () throws(TLAError) -> Expr? in
                            try compileBlock(
                                body, env: clauseEnv,
                                continuation: nextIteration)
                        }
                    }
                    switch clause {
                    case .expression(let condition):
                        let resolved = try conditionExpression(
                            condition, env: clauseEnv, keyword: "while")
                        let thenExpr = try apply(
                            remaining.dropFirst(), env: clauseEnv)
                        let elseExpr = try exitExpr(loopEnv)
                        if case .literal(.bool(true)) = resolved.kind {
                            return thenExpr
                        }
                        if case .literal(.bool(false)) = resolved.kind {
                            return elseExpr
                        }
                        guard let thenExpr, let elseExpr else {
                            return nil
                        }
                        return Expr(
                            .conditional(
                                condition: resolved, then: thenExpr,
                                else: elseExpr),
                            line: statement.line)
                    case .binding(let name, let value, _):
                        let (resolved, wrapped) = try optionalBinding(
                            name: name, value: value, env: clauseEnv,
                            line: statement.line)
                        var thenEnv = clauseEnv
                        thenEnv.bindings.append((
                            name: name,
                            value: Expr(.unwrap(resolved), line: statement.line)))
                        thenEnv.localTypes[name] = wrapped
                        guard let thenExpr = try apply(
                            remaining.dropFirst(), env: thenEnv),
                            let elseExpr = try exitExpr(loopEnv)
                        else { return nil }
                        return Expr(
                            .conditional(
                                condition: Expr(
                                    .binary(
                                        .notEqual, resolved,
                                        Expr(.nilLiteral, line: statement.line)),
                                    line: statement.line),
                                then: thenExpr, else: elseExpr),
                            line: statement.line)
                    }
                }
                return try apply(clauses[...], env: loopEnv)
            }
            return try iterate(
                depth: 0, env: env, checkFirst: !repeatFirst)
        }
    }

    try validateJumps(definition.body)
    var body = definition.body
    // A final expression statement is the implicit return, as
    // a computed property's single expression is.
    if let last = body.last, case .expression(let value) = last.kind,
       !isLocalMutationCall(value) {
        body[body.count - 1] = Stmt(.returnValue(value), line: last.line)
    }
    guard let expression = try compileBlock(
        body, env: Env(), continuation: { _ in nil })
    else {
        throw TLAError.semantic(
            line: definition.line,
            message: "\(kindName) '\(definition.name)' may finish without "
                + "returning a \(definition.returnType.swiftName) value; "
                + "every path must return"
        )
    }
    return expression
}

/// What statement expansion needs to know about the model. One value, so
/// new statement forms do not grow the parameter list further.
struct AnalysisContext {
    let variableNames: Set<String>
    let constantNames: Set<String>
    let computedNames: Set<String>
    let functionNames: Set<String>
    let parameterNames: Set<String>
    let types: [String: ValueType]
    let enums: [String: EnumDecl]
    let constantValues: [String: Value]
    let operators: [String: OperatorSignature]
}

/// A parameter must not shadow a top-level name: in the generated TLA+
/// they would be the same identifier. The same parameter name in
/// different functions is fine; each definition binds its own.
private func analyzeParameters(
    _ function: FunctionDecl,
    variableNames: Set<String>,
    constantNames: Set<String>,
    computedNames: Set<String>,
    functionNames: Set<String>,
    enums: [String: EnumDecl],
    explicitDomainNames: Set<String> = []
) throws(TLAError) -> [AnalyzedParameter] {
    var parameterTypes: [String: ValueType] = [:]
    var analyzedParameters: [AnalyzedParameter] = []
    for parameter in function.parameters {
        if reservedNames.contains(parameter.name) {
            throw TLAError.semantic(
                line: parameter.line,
                message: "'\(parameter.name)' is reserved in the generated TLA+ module"
            )
        }
        if variableNames.contains(parameter.name) || constantNames.contains(parameter.name)
            || computedNames.contains(parameter.name)
            || enums[parameter.name] != nil
            || functionNames.contains(parameter.name) {
            throw TLAError.semantic(
                line: parameter.line,
                message: "parameter '\(parameter.name)' collides with a top-level declaration "
                    + "of the same name; rename the parameter"
            )
        }
        if parameterTypes[parameter.name] != nil {
            throw TLAError.semantic(
                line: parameter.line,
                message: "parameter '\(parameter.name)' is declared twice in '\(function.name)'"
            )
        }
        let type = try resolveAnnotation(parameter.annotation, line: parameter.line, enums: enums)
        if case .dictionary = type {
            throw TLAError.semantic(
                line: parameter.line,
                message: "dictionary parameters are not supported yet; "
                    + "the domain would be every combination of values"
            )
        }
        if case .set = type, type.domainCount > 1024,
           !explicitDomainNames.contains(parameter.name) {
            throw TLAError.semantic(
                line: parameter.line,
                message: "a \(type.swiftName) parameter would range over "
                    + "\(type.domainCount) subsets; narrow the element type "
                    + "or give the parameter an explicit domain with "
                    + "'/// @bounded \(parameter.name) [[...], ...]' "
                    + "(at most 1024 subsets are enumerated)"
            )
        }
        parameterTypes[parameter.name] = type
        analyzedParameters.append(AnalyzedParameter(
            label: parameter.label, name: parameter.name, type: type, line: parameter.line
        ))
    }
    return analyzedParameters
}

/// The parameter names an action's `@bounded` tags claim, read
/// leniently: a malformed tag still names its first word, so
/// parameter analysis does not reject a wide set parameter
/// before the tag itself is validated.
private func boundedParameterNames(of function: FunctionDecl) -> Set<String> {
    var names: Set<String> = []
    for tag in function.tags where tag.name == "bounded" {
        if let first = tag.argument?.split(separator: " ").first {
            names.insert(String(first))
        }
    }
    return names
}

/// `@bounded amount 1...2` / `@bounded amount [1, 3]` above an
/// action: the source spelling of the DSL's `Param(..., in:)`
/// and the macros' `@Bounded`, landing on the same
/// `domainOverride`. The domain is a constant expression -- a
/// closed integer range, or a list of values of the parameter's
/// type, either reading the model's constants -- evaluated
/// here, once, so the checker and the generated `Next`
/// quantify over exactly the values written. The default
/// bounds table is untouched: no tag, no narrowing.
private func resolveBoundedDomains(
    of function: FunctionDecl,
    parameters: inout [AnalyzedParameter],
    types: [String: ValueType],
    enums: [String: EnumDecl],
    constantValues: [String: Value],
    signatures: [String: OperatorSignature]
) throws(TLAError) {
    var bounded: Set<String> = []
    for tag in function.tags where tag.name == "bounded" {
        let argument = tag.argument ?? ""
        let parts = argument.split(
            separator: " ", maxSplits: 1, omittingEmptySubsequences: true)
        guard parts.count == 2 else {
            throw TLAError.semantic(
                line: tag.line,
                message: "@bounded on '\(function.name)' must name a "
                    + "parameter and its domain, e.g. "
                    + "'/// @bounded amount 1...2' or "
                    + "'/// @bounded amount [1, 3]'"
            )
        }
        let name = String(parts[0])
        let domainText = String(parts[1])
        guard let index = parameters.firstIndex(where: { $0.name == name })
        else {
            throw TLAError.semantic(
                line: tag.line,
                message: "@bounded names '\(name)', which is not a "
                    + "parameter of '\(function.name)'"
            )
        }
        guard bounded.insert(name).inserted else {
            throw TLAError.semantic(
                line: tag.line,
                message: "parameter '\(name)' of '\(function.name)' "
                    + "already has a @bounded domain; keep one tag "
                    + "per parameter"
            )
        }
        parameters[index].domainOverride = try boundedDomain(
            domainText, parameter: parameters[index], tag: tag,
            types: types, enums: enums,
            constantValues: constantValues, signatures: signatures
        )
    }
}

/// One `@bounded` domain as values: a closed range of integers
/// for an `Int` parameter, or a list (literal, or a constant
/// holding one) of values of the parameter's type.
private func boundedDomain(
    _ text: String,
    parameter: AnalyzedParameter,
    tag: DeclTag,
    types: [String: ValueType],
    enums: [String: EnumDecl],
    constantValues: [String: Value],
    signatures: [String: OperatorSignature]
) throws(TLAError) -> [Value] {
    func fail(_ message: String) -> TLAError {
        .semantic(line: tag.line, message: message)
    }
    // A list literal is parsed as an expression first, so a
    // string element containing "..." is never mistaken for a
    // range; what does not parse as one expression may still
    // be a range, which the expression grammar does not spell
    // outside a `for` loop.
    if let expression = try? parseStandaloneExpression(text, line: tag.line) {
        let resolved = try resolveEnumLiterals(
            expression, expected: .array(element: parameter.type),
            types: types, enums: enums, operators: signatures)
        let value: Value
        do {
            value = try evaluate(
                resolved, environment: Environment(constantValues))
        } catch {
            throw fail(
                "@bounded domain '\(text)' for parameter "
                    + "'\(parameter.name)' is not a constant "
                    + "expression; it may read the model's "
                    + "constants, not its state")
        }
        let elements: [Value]
        switch value {
        case .array(let values), .set(let values):
            elements = values
        default:
            throw fail(
                "@bounded domain '\(text)' for parameter "
                    + "'\(parameter.name)' must be a closed range "
                    + "or a list of \(parameter.type.swiftName) "
                    + "values, e.g. '1...2' or '[1, 3]'")
        }
        var domain: [Value] = []
        for element in elements {
            let normalizedElement = normalized(element, as: parameter.type)
            guard valueMatches(normalizedElement, type: parameter.type)
            else {
                throw fail(
                    "@bounded domain '\(text)' for parameter "
                        + "'\(parameter.name)' holds \(element), "
                        + "which is not a \(parameter.type.swiftName)")
            }
            domain.append(normalizedElement)
        }
        return domain
    }
    if text.contains("..<") {
        throw fail(
            "@bounded domain '\(text)' for parameter "
                + "'\(parameter.name)' is a half-open range; the "
                + "domain is a closed range or a list, as in "
                + "'1...2' or '[1, 3]'")
    }
    let bounds = components(of: text, separatedBy: "...")
    guard bounds.count == 2 else {
        throw fail(
            "@bounded domain '\(text)' for parameter "
                + "'\(parameter.name)' must be a closed range or "
                + "a list of \(parameter.type.swiftName) values, "
                + "e.g. '1...2' or '[1, 3]'")
    }
    guard parameter.type == .int else {
        throw fail(
            "@bounded domain '\(text)' for parameter "
                + "'\(parameter.name)' is a range, which only an "
                + "Int parameter takes; '\(parameter.name)' is "
                + "\(parameter.type.swiftName), so list its values")
    }
    func bound(_ boundText: String) throws(TLAError) -> Int {
        let expression = try parseStandaloneExpression(
            trimmingWhitespace(boundText),
            line: tag.line)
        let value: Value
        do {
            value = try evaluate(
                expression, environment: Environment(constantValues))
        } catch {
            throw fail(
                "@bounded bound '\(boundText)' for parameter "
                    + "'\(parameter.name)' is not a constant "
                    + "expression; it may read the model's "
                    + "constants, not its state")
        }
        guard case .int(let bound) = value else {
            throw fail(
                "@bounded bound '\(boundText)' for parameter "
                    + "'\(parameter.name)' is not an integer")
        }
        return bound
    }
    let lower = try bound(bounds[0])
    let upper = try bound(bounds[1])
    guard lower <= upper else {
        throw fail(
            "@bounded domain '\(text)' for parameter "
                + "'\(parameter.name)' is empty as written "
                + "(\(lower) > \(upper)); a closed range runs "
                + "upwards, or list the values")
    }
    let (span, overflow) = upper.subtractingReportingOverflow(lower)
    guard !overflow, span < 1_000_000 else {
        throw fail(
            "@bounded domain '\(text)' for parameter "
                + "'\(parameter.name)' ranges over more than "
                + "1,000,000 values; narrow it")
    }
    return (lower...upper).map(Value.int)
}

/// Whether a constant value is of a parameter's type, for an
/// explicit `@bounded` list: an enum value must be a case of
/// that enum, collections check elementwise.
private func valueMatches(_ value: Value, type: ValueType) -> Bool {
    switch (value, type) {
    case (.int, .int), (.bool, .bool), (.string, .string):
        return true
    case (.enumeration(let typeName, let caseName, let payloads),
          .enumeration(let name, let cases)):
        guard typeName == name,
              let enumCase = cases.first(where: { $0.name == caseName }),
              enumCase.payloads.count == payloads.count
        else { return false }
        return zip(enumCase.payloads, payloads).allSatisfy {
            $0.label == $1.label && valueMatches($1.value, type: $0.type)
        }
    case (.optional(let wrapped), .optional(let wrappedType)):
        return wrapped.map { valueMatches($0, type: wrappedType) } ?? true
    case (.array(let elements), .array(let element)):
        return elements.allSatisfy { valueMatches($0, type: element) }
    case (.set(let elements), .set(let element)):
        return elements.allSatisfy { valueMatches($0, type: element) }
    case (.dictionary(let entries),
          .dictionary(let key, let valueType, let keys)):
        return entries.allSatisfy {
            valueMatches($0.key, type: key)
                && valueMatches($0.value, type: valueType)
                && keys.contains($0.key)
        }
    case (.dictionary(let entries), .record(let fields)):
        // A tuple value is the record of its arg fields.
        return entries.count == fields.count
            && fields.allSatisfy { field in
                guard let fieldType = field.type,
                      let entry = entries.first(where: {
                          $0.key == .string(field.name)
                      })
                else { return false }
                return valueMatches(entry.value, type: fieldType)
            }
    default:
        return false
    }
}


/// Checks every `break` / `continue` in a body names a
/// target that exists: an unlabelled jump needs an
/// enclosing loop (or, for `break`, switch), a labelled
/// one needs an enclosing statement with that label, and
/// `continue` cannot target a switch. A label reused on
/// an enclosing statement is an error, as in Swift, so a
/// labelled jump is never ambiguous. Expansion then
/// consumes jumps at their targets without re-checking.
private func validateJumps(_ body: [Stmt]) throws(TLAError) {
    struct Frame {
        let label: String?
        let isLoop: Bool
    }
    func walk(_ statements: [Stmt], frames: [Frame]) throws(TLAError) {
        for statement in statements {
            func checkLabel() throws(TLAError) {
                if let label = statement.label,
                   frames.contains(where: { $0.label == label }) {
                    throw TLAError.semantic(
                        line: statement.line,
                        column: statement.column > 0
                            ? statement.column : nil,
                        message: "label '\(label)' is already used "
                            + "on an enclosing loop or switch; "
                            + "rename one of them")
                }
            }
            switch statement.kind {
            case .forIn(_, _, let loopBody),
                 .whileLoop(_, let loopBody, _):
                try checkLabel()
                try walk(
                    loopBody,
                    frames: frames + [Frame(
                        label: statement.label, isLoop: true)])
            case .switchStmt(_, let cases):
                try checkLabel()
                for switchCase in cases {
                    try walk(
                        switchCase.body,
                        frames: frames + [Frame(
                            label: statement.label, isLoop: false)])
                }
            case .ifElse(_, let thenBody, let elseBody),
                 .ifLet(_, _, let thenBody, let elseBody):
                try walk(thenBody, frames: frames)
                try walk(elseBody, frames: frames)
            case .guardElse(_, let elseBody),
                 .guardLet(_, _, let elseBody):
                try walk(elseBody, frames: frames)
            case .breakJump(let label):
                if let label {
                    guard frames.contains(where: {
                        $0.label == label
                    }) else {
                        throw TLAError.semantic(
                            line: statement.line,
                            column: statement.column > 0
                                ? statement.column : nil,
                            message: "'break \(label)' has no target: "
                                + "no enclosing loop or switch is "
                                + "labelled '\(label)'")
                    }
                } else if frames.isEmpty {
                    throw TLAError.semantic(
                        line: statement.line,
                        column: statement.column > 0
                            ? statement.column : nil,
                        message: "'break' outside a loop or switch; "
                            + "it exits the innermost enclosing one")
                }
            case .continueJump(let label):
                if let label {
                    guard let frame = frames.last(where: {
                        $0.label == label
                    }) else {
                        throw TLAError.semantic(
                            line: statement.line,
                            column: statement.column > 0
                                ? statement.column : nil,
                            message: "'continue \(label)' has no "
                                + "target: no enclosing loop is "
                                + "labelled '\(label)'")
                    }
                    guard frame.isLoop else {
                        throw TLAError.semantic(
                            line: statement.line,
                            column: statement.column > 0
                                ? statement.column : nil,
                            message: "'continue \(label)' cannot "
                                + "target the switch labelled "
                                + "'\(label)'; 'continue' proceeds "
                                + "to a loop's next iteration "
                                + "(use 'break \(label)' to exit "
                                + "the switch)")
                    }
                } else if !frames.contains(where: { $0.isLoop }) {
                    throw TLAError.semantic(
                        line: statement.line,
                        column: statement.column > 0
                            ? statement.column : nil,
                        message: "'continue' outside a loop; it "
                            + "proceeds to the innermost enclosing "
                            + "loop's next iteration")
                }
            case .assign, .assignIndex, .localDecl, .returnVoid,
                 .returnValue, .expression:
                if let label = statement.label {
                    throw TLAError.semantic(
                        line: statement.line,
                        message: "label '\(label)' does not name a "
                            + "loop or switch; only those can be "
                            + "'break' / 'continue' targets")
                }
            }
        }
    }
    try walk(body, frames: [])
}

private func analyzeAction(
    _ function: FunctionDecl,
    model: Model,
    types: [String: ValueType],
    enums: [String: EnumDecl],
    constantValues: [String: Value],
    signatures: [String: OperatorSignature],
    computedNames: Set<String>,
    functionNames: Set<String>
) throws(TLAError) -> AnalyzedAction {
    let variableNames = Set(model.variables.map(\.name))
    let constantNames = Set(model.constants.map(\.name))
    var analyzedParameters = try analyzeParameters(
        function, variableNames: variableNames, constantNames: constantNames,
        computedNames: computedNames, functionNames: functionNames, enums: enums,
        explicitDomainNames: boundedParameterNames(of: function)
    )
    try resolveBoundedDomains(
        of: function, parameters: &analyzedParameters,
        types: types, enums: enums, constantValues: constantValues,
        signatures: signatures
    )
    let parameterTypes = Dictionary(
        uniqueKeysWithValues: analyzedParameters.map { ($0.name, $0.type) }
    )
    // tla-ts skips a function whose parameters make more than 1,000,000
    // argument lists and reports the skip; until that report exists,
    // refuse clearly instead of enumerating forever. An explicit
    // `@bounded` domain counts by its own size, not the type's.
    var combinations = 1
    for parameter in analyzedParameters {
        let count = parameter.domainOverride?.count
            ?? parameter.type.domainCount
        let (product, overflow) = combinations
            .multipliedReportingOverflow(by: count)
        combinations = overflow ? Int.max : product
        if combinations > 1_000_000 {
            throw TLAError.semantic(
                line: function.line,
                message: "action '\(function.name)' would be called with more than "
                    + "1,000,000 argument combinations; narrow a parameter type"
            )
        }
    }
    let context = AnalysisContext(
        variableNames: variableNames,
        constantNames: constantNames,
        computedNames: computedNames,
        functionNames: functionNames,
        parameterNames: Set(parameterTypes.keys),
        types: types.merging(parameterTypes) { _, parameter in parameter },
        enums: enums,
        constantValues: constantValues,
        operators: signatures
    )
    try validateJumps(function.body)
    var paths = [ActionPath()]
    for statement in function.body {
        var next: [ActionPath] = []
        for path in paths {
            next.append(contentsOf: try expand(statement, into: path, context: context))
        }
        paths = next
        if paths.count > 10_000 {
            throw TLAError.semantic(
                line: function.line,
                message: "action '\(function.name)' expands to more than 10,000 "
                    + "execution paths; simplify its branches or loops"
            )
        }
    }
    // A path that assigns nothing is a guard that did not fire: the action
    // is disabled there, not a stuttering step. Only if every path assigns
    // nothing is the action a genuine no-op (UNCHANGED).
    if paths.contains(where: { !$0.assignments.isEmpty }) {
        paths.removeAll { $0.assignments.isEmpty }
    }
    return AnalyzedAction(
        name: function.name,
        parameters: analyzedParameters,
        paths: paths,
        line: function.line
    )
}

/// Merges loop-iteration paths that proceed to the next
/// iteration, so a branching body (a `continue` beside a
/// fallthrough, an if/else assigning on both sides) does
/// not double the paths at every unrolled depth. Two
/// paths merge when their outcomes are identical (guards
/// disjoin) or when their guards past the common prefix
/// are complementary single conditions (the merged value
/// is the conditional the branch means, and the guards
/// reduce to the prefix). Overlapping paths that are
/// neither stay separate: merging them would drop a
/// transition. A value both paths share as a strict
/// subexpression is factored into a `LET`, so the merged
/// conditional does not duplicate the previous iteration's
/// expression at every depth.
private func mergingProceedPaths(
    _ paths: [ActionPath], line: Int
) -> [ActionPath] {
    var result = paths
    var mergedAny = true
    while mergedAny {
        mergedAny = false
        outer: for i in result.indices {
            for j in result.indices where j > i {
                if let merged = mergeProceedPair(
                    result[i], result[j], line: line) {
                    result[i] = merged
                    result.remove(at: j)
                    mergedAny = true
                    break outer
                }
            }
        }
    }
    return result
}

private func mergeProceedPair(
    _ a: ActionPath, _ b: ActionPath, line: Int
) -> ActionPath? {
    guard !a.inactive, !b.inactive,
          a.bindings.map(\.name) == b.bindings.map(\.name),
          a.localTypes == b.localTypes,
          a.mutableLocals == b.mutableLocals,
          a.primeConstraints == b.primeConstraints,
          a.unchangedNames == b.unchangedNames
    else { return nil }
    var prefixCount = 0
    while prefixCount < a.guards.count,
          prefixCount < b.guards.count,
          a.guards[prefixCount] == b.guards[prefixCount] {
        prefixCount += 1
    }
    let prefix = Array(a.guards[..<prefixCount])
    let suffixA = Array(a.guards[prefixCount...])
    let suffixB = Array(b.guards[prefixCount...])
    // A variable one path assigns and the other does not
    // keeps its pre-state value on the other, as the
    // identifier it reads as.
    let assignmentNames = a.assignments.map(\.name)
        + b.assignments.map(\.name).filter {
            !a.assignments.map(\.name).contains($0)
        }
    func assignmentValue(
        _ path: ActionPath, _ name: String
    ) -> Expr {
        path.assignments.first { $0.name == name }?.value
            ?? Expr(.identifier(name), line: line)
    }
    let identical = assignmentNames.allSatisfy {
        assignmentValue(a, $0) == assignmentValue(b, $0)
    } && zip(a.bindings, b.bindings)
        .allSatisfy { $0.value == $1.value }
    var result = a
    if identical {
        func conjunction(_ guards: [Expr]) -> Expr? {
            guards.reduce(nil) { accumulated, guardExpr in
                guard let accumulated else { return guardExpr }
                return Expr(
                    .binary(.and, accumulated, guardExpr), line: line)
            }
        }
        switch (conjunction(suffixA), conjunction(suffixB)) {
        case (nil, _), (_, nil):
            result.guards = prefix
        case (let lhs?, let rhs?):
            result.guards = prefix + [
                Expr(.binary(.or, lhs, rhs), line: line)
            ]
        }
        result.assignments = assignmentNames.map { name in
            (name: name, value: assignmentValue(a, name))
        }
        return result
    }
    // Complementary single-condition suffixes: the branch
    // the two paths came from.
    guard suffixA.count == 1, suffixB.count == 1,
          negated(suffixA[0]) == suffixB[0]
            || negated(suffixB[0]) == suffixA[0]
    else { return nil }
    let condition = suffixA[0]
    result.guards = prefix
    // Names the factored LET must not capture.
    var usedNames: Set<String> = []
    var calls: Set<String> = []
    for expr in a.guards + b.guards
        + a.assignments.map(\.value) + b.assignments.map(\.value)
        + a.bindings.map(\.value) + b.bindings.map(\.value) {
        collectNames(in: expr, calls: &calls, identifiers: &usedNames)
    }
    usedNames.formUnion(a.assignments.map(\.name))
    usedNames.formUnion(a.bindings.map(\.name))
    func mergedValue(_ valueA: Expr, _ valueB: Expr) -> Expr {
        if valueA == valueB { return valueA }
        let conditional = Expr(
            .conditional(
                condition: condition, then: valueA, else: valueB),
            line: line)
        guard let shared = largestCommonStrictSubtree(valueA, valueB),
              exprSize(shared) >= 3
        else { return conditional }
        var number = 1
        while usedNames.contains("tlaMergedValue\(number)") {
            number += 1
        }
        let name = "tlaMergedValue\(number)"
        usedNames.insert(name)
        let reference = Expr(.identifier(name), line: line)
        return Expr(
            .letIn(
                bindings: [TLALetBinding(
                    name: name, parameters: [], value: shared)],
                body: Expr(
                    .conditional(
                        condition: condition,
                        then: replacingSubtree(
                            shared, with: reference, in: valueA),
                        else: replacingSubtree(
                            shared, with: reference, in: valueB)),
                    line: line)),
            line: line)
    }
    result.assignments = assignmentNames.map { name in
        (name: name, value: mergedValue(
            assignmentValue(a, name), assignmentValue(b, name)))
    }
    result.bindings = zip(a.bindings, b.bindings).map {
        (name: $0.name, value: mergedValue($0.value, $1.value))
    }
    return result
}

/// The largest expression occurring in a strict position
/// (always evaluated when the whole is) in both values:
/// factoring it into a `LET` evaluates it exactly where
/// both paths would have, under the merged guard.
private func largestCommonStrictSubtree(
    _ a: Expr, _ b: Expr
) -> Expr? {
    // Candidates near the roots: the shared previous
    // iteration value is a whole side or a few levels
    // down (`prev + 1` beside `prev + 2`). Searching
    // every subtree would be quadratic in the unroll
    // depth, whose expressions already grow with it.
    func candidates(_ expr: Expr, depth: Int) -> [Expr] {
        guard depth > 0 else { return [expr] }
        return [expr] + strictChildren(expr).flatMap {
            candidates($0, depth: depth - 1)
        }
    }
    let fromA = candidates(a, depth: 3)
    let fromB = Set(candidates(b, depth: 3))
    return fromA
        .filter { fromB.contains($0) }
        .max { exprSize($0) < exprSize($1) }
}

private func exprSize(_ expr: Expr) -> Int {
    1 + allChildren(expr).map(exprSize).reduce(0, +)
}

/// Children always evaluated when `expr` is, for the
/// expression forms the Swift frontend builds; other
/// forms report none, so nothing inside them is factored.
private func strictChildren(_ expr: Expr) -> [Expr] {
    switch expr.kind {
    case .unary(_, let inner), .unwrap(let inner),
         .tail(let inner), .enumPayload(let inner, _, _),
         .enumCaseMatch(let inner, _, _):
        return [inner]
    case .binary(let op, let left, let right):
        return (op == .and || op == .or) ? [left] : [left, right]
    case .index(let base, let key), .append(let base, let key),
         .setInsert(let base, let key), .setRemove(let base, let key):
        return [base, key]
    case .dictionaryUpdate(let base, let key, let value),
         .arrayUpdate(let base, let key, let value):
        return [base, key, value]
    case .coalesce(let left, _):
        return [left]
    case .conditional(let condition, _, _):
        return [condition]
    case .member(let base, _), .allSatisfy(let base, _):
        return [base]
    case .call(let base, _, let arguments):
        return [base] + arguments
    case .functionCall(_, let arguments),
         .enumCase(_, _, let arguments),
         .tupleLiteral(let arguments):
        return arguments.map(\.value)
    case .arrayLiteral(let elements), .setLiteral(let elements):
        return elements
    case .dictionaryLiteral(let entries):
        return entries.flatMap { [$0.key, $0.value] }
    case .letIn(_, let body):
        return [body]
    case .quantified(_, let binders, _):
        return binders.map(\.domain)
    default:
        return []
    }
}

private func allChildren(_ expr: Expr) -> [Expr] {
    switch expr.kind {
    case .conditional(let condition, let thenExpr, let elseExpr):
        return [condition, thenExpr, elseExpr]
    case .coalesce(let left, let right):
        return [left, right]
    case .binary(_, let left, let right):
        return [left, right]
    case .allSatisfy(let base, let predicate):
        return [base, predicate]
    case .letIn(let bindings, let body):
        return bindings.map(\.value) + [body]
    case .quantified(_, let binders, let body):
        return binders.map(\.domain) + [body]
    default:
        return strictChildren(expr)
    }
}

/// `expr` with every occurrence of `target` replaced.
/// Forms `strictChildren` does not descend into are left
/// as they are: an occurrence there stays, which is
/// correct, only larger.
private func replacingSubtree(
    _ target: Expr, with replacement: Expr, in expr: Expr
) -> Expr {
    if expr == target { return replacement }
    func map(_ inner: Expr) -> Expr {
        replacingSubtree(target, with: replacement, in: inner)
    }
    let kind: Expr.Kind
    switch expr.kind {
    case .unary(let op, let inner):
        kind = .unary(op, map(inner))
    case .binary(let op, let left, let right):
        kind = .binary(op, map(left), map(right))
    case .index(let base, let key):
        kind = .index(base: map(base), key: map(key))
    case .append(let base, let element):
        kind = .append(base: map(base), element: map(element))
    case .setInsert(let base, let element):
        kind = .setInsert(base: map(base), element: map(element))
    case .setRemove(let base, let element):
        kind = .setRemove(base: map(base), element: map(element))
    case .dictionaryUpdate(let base, let key, let value):
        kind = .dictionaryUpdate(
            base: map(base), key: map(key), value: map(value))
    case .arrayUpdate(let base, let index, let value):
        kind = .arrayUpdate(
            base: map(base), index: map(index), value: map(value))
    case .coalesce(let left, let right):
        kind = .coalesce(map(left), map(right))
    case .unwrap(let inner):
        kind = .unwrap(map(inner))
    case .tail(let inner):
        kind = .tail(base: map(inner))
    case .conditional(let condition, let thenExpr, let elseExpr):
        kind = .conditional(
            condition: map(condition), then: map(thenExpr),
            else: map(elseExpr))
    case .member(let base, let name):
        kind = .member(base: map(base), name: name)
    case .call(let base, let method, let arguments):
        kind = .call(
            base: map(base), method: method,
            arguments: arguments.map(map))
    case .allSatisfy(let base, let predicate):
        kind = .allSatisfy(base: map(base), predicate: map(predicate))
    case .functionCall(let name, let arguments):
        kind = .functionCall(
            name: name,
            arguments: arguments.map {
                CallArgument(label: $0.label, value: map($0.value))
            })
    case .enumCase(let typeName, let caseName, let arguments):
        kind = .enumCase(
            typeName: typeName, caseName: caseName,
            arguments: arguments.map {
                CallArgument(label: $0.label, value: map($0.value))
            })
    case .enumPayload(let base, let caseName, let index):
        kind = .enumPayload(
            base: map(base), caseName: caseName, index: index)
    case .enumCaseMatch(let subject, let typeName, let caseName):
        kind = .enumCaseMatch(
            subject: map(subject), typeName: typeName,
            caseName: caseName)
    case .arrayLiteral(let elements):
        kind = .arrayLiteral(elements.map(map))
    case .setLiteral(let elements):
        kind = .setLiteral(elements.map(map))
    case .tupleLiteral(let elements):
        kind = .tupleLiteral(elements.map {
            CallArgument(label: $0.label, value: map($0.value))
        })
    case .dictionaryLiteral(let entries):
        kind = .dictionaryLiteral(entries.map {
            DictionaryLiteralEntry(key: map($0.key), value: map($0.value))
        })
    case .letIn(let bindings, let body):
        kind = .letIn(
            bindings: bindings.map {
                TLALetBinding(
                    name: $0.name, parameters: $0.parameters,
                    value: map($0.value),
                    operatorParameters: $0.operatorParameters)
            },
            body: map(body))
    case .quantified(let isUniversal, let binders, let body):
        kind = .quantified(
            isUniversal: isUniversal,
            binders: binders.map {
                $0.withDomain(map($0.domain))
            },
            body: map(body))
    default:
        return expr
    }
    return Expr(kind, line: expr.line, column: expr.column)
}

/// The jump a statement is, when it is exactly `break` or
/// `continue` (a `guard` else block's whole content).
/// Whether a statement may be a `guard` else block's
/// whole content: `return`, `break`, or `continue`.
private func isGuardExit(_ statement: Stmt) -> Bool {
    if case .returnVoid = statement.kind { return true }
    return jumpOf(statement) != nil
}

private func jumpOf(_ statement: Stmt) -> ActionPath.Jump? {
    switch statement.kind {
    case .breakJump(let label): return .breakJump(label: label)
    case .continueJump(let label): return .continueJump(label: label)
    default: return nil
    }
}

/// Whether a jump targets the loop or switch labelled
/// `label` (nil for an unlabelled statement): an
/// unlabelled jump targets the innermost enclosing one,
/// which is this statement when the jump reaches it
/// unconsumed, and a labelled jump targets its label.
private func jumpTargets(_ jump: ActionPath.Jump, label: String?) -> Bool {
    jump.label == nil || jump.label == label
}

/// Splits one loop iteration's paths: those that proceed
/// to the next iteration (falling through, or a `continue`
/// targeting this loop, consumed) and those that leave
/// the loop (a `break` targeting it, consumed; a jump to
/// an outer statement or a `return`, propagated).
private func partitionLoopPaths(
    _ paths: [ActionPath], label: String?
) -> (proceed: [ActionPath], exits: [ActionPath]) {
    var proceed: [ActionPath] = []
    var exits: [ActionPath] = []
    for path in paths {
        if let jump = path.jump, jumpTargets(jump, label: label) {
            var consumed = path
            consumed.jump = nil
            if jump.isBreak {
                exits.append(consumed)
            } else {
                proceed.append(consumed)
            }
        } else if path.inactive {
            exits.append(path)
        } else {
            proceed.append(path)
        }
    }
    return (proceed, exits)
}

private func expand(
    _ statement: Stmt,
    into path: ActionPath,
    context: AnalysisContext
) throws(TLAError) -> [ActionPath] {
    let types = context.types.merging(path.localTypes) { _, local in local }
    let enums = context.enums
    switch statement.kind {
    case .assign(let name, let value):
        if path.localTypes[name] != nil {
            guard path.mutableLocals.contains(name) else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "cannot assign to '\(name)'; it is a 'let' binding"
                )
            }
            let substituted = try resolveEnumLiterals(
                substituting(value, assignments: path.substitutions),
                expected: types[name], types: types, enums: enums, operators: context.operators
            )
            let type = try inferType(
                of: substituted, types: types, enums: enums, operators: context.operators
            )
            if case .nilLiteral = substituted.kind,
               let expected = types[name], !isOptional(expected) {
                throw TLAError.semantic(
                    line: statement.line,
                    column: substituted.column > 0
                        ? substituted.column : nil,
                    message: "cannot assign nil to '\(name)' "
                        + "of type \(expected.swiftName)"
                )
            }
            if let type, let expected = types[name],
               !assignmentCompatible(expected: expected, actual: type) {
                throw TLAError.semantic(
                    line: statement.line,
                    column: substituted.column > 0
                        ? substituted.column : nil,
                    message: "cannot assign \(type.swiftName) to '\(name)' "
                        + "of type \(expected.swiftName)"
                )
            }
            if path.inactive { return [path] }
            var result = path
            if let existing = result.bindings.firstIndex(where: { $0.name == name }) {
                result.bindings[existing] = (name: name, value: substituted)
            } else {
                result.bindings.append((name: name, value: substituted))
            }
            return [result]
        }
        if context.computedNames.contains(name) {
            throw TLAError.semantic(
                line: statement.line,
                message: "cannot assign to computed property '\(name)'; "
                    + "it is derived from state"
            )
        }
        if context.constantNames.contains(name) {
            throw TLAError.semantic(line: statement.line, message: "cannot assign to constant '\(name)'")
        }
        if context.parameterNames.contains(name) {
            throw TLAError.semantic(line: statement.line, message: "cannot assign to parameter '\(name)'")
        }
        guard context.variableNames.contains(name) else {
            throw TLAError.semantic(
                line: statement.line,
                message: "cannot assign to undeclared name '\(name)'; declare it with 'var' at top level"
            )
        }
        let substituted = try resolveEnumLiterals(
            substituting(value, assignments: path.substitutions),
            expected: types[name], types: types, enums: enums, operators: context.operators
        )
        let type = try inferType(of: substituted, types: types, enums: enums, operators: context.operators)
        if let type, let expected = types[name], !assignmentCompatible(expected: expected, actual: type) {
            throw TLAError.semantic(
                line: statement.line,
                column: substituted.column > 0 ? substituted.column : nil,
                message: "cannot assign \(type.swiftName) to '\(name)' of type \(expected.swiftName)"
            )
        }
        if case .nilLiteral = substituted.kind, let expected = types[name],
           !isOptional(expected) {
            throw TLAError.semantic(
                line: statement.line,
                column: substituted.column > 0 ? substituted.column : nil,
                message: "cannot assign nil to '\(name)' of type \(expected.swiftName)"
            )
        }
        if path.inactive {
            return [path]
        }
        var result = path
        if let existing = result.assignments.firstIndex(where: { $0.name == name }) {
            result.assignments[existing] = (name: name, value: substituted)
        } else {
            result.assignments.append((name: name, value: substituted))
        }
        return [result]
    case .assignIndex(let name, let key, let value):
        let rootName = String(name.split(separator: ".").first ?? "")
        if context.constantNames.contains(rootName) {
            throw TLAError.semantic(line: statement.line, message: "cannot assign to constant '\(rootName)'")
        }
        if context.parameterNames.contains(rootName) {
            throw TLAError.semantic(line: statement.line, message: "cannot assign to parameter '\(rootName)'")
        }
        let isLocal = path.localTypes[rootName] != nil
        if isLocal, !path.mutableLocals.contains(rootName) {
            throw TLAError.semantic(
                line: statement.line,
                message: "cannot assign to '\(name)[...]'; '\(rootName)' is a 'let' binding"
            )
        }
        guard isLocal || context.variableNames.contains(rootName) else {
            throw TLAError.semantic(
                line: statement.line,
                message: "cannot assign to undeclared name '\(rootName)'; declare it with 'var' at top level"
            )
        }
        let keyType: ValueType
        let valueType: ValueType
        let isArray: Bool
        var recordField: RecordFieldType?
        switch types[rootName] {
        case .dictionary(let dictionaryKey, let dictionaryValue, _):
            keyType = dictionaryKey
            valueType = dictionaryValue
            isArray = false
        case .array(let element):
            keyType = .int
            valueType = element
            isArray = true
        case .record:
            let target = try recordAssignTarget(
                name: name, key: key, type: types[rootName],
                line: statement.line)
            guard let target else {
                throw TLAError.semantic(
                    line: statement.line,
                    message: "cannot assign into '\(name)' by "
                        + "subscript; assign a tuple element "
                        + "by label or position")
            }
            recordField = target.field
            keyType = .string
            valueType = target.field.type!
            isArray = false
        default:
            throw TLAError.semantic(
                line: statement.line,
                message: "'\(name)' is not a dictionary or array state variable; "
                    + "declare it like 'var \(name): [Account: Int] = [...]' "
                    + "or 'var \(name): [Int] = []'"
            )
        }
        let substitutedKey: Expr
        if let recordField {
            substitutedKey = Expr(
                .literal(.string(recordField.name)),
                line: statement.line)
        } else {
            substitutedKey = try resolveEnumLiterals(
                substituting(key, assignments: path.substitutions),
                expected: keyType, types: types, enums: enums,
                operators: context.operators)
        }
        // Validate the key against the dictionary's key domain.
        if recordField == nil {
            _ = try inferType(
                of: Expr(
                    .index(base: Expr(.identifier(rootName), line: statement.line), key: substitutedKey),
                    line: statement.line
                ),
                types: types, enums: enums
            )
        }
        let substitutedValue = try resolveEnumLiterals(
            substituting(value, assignments: path.substitutions),
            expected: valueType, types: types, enums: enums, operators: context.operators
        )
        let valueInferred = try inferType(of: substitutedValue, types: types, enums: enums, operators: context.operators)
        if case .nilLiteral = substitutedValue.kind,
           !isOptional(valueType) {
            throw TLAError.semantic(
                line: statement.line,
                column: substitutedValue.column > 0
                    ? substitutedValue.column : nil,
                message: "cannot assign nil to '\(name)[...]' "
                    + "of type \(valueType.swiftName)"
            )
        }
        if let valueInferred, !assignmentCompatible(expected: valueType, actual: valueInferred) {
            throw TLAError.semantic(
                line: statement.line,
                column: substitutedValue.column > 0
                    ? substitutedValue.column : nil,
                message: "cannot assign \(valueInferred.swiftName) to '\(name)[...]' "
                    + "of type \(valueType.swiftName)"
            )
        }
        if path.inactive {
            return [path]
        }
        // Sequential semantics: the base is the dictionary as already
        // updated on this path, so `balances[from] -= amount` followed by
        // `balances[to] += amount` reads the updated value when from == to.
        let base = substituting(
            Expr(.identifier(rootName), line: statement.line), assignments: path.substitutions
        )
        let update = isArray
            ? Expr(
                .arrayUpdate(base: base, index: substitutedKey, value: substitutedValue),
                line: statement.line
            )
            : Expr(
                .dictionaryUpdate(base: base, key: substitutedKey, value: substitutedValue),
                line: statement.line
            )
        var result = path
        if isLocal {
            if let existing = result.bindings.firstIndex(where: { $0.name == rootName }) {
                result.bindings[existing] = (name: rootName, value: update)
            } else {
                result.bindings.append((name: rootName, value: update))
            }
        } else if let existing = result.assignments.firstIndex(where: { $0.name == rootName }) {
            result.assignments[existing] = (name: rootName, value: update)
        } else {
            result.assignments.append((name: rootName, value: update))
        }
        return [result]
    case .ifElse(let condition, let thenBody, let elseBody):
        let substituted = try resolveEnumLiterals(
            substituting(condition, assignments: path.substitutions),
            expected: .bool, types: types, enums: enums, operators: context.operators
        )
        let type = try inferType(of: substituted, types: types, enums: enums, operators: context.operators)
        if case .nilLiteral = substituted.kind {
            throw TLAError.semantic(
                line: condition.line, column: condition.column > 0 ? condition.column : nil,
                message: "'if' condition must be Bool, found nil"
            )
        }
        if let type, type != .bool {
            throw TLAError.semantic(
                line: condition.line, column: condition.column > 0 ? condition.column : nil,
                message: "'if' condition must be Bool, found \(type.swiftName)"
            )
        }
        var thenPath = path
        thenPath.guards.append(substituted)
        var elsePath = path
        elsePath.guards.append(negated(substituted))
        var results: [ActionPath] = []
        for (body, start) in [(thenBody, thenPath), (elseBody, elsePath)] {
            results.append(contentsOf: try expandBody(body, into: start, context: context))
        }
        return results
    case .ifLet(let name, let value, let thenBody, let elseBody):
        let (resolved, wrapped) = try resolveOptionalBinding(
            name: name, value: value, path: path, types: types, context: context,
            line: statement.line
        )
        var thenPath = path
        thenPath.guards.append(Expr(
            .binary(.notEqual, resolved, Expr(.nilLiteral, line: statement.line)),
            line: statement.line
        ))
        thenPath.bindings.append((name: name, value: Expr(.unwrap(resolved), line: statement.line)))
        thenPath.localTypes[name] = wrapped
        var elsePath = path
        elsePath.guards.append(Expr(
            .binary(.equal, resolved, Expr(.nilLiteral, line: statement.line)),
            line: statement.line
        ))
        var results: [ActionPath] = []
        for expanded in try expandBody(thenBody, into: thenPath, context: context) {
            results.append(strippingLocals([name], from: expanded))
        }
        results.append(contentsOf: try expandBody(elseBody, into: elsePath, context: context))
        return results
    case .guardLet(let name, let value, let elseBody):
        guard elseBody.count == 1, isGuardExit(elseBody[0]) else {
            throw TLAError.semantic(
                line: statement.line,
                message: "a 'guard let' else block must be exactly "
                    + "'return', 'break', or 'continue'"
            )
        }
        let (resolved, wrapped) = try resolveOptionalBinding(
            name: name, value: value, path: path, types: types, context: context,
            line: statement.line
        )
        var result = path
        if !path.inactive {
            result.guards.append(Expr(
                .binary(.notEqual, resolved, Expr(.nilLiteral, line: statement.line)),
                line: statement.line
            ))
            result.bindings.append(
                (name: name, value: Expr(.unwrap(resolved), line: statement.line))
            )
            result.localTypes[name] = wrapped
        }
        if let jump = jumpOf(elseBody[0]), !path.inactive {
            var failure = path
            failure.guards.append(Expr(
                .binary(.equal, resolved, Expr(.nilLiteral, line: statement.line)),
                line: statement.line
            ))
            failure.jump = jump
            return [result, failure]
        }
        return [result]
    case .switchStmt(let subject, let cases):
        return try expandSwitch(
            subject: subject, cases: cases, label: statement.label,
            into: path, line: statement.line, context: context
        )
    case .guardElse(let conditions, let elseBody):
        guard elseBody.count == 1, isGuardExit(elseBody[0]) else {
            throw TLAError.semantic(
                line: statement.line,
                message: "a 'guard' else block must be exactly "
                    + "'return', 'break', or 'continue'; "
                    + "write the condition the other way around instead"
            )
        }
        var result = path
        var resolvedConditions: [Expr] = []
        for condition in conditions {
            let substituted = try resolveEnumLiterals(
                substituting(condition, assignments: path.substitutions),
                expected: .bool, types: types, enums: enums, operators: context.operators
            )
            let type = try inferType(of: substituted, types: types, enums: enums, operators: context.operators)
            if case .nilLiteral = substituted.kind {
                throw TLAError.semantic(
                    line: condition.line, column: condition.column > 0 ? condition.column : nil,
                    message: "'guard' condition must be Bool, found nil"
                )
            }
            if let type, type != .bool {
                throw TLAError.semantic(
                    line: condition.line, column: condition.column > 0 ? condition.column : nil,
                    message: "'guard' condition must be Bool, found \(type.swiftName)"
                )
            }
            resolvedConditions.append(substituted)
            if !path.inactive {
                result.guards.append(substituted)
            }
        }
        if let jump = jumpOf(elseBody[0]), !path.inactive {
            // The else block runs where a condition first
            // fails: earlier conditions held, this one did
            // not, as the clauses apply left to right.
            var results = [result]
            for index in resolvedConditions.indices {
                var failure = path
                failure.guards.append(
                    contentsOf: resolvedConditions[..<index])
                failure.guards.append(
                    negated(resolvedConditions[index]))
                failure.jump = jump
                results.append(failure)
            }
            return results
        }
        return [result]
    case .localDecl(let name, let annotation, let value, let isMutable):
        if reservedNames.contains(name) || context.variableNames.contains(name)
            || context.constantNames.contains(name) || context.computedNames.contains(name)
            || context.functionNames.contains(name) || context.parameterNames.contains(name)
            || enums[name] != nil || path.localTypes[name] != nil {
            throw TLAError.semantic(
                line: statement.line,
                message: "local binding '\(name)' collides with an existing name; "
                    + "rename the binding (locals do not shadow in a model)"
            )
        }
        var expected: ValueType?
        if let annotation {
            expected = try resolveAnnotation(annotation, line: statement.line, enums: enums)
        }
        let substituted = try resolveEnumLiterals(
            substituting(value, assignments: path.substitutions),
            expected: expected, types: types, enums: enums, operators: context.operators
        )
        let inferred = try inferType(
            of: substituted, types: types, enums: enums, operators: context.operators
        )
        guard let type = expected ?? inferred else {
            throw TLAError.semantic(
                line: statement.line,
                message: "cannot infer the type of local '\(name)'; add a type annotation"
            )
        }
        if let inferred, !assignmentCompatible(expected: type, actual: inferred) {
            throw TLAError.semantic(
                line: statement.line,
                message: "local '\(name)' is annotated \(type.swiftName) "
                    + "but its value is \(inferred.swiftName)"
            )
        }
        if path.inactive { return [path] }
        var result = path
        result.bindings.append((name: name, value: substituted))
        result.localTypes[name] = type
        if isMutable { result.mutableLocals.insert(name) }
        return [result]
    case .forIn(let name, let iterable, let body):
        return try expandForIn(
            name: name, iterable: iterable, body: body,
            label: statement.label,
            into: path, line: statement.line, context: context
        )
    case .whileLoop(let clauses, let body, let repeatFirst):
        return try expandWhile(
            clauses: clauses, body: body, repeatFirst: repeatFirst,
            label: statement.label,
            into: path, line: statement.line, context: context
        )
    case .breakJump(let label):
        if path.inactive { return [path] }
        var result = path
        result.jump = .breakJump(label: label)
        return [result]
    case .continueJump(let label):
        if path.inactive { return [path] }
        var result = path
        result.jump = .continueJump(label: label)
        return [result]
    case .returnVoid:
        var result = path
        result.terminated = true
        return [result]
    case .returnValue:
        throw TLAError.semantic(
            line: statement.line,
            message: "'return' with a value in an action is not supported; "
                + "actions return nothing (invariants return their Bool expression)"
        )
    case .expression(let expression):
        return try expandMutatingCall(
            expression, into: path, line: statement.line, context: context
        )
    }
}

/// A mutating collection call as a statement: `queue.append(x)`,
/// `queue.removeFirst()`, `seen.insert(x)`, `seen.remove(x)`. Each
/// lowers to an assignment of the updated collection, referring to the
/// pre-state like every other assignment. The return values of
/// `removeFirst()` / `remove(_:)` are not supported; read
/// `queue.first` / `seen.contains(x)` first.
private func expandMutatingCall(
    _ expression: Expr,
    into path: ActionPath,
    line: Int,
    context: AnalysisContext
) throws(TLAError) -> [ActionPath] {
    let types = context.types.merging(path.localTypes) { _, local in local }
    guard case .call(let base, let method, let arguments) = expression.kind,
          ["append", "removeFirst", "insert", "remove"].contains(method) else {
        let resolved = try resolveEnumLiterals(
            expression, expected: nil, types: types, enums: context.enums, operators: context.operators
        )
        _ = try inferType(of: resolved, types: types, enums: context.enums, operators: context.operators)
        throw TLAError.semantic(
            line: line,
            message: "expression statements in actions are not supported; "
                + "assign to a state variable, or call append / removeFirst / "
                + "insert / remove on one"
        )
    }
    guard case .identifier(let name) = base.kind else {
        throw TLAError.semantic(
            line: line,
            message: "'\(method)' must be called on a state variable directly"
        )
    }
    if context.constantNames.contains(name) {
        throw TLAError.semantic(line: line, message: "cannot mutate constant '\(name)'")
    }
    if context.parameterNames.contains(name) {
        throw TLAError.semantic(line: line, message: "cannot mutate parameter '\(name)'")
    }
    let isLocal = path.localTypes[name] != nil
    if isLocal, !path.mutableLocals.contains(name) {
        throw TLAError.semantic(
            line: line,
            message: "cannot mutate '\(name)'; it is a 'let' binding"
        )
    }
    guard isLocal || context.variableNames.contains(name), let variableType = types[name] else {
        throw TLAError.semantic(
            line: line,
            message: "cannot mutate undeclared name '\(name)'; declare it with 'var' at top level"
        )
    }
    let elementType: ValueType
    switch (method, variableType) {
    case ("append", .array(let element)), ("removeFirst", .array(let element)),
         ("insert", .set(let element)), ("remove", .set(let element)):
        elementType = element
    case ("append", _), ("removeFirst", _):
        throw TLAError.semantic(
            line: line,
            message: "'\(method)' requires an array, but '\(name)' is \(variableType.swiftName)"
        )
    default:
        throw TLAError.semantic(
            line: line,
            message: "'\(method)' requires a set, but '\(name)' is \(variableType.swiftName)"
        )
    }
    let expectedArguments = method == "removeFirst" ? 0 : 1
    guard arguments.count == expectedArguments else {
        throw TLAError.semantic(
            line: line,
            message: "'\(method)' takes \(expectedArguments) argument(s), "
                + "found \(arguments.count)"
        )
    }
    var resolvedArgument: Expr?
    if let argument = arguments.first {
        let substituted = try resolveEnumLiterals(
            substituting(argument, assignments: path.substitutions),
            expected: elementType, types: types, enums: context.enums
        )
        if case .nilLiteral = substituted.kind,
           !isOptional(elementType) {
            throw TLAError.semantic(
                line: line,
                column: substituted.column > 0
                    ? substituted.column : nil,
                message: "'\(method)' argument cannot be nil; "
                    + "'\(name)' holds \(elementType.swiftName)"
            )
        }
        let argumentType = try inferType(of: substituted, types: types, enums: context.enums, operators: context.operators)
        if let argumentType, !assignmentCompatible(expected: elementType, actual: argumentType) {
            throw TLAError.semantic(
                line: line,
                column: substituted.column > 0
                    ? substituted.column : nil,
                message: "'\(method)' argument is \(argumentType.swiftName) "
                    + "but '\(name)' holds \(elementType.swiftName)"
            )
        }
        resolvedArgument = substituted
    }
    if path.inactive {
        return [path]
    }
    let currentValue = substituting(
        Expr(.identifier(name), line: line), assignments: path.substitutions
    )
    let updated: Expr
    switch method {
    case "append":
        updated = Expr(.append(base: currentValue, element: resolvedArgument!), line: line)
    case "removeFirst":
        updated = Expr(.tail(base: currentValue), line: line)
    case "insert":
        updated = Expr(.setInsert(base: currentValue, element: resolvedArgument!), line: line)
    default:
        updated = Expr(.setRemove(base: currentValue, element: resolvedArgument!), line: line)
    }
    var result = path
    if isLocal {
        if let existing = result.bindings.firstIndex(where: { $0.name == name }) {
            result.bindings[existing] = (name: name, value: updated)
        } else {
            result.bindings.append((name: name, value: updated))
        }
    } else if let existing = result.assignments.firstIndex(where: { $0.name == name }) {
        result.assignments[existing] = (name: name, value: updated)
    } else {
        result.assignments.append((name: name, value: updated))
    }
    return [result]
}

func isOptional(_ type: ValueType) -> Bool {
    if case .optional = type { return true }
    return false
}

/// Validates an `if let` / `guard let` binding and returns the resolved
/// optional expression and its wrapped type. The binding name must not
/// shadow a top-level declaration, parameter, or earlier binding: in the
/// generated TLA+ there is no scope for it to shadow in.
private func resolveOptionalBinding(
    name: String,
    value: Expr,
    path: ActionPath,
    types: [String: ValueType],
    context: AnalysisContext,
    line: Int
) throws(TLAError) -> (resolved: Expr, wrapped: ValueType) {
    if reservedNames.contains(name) || context.variableNames.contains(name)
        || context.constantNames.contains(name) || context.parameterNames.contains(name)
        || context.computedNames.contains(name) || context.functionNames.contains(name)
        || context.enums[name] != nil || path.localTypes[name] != nil {
        throw TLAError.semantic(
            line: line,
            message: "binding '\(name)' collides with an existing name; rename the binding"
        )
    }
    let resolved = try resolveEnumLiterals(
        substituting(value, assignments: path.substitutions),
        expected: nil, types: types, enums: context.enums, operators: context.operators
    )
    // A `while let` re-checks its binding after the body
    // assigned nil to the optional: the substituted value
    // is then the nil literal, whose type is unknown, so
    // fall back to the written expression's type for the
    // wrapped type.
    var type = try inferType(of: resolved, types: types, enums: context.enums, operators: context.operators)
    if type == nil {
        type = try inferType(
            of: try resolveEnumLiterals(
                value, expected: nil, types: types,
                enums: context.enums, operators: context.operators),
            types: types, enums: context.enums, operators: context.operators)
    }
    guard let type, case .optional(let wrapped) = type else {
        throw TLAError.semantic(
            line: line,
            message: "'if let' / 'guard let' / 'while let' requires an optional value, found "
                + (type?.swiftName ?? "nil")
        )
    }
    return (resolved, wrapped)
}

/// Removes locals declared in a nested scope once it ends, so a name
/// declared in a branch is out of scope after it (as in Swift), while
/// assignments and guards that already substituted it stay.
func strippingLocals(_ names: Set<String>, from path: ActionPath) -> ActionPath {
    var result = path
    result.bindings.removeAll { names.contains($0.name) }
    for name in names {
        result.localTypes[name] = nil
        result.mutableLocals.remove(name)
    }
    return result
}

private func expandBody(
    _ body: [Stmt],
    into path: ActionPath,
    context: AnalysisContext
) throws(TLAError) -> [ActionPath] {
    var paths = [path]
    for inner in body {
        var next: [ActionPath] = []
        for branchPath in paths {
            next.append(contentsOf: try expand(inner, into: branchPath, context: context))
        }
        paths = next
        if paths.count > 10_000 {
            throw TLAError.semantic(
                line: inner.line, column: inner.column > 0 ? inner.column : nil,
                message: "this branch expands to more than 10,000 execution paths; "
                    + "simplify its branches or loops"
            )
        }
    }
    let outerLocals = Set(path.localTypes.keys)
    return paths.map { expanded in
        strippingLocals(Set(expanded.localTypes.keys).subtracting(outerLocals), from: expanded)
    }
}

/// What a `for` loop iterates over, resolved once: a static
/// sequence of element expressions (a range, `allCases`, a
/// literal), a dynamic set, whose iteration order is
/// unspecified, or a dynamic array, whose length is
/// state-dependent. An action branches over every order of
/// a dynamic set; a pure body returns one value and cannot,
/// so it rejects that case instead. A dynamic array's order
/// is its index order, so both branch on the length
/// condition per index, against the array as it stood at
/// loop entry.
private enum ForExpansion {
    case elements([(Expr, ValueType)])
    case dynamicSet(resolved: Expr, elementType: ValueType)
    case dynamicArray(resolved: Expr, elementType: ValueType)
}

/// `index < resolved.count`: whether iteration `index` of
/// a dynamic-array loop runs, against the entry snapshot.
private func dynamicArrayLengthCondition(
    resolved: Expr, index: Int, line: Int
) -> Expr {
    Expr(
        .binary(
            .less,
            Expr(.literal(.int(index)), line: line),
            Expr(.member(base: resolved, name: "count"), line: line)),
        line: line)
}

/// `resolved[index]`: the element iteration `index` binds,
/// read from the entry snapshot.
private func dynamicArrayElement(
    resolved: Expr, index: Int, line: Int
) -> Expr {
    Expr(
        .index(
            base: resolved,
            key: Expr(.literal(.int(index)), line: line)),
        line: line)
}

private func forExpansion(
    iterable: ForIterable,
    into path: ActionPath,
    line: Int,
    context: AnalysisContext
) throws(TLAError) -> ForExpansion {
    let types = context.types.merging(path.localTypes) { _, local in local }
    let enums = context.enums
    switch iterable {
    case .range(let lower, let upper, let inclusive):
        func bound(_ expression: Expr, _ which: String) throws(TLAError) -> Int {
            let resolved = try resolveEnumLiterals(
                substituting(expression, assignments: path.substitutions),
                expected: .int, types: types, enums: enums, operators: context.operators
            )
            do throws(TLAError) {
                let value = try evaluate(resolved, environment: Environment(context.constantValues))
                guard case .int(let int) = value else {
                    throw TLAError.semantic(
                        line: expression.line, column: expression.column > 0 ? expression.column : nil,
                        message: "for loop \(which) bound must be an Int"
                    )
                }
                return int
            } catch {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "for loop \(which) bound must be a literal or constant; "
                        + "a state-dependent range is not supported yet"
                )
            }
        }
        let lowerValue = try bound(lower, "lower")
        let upperValue = try bound(upper, "upper")
        let end = inclusive ? upperValue + 1 : upperValue
        guard lowerValue <= end else {
            throw TLAError.semantic(
                line: line,
                message: "for loop range \(lowerValue)\(inclusive ? "..." : "..<")\(upperValue) "
                    + "is invalid (Swift traps on a reversed range)"
            )
        }
        guard end - lowerValue <= 100 else {
            throw TLAError.semantic(
                line: line,
                message: "for loop unrolls at most 100 iterations; "
                    + "this range has \(end - lowerValue)"
            )
        }
        return .elements(
            (lowerValue..<end).map { (Expr(.literal(.int($0)), line: line), ValueType.int) }
        )
    case .expression(let expression):
        if case .memberAccess(let typeName, "allCases") = expression.kind {
            guard let typeName, let enumDecl = enums[typeName] else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'\(typeName ?? "").allCases' requires an enum declared in the model"
                )
            }
            if enumDecl.hasPayloads {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'\(enumDecl.name).allCases' is not "
                        + "available: '\(enumDecl.name)' has "
                        + "associated values, so it is not "
                        + "CaseIterable; switch over the value "
                        + "or take it as a parameter instead")
            }
            let elementType = try enumValueType(enumDecl, enums: enums)
            return .elements(enumDecl.caseNames.map {
                (Expr(.literal(.enumeration(typeName: enumDecl.name, caseName: $0)), line: line),
                 elementType)
            })
        }
        let substituted = substituting(expression, assignments: path.substitutions)
        if case .arrayLiteral(let elements) = substituted.kind {
            if elements.isEmpty {
                // Nothing iterates; the element type is unknowable, so
                // the body cannot be validated. It also cannot run.
                return .elements([])
            }
            // `[.alice, .bob]`: find the one enum containing every
            // unqualified case, if there is exactly one.
            var expectedElement: ValueType?
            let unqualified = elements.compactMap { element -> String? in
                if case .memberAccess(nil, let caseName) = element.kind { return caseName }
                return nil
            }
            if !unqualified.isEmpty {
                // A nested enum sits in the table under both
                // spellings; it is one candidate, not two.
                var seenNames: Set<String> = []
                let candidates = enums.values.filter { enumDecl in
                    seenNames.insert(enumDecl.name).inserted
                        && unqualified.allSatisfy {
                            enumDecl.caseNames.contains($0)
                        }
                }
                if candidates.count == 1, let only = candidates.first {
                    expectedElement = try enumValueType(only, enums: enums)
                }
            }
            var resolvedElements: [(Expr, ValueType)] = []
            for element in elements {
                let resolved = try resolveEnumLiterals(
                    element, expected: expectedElement, types: types, enums: enums,
                    operators: context.operators
                )
                guard let elementType = try inferType(
                    of: resolved, types: types, enums: enums, operators: context.operators
                ) else {
                    throw TLAError.semantic(
                        line: element.line,
                        message: "cannot infer the type of a for loop element; "
                            + "qualify enum cases ('Account.alice')"
                    )
                }
                if let first = resolvedElements.first,
                   !equalityCompatible(first.1, elementType) {
                    throw TLAError.semantic(
                        line: element.line,
                        message: "for loop elements must all have the same type; "
                            + "found \(first.1.swiftName) and \(elementType.swiftName)"
                    )
                }
                resolvedElements.append((resolved, elementType))
            }
            return .elements(resolvedElements)
        }
        let resolved = try resolveEnumLiterals(
            substituted, expected: nil, types: types, enums: enums,
            operators: context.operators
        )
        let iterableType = try inferType(
            of: resolved, types: types, enums: enums, operators: context.operators
        )
        switch iterableType {
        case .set(let elementType):
            return .dynamicSet(resolved: resolved, elementType: elementType)
        case .array(let elementType):
            return .dynamicArray(resolved: resolved, elementType: elementType)
        case .dictionary:
            throw TLAError.semantic(
                line: line,
                message: "iterating a dictionary is not supported yet; "
                    + "iterate its key enum's allCases and subscript instead"
            )
        default:
            throw TLAError.semantic(
                line: line,
                message: "for loop requires a finite sequence (allCases, an array or "
                    + "set literal, a range, or a set), found "
                    + (iterableType?.swiftName ?? "an unknown type")
            )
        }
    }
}

/// A `for` loop unrolls over a finite sequence. The sequence is
/// evaluated once, before the body runs (as in Swift): element
/// expressions and a dynamic set's snapshot are captured in pre-loop
/// terms, so mutating state in the body does not change what is
/// iterated over.
///
/// A dynamic set branches over every iteration order: Swift leaves set
/// iteration order unspecified, so checking one order could miss a
/// violation another order reaches. That is only feasible for a small
/// element domain, so larger domains are a clear error. A dynamic
/// array iterates in index order, so each index branches on the
/// length condition against the entry snapshot, as a `while` loop
/// branches on its condition; an array longer than the unroll cap
/// traps instead of silently truncating the iteration.
private func expandForIn(
    name: String,
    iterable: ForIterable,
    body: [Stmt],
    label: String?,
    into path: ActionPath,
    line: Int,
    context: AnalysisContext
) throws(TLAError) -> [ActionPath] {
    let enums = context.enums
    if name != "_",
       reservedNames.contains(name) || context.variableNames.contains(name)
        || context.constantNames.contains(name) || context.computedNames.contains(name)
        || context.functionNames.contains(name) || context.parameterNames.contains(name)
        || enums[name] != nil || path.localTypes[name] != nil {
        throw TLAError.semantic(
            line: line,
            message: "loop variable '\(name)' collides with an existing name; "
                + "rename it (locals do not shadow in a model)"
        )
    }

    func expandIteration(
        binding: Expr, elementType: ValueType, into start: ActionPath
    ) throws(TLAError) -> [ActionPath] {
        var iterationPath = start
        if name != "_" {
            iterationPath.bindings.append((name: name, value: binding))
            iterationPath.localTypes[name] = elementType
        }
        let expanded = try expandBody(body, into: iterationPath, context: context)
        return expanded.map { strippingLocals([name], from: $0) }
    }

    // Static sequences: (element expression, element type) per iteration.
    func expandStatic(
        _ elements: [(Expr, ValueType)]
    ) throws(TLAError) -> [ActionPath] {
        if path.inactive {
            // Validate the body once; nothing runs after a return.
            guard let first = elements.first else { return [path] }
            _ = try expandIteration(binding: first.0, elementType: first.1, into: path)
            return [path]
        }
        var paths = [path]
        var exits: [ActionPath] = []
        for (element, elementType) in elements {
            var next: [ActionPath] = []
            for current in paths {
                next.append(contentsOf: try expandIteration(
                    binding: element, elementType: elementType, into: current
                ))
            }
            let partitioned = partitionLoopPaths(next, label: label)
            paths = mergingProceedPaths(partitioned.proceed, line: line)
            exits.append(contentsOf: partitioned.exits)
        }
        return exits + paths
    }

    switch try forExpansion(
        iterable: iterable, into: path, line: line, context: context
    ) {
    case .elements(let elements):
        return try expandStatic(elements)
    case .dynamicArray(let resolved, let elementType):
        if path.inactive {
            // Validate the body once; nothing runs after a return.
            _ = try expandIteration(
                binding: dynamicArrayElement(
                    resolved: resolved, index: 0, line: line),
                elementType: elementType, into: path)
            return [path]
        }
        // One exit path per length, plus the trapping path
        // past the cap. Exit depths that assign identically
        // merge, as a while loop's do. The accumulated
        // length conditions simplify to one: exiting at
        // depth `index` is exactly `count == index`, and a
        // body that returns at depth `index` entered
        // exactly when `index - 1 < count` (which implies
        // every earlier length condition).
        func lengthGuard(
            _ condition: Expr, into current: ActionPath,
            loopGuardIndices: [Int]
        ) -> ActionPath {
            var result = current
            // The length condition takes the first loop
            // guard's place, so it is evaluated before any
            // guard the body branched on (which may read
            // the element the length condition bounds) and
            // after every guard that preceded the loop.
            let insertAt = loopGuardIndices.first ?? result.guards.count
            result.guards = result.guards.enumerated()
                .filter { !loopGuardIndices.contains($0.offset) }
                .map(\.element)
            result.guards.insert(
                condition,
                at: min(insertAt, result.guards.count))
            return result
        }
        func iterate(
            index: Int, into current: ActionPath,
            loopGuardIndices: [Int]
        ) throws(TLAError) -> [ActionPath] {
            if current.inactive {
                if index == 0 {
                    return [current]
                }
                return [lengthGuard(
                    dynamicArrayLengthCondition(
                        resolved: resolved, index: index - 1, line: line),
                    into: current, loopGuardIndices: loopGuardIndices)]
            }
            let condition = dynamicArrayLengthCondition(
                resolved: resolved, index: index, line: line)
            let exitPath = lengthGuard(
                Expr(
                    .binary(
                        .equal,
                        Expr(
                            .member(base: resolved, name: "count"),
                            line: line),
                        Expr(.literal(.int(index)), line: line)),
                    line: line),
                into: current, loopGuardIndices: loopGuardIndices)
            var enterPath = current
            enterPath.guards.append(condition)
            if index >= dynamicArrayUnrollLimit {
                var trapPath = lengthGuard(
                    condition, into: current,
                    loopGuardIndices: loopGuardIndices)
                trapPath.guards.append(Expr(
                    .trap(dynamicArrayTrapMessage()), line: line))
                return [exitPath, trapPath]
            }
            var results = [exitPath]
            let partitioned = partitionLoopPaths(
                try expandIteration(
                    binding: dynamicArrayElement(
                        resolved: resolved, index: index, line: line),
                    elementType: elementType, into: enterPath),
                label: label)
            // A path that leaves the loop here (break, an
            // outer jump, a return) entered this iteration,
            // so its length conditions simplify to that.
            for exited in partitioned.exits {
                results.append(lengthGuard(
                    condition, into: exited,
                    loopGuardIndices: loopGuardIndices
                        + [current.guards.count]))
            }
            for expanded in mergingProceedPaths(
                partitioned.proceed, line: line) {
                results.append(contentsOf: try iterate(
                    index: index + 1, into: expanded,
                    loopGuardIndices: loopGuardIndices
                        + [current.guards.count]))
                if results.count > 10_000 {
                    throw TLAError.semantic(
                        line: line,
                        message: "this loop expands to more than 10,000 "
                            + "execution paths; simplify its branches "
                            + "or loops"
                    )
                }
            }
            return results
        }
        return mergingWhileExits(
            try iterate(index: 0, into: path, loopGuardIndices: []),
            line: line)
    case .dynamicSet(let resolved, let elementType):
        let domain = elementType.domain
        guard domain.count <= 4 else {
            throw TLAError.semantic(
                line: line,
                message: "iterating a Set<\(elementType.swiftName)> would branch over "
                    + "every order of its \(domain.count)-value domain; "
                    + "iterate an enum's allCases or a literal instead"
            )
        }
        if path.inactive {
            guard let first = domain.first else { return [path] }
            _ = try expandIteration(
                binding: Expr(.literal(first), line: line),
                elementType: elementType, into: path
            )
            return [path]
        }
        var results: [ActionPath] = []
        for order in permutations(domain) {
            var paths = [path]
            var exits: [ActionPath] = []
            for value in order {
                let contains = Expr(
                    .call(
                        base: resolved, method: "contains",
                        arguments: [Expr(.literal(value), line: line)]
                    ),
                    line: line
                )
                var next: [ActionPath] = []
                for current in paths {
                    var presentPath = current
                    presentPath.guards.append(contains)
                    next.append(contentsOf: try expandIteration(
                        binding: Expr(.literal(value), line: line),
                        elementType: elementType, into: presentPath
                    ))
                    var absentPath = current
                    absentPath.guards.append(negated(contains))
                    next.append(absentPath)
                }
                let partitioned = partitionLoopPaths(next, label: label)
                paths = mergingProceedPaths(
                    partitioned.proceed, line: line)
                exits.append(contentsOf: partitioned.exits)
            }
            results.append(contentsOf: exits + paths)
        }
        return results
    }
}

/// Branches a `while` condition list on one path: the path
/// where every clause holds (bindings in scope), and one
/// exit path per clause that can fail, where the earlier
/// clauses held and this one did not. Clauses apply left to
/// right, as in `if`, so a later clause reads an earlier
/// binding and is only evaluated where the earlier clauses
/// held. A literal clause prunes its impossible branch;
/// `canEnter` is false when a clause is literally false,
/// and the enter path then only validates the body.
private func branchWhileClauses(
    _ clauses: [ConditionClause],
    into path: ActionPath,
    line: Int,
    context: AnalysisContext
) throws(TLAError) -> (enter: ActionPath, canEnter: Bool, exits: [ActionPath]) {
    var enter = path
    var exits: [ActionPath] = []
    var bindingNames: [String] = []
    for clause in clauses {
        let types = context.types.merging(enter.localTypes) { _, local in local }
        switch clause {
        case .expression(let condition):
            let substituted = try resolveEnumLiterals(
                substituting(condition, assignments: enter.substitutions),
                expected: .bool, types: types, enums: context.enums,
                operators: context.operators
            )
            let type = try inferType(
                of: substituted, types: types, enums: context.enums,
                operators: context.operators)
            if case .nilLiteral = substituted.kind {
                throw TLAError.semantic(
                    line: condition.line, column: condition.column > 0 ? condition.column : nil,
                    message: "'while' condition must be Bool, found nil"
                )
            }
            if let type, type != .bool {
                throw TLAError.semantic(
                    line: condition.line, column: condition.column > 0 ? condition.column : nil,
                    message: "'while' condition must be Bool, found \(type.swiftName)"
                )
            }
            if case .literal(.bool(true)) = substituted.kind {
                continue
            }
            var exitPath = enter
            if !path.inactive {
                exitPath.guards.append(negated(substituted))
            }
            exits.append(strippingLocals(Set(bindingNames), from: exitPath))
            if case .literal(.bool(false)) = substituted.kind {
                return (enter, false, exits)
            }
            if !path.inactive {
                enter.guards.append(substituted)
            }
        case .binding(let name, let value, _):
            let (resolved, wrapped) = try resolveOptionalBinding(
                name: name, value: value, path: enter, types: types,
                context: context, line: line
            )
            var exitPath = enter
            if !path.inactive {
                exitPath.guards.append(Expr(
                    .binary(
                        .equal, resolved,
                        Expr(.nilLiteral, line: line)),
                    line: line))
            }
            exits.append(strippingLocals(Set(bindingNames), from: exitPath))
            if !path.inactive {
                enter.guards.append(Expr(
                    .binary(
                        .notEqual, resolved,
                        Expr(.nilLiteral, line: line)),
                    line: line))
            }
            enter.bindings.append(
                (name: name, value: Expr(.unwrap(resolved), line: line)))
            enter.localTypes[name] = wrapped
            bindingNames.append(name)
        }
    }
    return (enter, true, exits)
}

/// A `while` loop unrolls a bounded number of iterations:
/// each iteration branches on the condition clauses, so the
/// action gets one path per exit depth, with the loop's
/// assignments substituted into later conditions as
/// sequential semantics require. A loop that has not
/// exited at the unroll cap gets a trapping guard on that
/// path: the check crashes with a trace naming the limit
/// instead of silently truncating the transitions (which
/// could hide a violation) or disabling the action.
/// `repeat`-`while` runs the body once before the first
/// check; the cap counts body executions either way.
private func expandWhile(
    clauses: [ConditionClause],
    body: [Stmt],
    repeatFirst: Bool,
    label: String?,
    into path: ActionPath,
    line: Int,
    context: AnalysisContext
) throws(TLAError) -> [ActionPath] {
    let bindingNames = Set(clauses.compactMap { clause -> String? in
        if case .binding(let name, _, _) = clause { return name }
        return nil
    })
    func iterate(
        depth: Int, into current: ActionPath, checkFirst: Bool
    ) throws(TLAError) -> [ActionPath] {
        if current.inactive {
            // Validate the clauses and body once; nothing
            // runs after a return.
            let (enter, _, _) = try branchWhileClauses(
                clauses, into: current, line: line, context: context)
            _ = try expandBody(body, into: enter, context: context)
            return [current]
        }
        if !checkFirst {
            var results: [ActionPath] = []
            let partitioned = partitionLoopPaths(
                try expandBody(body, into: current, context: context),
                label: label)
            results.append(contentsOf: partitioned.exits)
            for expanded in mergingProceedPaths(
                partitioned.proceed, line: line) {
                results.append(contentsOf: try iterate(
                    depth: depth + 1, into: expanded, checkFirst: true))
                if results.count > 10_000 {
                    throw TLAError.semantic(
                        line: line,
                        message: "this loop expands to more than 10,000 "
                            + "execution paths; simplify its branches "
                            + "or loops"
                    )
                }
            }
            return results
        }
        let (enter, canEnter, exits) = try branchWhileClauses(
            clauses, into: current, line: line, context: context)
        var results = exits
        guard canEnter else {
            // A literally false clause: the body never runs,
            // but it is still validated once, as an `if`
            // branch is.
            _ = try expandBody(body, into: enter, context: context)
            return results
        }
        if depth >= whileUnrollLimit {
            var crashed = enter
            crashed.guards.append(Expr(
                .trap(whileUnrollTrapMessage(repeatFirst: repeatFirst)),
                line: line))
            results.append(strippingLocals(bindingNames, from: crashed))
            return results
        }
        let partitioned = partitionLoopPaths(
            try expandBody(body, into: enter, context: context)
                .map { strippingLocals(bindingNames, from: $0) },
            label: label)
        results.append(contentsOf: partitioned.exits)
        for stripped in mergingProceedPaths(
            partitioned.proceed, line: line) {
            results.append(contentsOf: try iterate(
                depth: depth + 1, into: stripped, checkFirst: true))
            if results.count > 10_000 {
                throw TLAError.semantic(
                    line: line,
                    message: "this loop expands to more than 10,000 "
                        + "execution paths; simplify its branches "
                        + "or loops"
                )
            }
        }
        return results
    }
    let paths = try iterate(depth: 0, into: path, checkFirst: !repeatFirst)
    return mergingWhileExits(paths, line: line)
}

/// Exit depths that assign identically (a `while let` that
/// clears its optional on the first pass, a `repeat` that
/// resets state) are one transition, not a hundred: merge
/// them, disjoining their guards, so the unroll cap does
/// not manufacture duplicate paths. The trapping path at
/// the cap never merges: its crash is the point.
private func mergingWhileExits(
    _ paths: [ActionPath], line: Int
) -> [ActionPath] {
    func traps(_ path: ActionPath) -> Bool {
        path.guards.contains { guardExpr in
            if case .trap = guardExpr.kind { return true }
            return false
        }
    }
    // Hashing the outcome, not pairwise comparison: a
    // draining loop's assignment expressions grow with
    // the exit depth, so comparing every pair of paths
    // is quartic in the unroll cap.
    struct OutcomeKey: Hashable {
        var assignments: [String]
        var assignmentValues: [Expr]
        var bindings: [String]
        var bindingValues: [Expr]
        var primeConstraints: [Expr]
        var unchangedNames: [String]
        var terminated: Bool
        var jump: String
        var localTypes: String
        var mutableLocals: [String]
    }
    func outcomeKey(_ path: ActionPath) -> OutcomeKey {
        OutcomeKey(
            assignments: path.assignments.map(\.name),
            assignmentValues: path.assignments.map(\.value),
            bindings: path.bindings.map(\.name),
            bindingValues: path.bindings.map(\.value),
            primeConstraints: path.primeConstraints,
            unchangedNames: path.unchangedNames,
            terminated: path.terminated,
            jump: path.jump.map {
                ($0.isBreak ? "break" : "continue")
                    + ($0.label.map { " \($0)" } ?? "")
            } ?? "",
            localTypes: path.localTypes
                .sorted { $0.key < $1.key }
                .map { "\($0.key):\($0.value.swiftName)" }
                .joined(separator: ";"),
            mutableLocals: path.mutableLocals.sorted())
    }
    func conjunction(_ guards: [Expr]) -> Expr? {
        guards.reduce(nil) { accumulated, guardExpr in
            guard let accumulated else { return guardExpr }
            return Expr(
                .binary(.and, accumulated, guardExpr), line: line)
        }
    }
    var merged: [ActionPath] = []
    var indexByOutcome: [OutcomeKey: Int] = [:]
    for path in paths {
        if !traps(path),
            let index = indexByOutcome[outcomeKey(path)] {
            switch (conjunction(merged[index].guards), conjunction(path.guards)) {
            case (nil, _), (_, nil):
                merged[index].guards = []
            case (let lhs?, let rhs?):
                merged[index].guards = [
                    Expr(.binary(.or, lhs, rhs), line: line)
                ]
            }
        } else {
            if !traps(path) {
                indexByOutcome[outcomeKey(path)] = merged.count
            }
            merged.append(path)
        }
    }
    return merged
}

private func permutations(_ values: [Value]) -> [[Value]] {
    guard values.count > 1 else { return [values] }
    var result: [[Value]] = []
    for (index, value) in values.enumerated() {
        var rest = values
        rest.remove(at: index)
        for tail in permutations(rest) {
            result.append([value] + tail)
        }
    }
    return result
}

/// A switch is a choice of paths, like if/else: each case's enabling
/// condition is `subject = pattern` (several patterns disjoin), and
/// `default` is the negation of every other pattern. Exhaustiveness
/// follows the Swift compiler: enum and Bool switches must cover every
/// value or have a default; Int and String switches require a default.
/// The enabling condition of each switch case, in case order:
/// `subject = pattern` (several patterns disjoin) for a case,
/// and for `default` the negation of every other pattern (nil
/// when there are no other patterns, so it always runs).
/// Exhaustiveness follows the Swift compiler: enum and Bool
/// switches must cover every value or have a default; Int and
/// String switches require a default. Shared by action paths
/// and pure bodies, so both spellings check the same switch.
private func switchCaseGuards(
    subject: Expr,
    cases: [SwitchCase],
    into path: ActionPath,
    line: Int,
    context: AnalysisContext
) throws(TLAError) -> [(
    isDefault: Bool, guard: Expr?,
    bindings: [(name: String, value: Expr, type: ValueType)]
)] {
    let types = context.types.merging(path.localTypes) { _, local in local }
    let enums = context.enums
    let resolvedSubject = try resolveEnumLiterals(
        substituting(subject, assignments: path.substitutions),
        expected: nil, types: types, enums: enums, operators: context.operators
    )
    guard let subjectType = try inferType(of: resolvedSubject, types: types, enums: enums, operators: context.operators) else {
        throw TLAError.semantic(
            line: subject.line,
            message: "cannot infer the type of the switch subject"
        )
    }

    var defaultCount = 0
    var covered: [Value] = []
    var coveredCases: Set<String> = []
    var allGuards: [Expr] = []
    var patternGuards: [(
        isDefault: Bool, guard: Expr?,
        bindings: [(name: String, value: Expr, type: ValueType)]
    )] = []
    for switchCase in cases {
        guard let patterns = switchCase.patterns else {
            defaultCount += 1
            patternGuards.append((isDefault: true, guard: nil, bindings: []))
            continue
        }
        if patterns.count > 1,
           patterns.contains(where: { !$0.bindings.isEmpty }) {
            throw TLAError.semantic(
                line: switchCase.line,
                message: "a switch case with payload bindings "
                    + "takes one pattern; split the patterns "
                    + "into separate cases")
        }
        var equalities: [Expr] = []
        var caseBindings: [(name: String, value: Expr, type: ValueType)] = []
        for pattern in patterns {
            if pattern.bindings.isEmpty,
               case .enumCase(let typeName, let caseName, let arguments)
                = pattern.expr.kind,
               case .enumeration(let subjectEnum, let subjectCases)
                = subjectType,
               let subjectCase = subjectCases.first(
                where: { $0.name == caseName }) {
                // A literal payload pattern, `.failed(2)`:
                // labels may be omitted in a pattern, unlike
                // in an expression.
                if let typeName, typeName != subjectEnum,
                   enums[typeName]?.name != subjectEnum {
                    throw TLAError.semantic(
                        line: pattern.expr.line,
                        message: "switch pattern is \(typeName) "
                            + "but the subject is "
                            + "\(subjectType.swiftName)")
                }
                guard arguments.count == subjectCase.payloads.count else {
                    throw TLAError.semantic(
                        line: pattern.expr.line,
                        message: "enum case '.\(caseName)' takes "
                            + "\(subjectCase.payloads.count) associated "
                            + "value(s), found \(arguments.count)")
                }
                var resolvedArguments: [CallArgument] = []
                for (argument, payload) in zip(
                    arguments, subjectCase.payloads) {
                    if let label = argument.label, label != payload.label {
                        throw TLAError.semantic(
                            line: argument.value.line,
                            message: "enum case '.\(caseName)' payload "
                                + "label is "
                                + "\(payload.label.map { "'\($0):'" } ?? "unlabeled")"
                                + ", found '\(label):'")
                    }
                    resolvedArguments.append(CallArgument(
                        label: payload.label,
                        value: try resolveEnumLiterals(
                            argument.value, expected: payload.type,
                            types: types, enums: enums,
                            operators: context.operators)))
                }
                let resolved = Expr(
                    .enumCase(
                        typeName: subjectEnum, caseName: caseName,
                        arguments: resolvedArguments),
                    line: pattern.expr.line)
                // Inference checks each literal payload
                // against the payload's type.
                _ = try inferType(
                    of: resolved, types: types, enums: enums,
                    operators: context.operators)
                let value = try patternValue(resolved, context: context)
                covered.append(value)
                if subjectCase.payloads.isEmpty {
                    coveredCases.insert(caseName)
                }
                equalities.append(Expr(
                    .binary(.equal, resolvedSubject, resolved),
                    line: pattern.expr.line))
                continue
            }
            if pattern.bindings.isEmpty {
                let resolved = try resolveEnumLiterals(
                    pattern.expr, expected: subjectType, types: types,
                    enums: enums, operators: context.operators
                )
                let patternType = try inferType(
                    of: resolved, types: types, enums: enums,
                    operators: context.operators)
                if let patternType, patternType != subjectType {
                    throw TLAError.semantic(
                        line: pattern.expr.line,
                        message: "switch pattern is \(patternType.swiftName) "
                            + "but the subject is \(subjectType.swiftName)"
                    )
                }
                let value = try patternValue(resolved, context: context)
                covered.append(value)
                if case .enumeration(_, let caseName, let payloads) = value,
                   payloads.isEmpty {
                    coveredCases.insert(caseName)
                }
                equalities.append(Expr(
                    .binary(.equal, resolvedSubject, resolved),
                    line: pattern.expr.line
                ))
                continue
            }
            // A payload-binding pattern: `.failed(let code)`.
            // The guard is the case match plus an equality per
            // literal payload position; bindings read the
            // payload off the subject.
            guard case .enumCase(let typeName, let caseName, let arguments)
                = pattern.expr.kind,
                  case .enumeration(let subjectEnum, let subjectCases)
                    = subjectType,
                  let subjectCase = subjectCases.first(
                    where: { $0.name == caseName })
            else {
                throw TLAError.semantic(
                    line: pattern.expr.line,
                    message: "payload bindings need an enum case "
                        + "pattern over an enum subject, as in "
                        + "'case .failed(let code)'")
            }
            if let typeName, typeName != subjectEnum,
               enums[typeName]?.name != subjectEnum {
                throw TLAError.semantic(
                    line: pattern.expr.line,
                    message: "switch pattern is \(typeName) "
                        + "but the subject is \(subjectType.swiftName)")
            }
            guard arguments.count <= subjectCase.payloads.count else {
                throw TLAError.semantic(
                    line: pattern.expr.line,
                    message: "enum case '.\(caseName)' takes "
                        + "\(subjectCase.payloads.count) associated "
                        + "value(s), found \(arguments.count)")
            }
            let boundIndices = Set(pattern.bindings.map(\.index))
            var conjuncts = [Expr(
                .enumCaseMatch(
                    subject: resolvedSubject, typeName: subjectEnum,
                    caseName: caseName),
                line: pattern.expr.line)]
            for (index, argument) in arguments.enumerated() {
                let payload = subjectCase.payloads[index]
                if let label = argument.label, label != payload.label {
                    throw TLAError.semantic(
                        line: argument.value.line,
                        message: "enum case '.\(caseName)' payload "
                            + "label is "
                            + "\(payload.label.map { "'\($0):'" } ?? "unlabeled")"
                            + ", found "
                            + "\(argument.label.map { "'\($0):'" } ?? "unlabeled")")
                }
                if boundIndices.contains(index) { continue }
                let resolved = try resolveEnumLiterals(
                    argument.value, expected: payload.type,
                    types: types, enums: enums,
                    operators: context.operators)
                if case .nilLiteral = resolved.kind,
                   !isOptional(payload.type) {
                    throw TLAError.semantic(
                        line: argument.value.line,
                        column: argument.value.column > 0
                            ? argument.value.column : nil,
                        message: "argument "
                            + "\(payload.label.map { "'\($0)'" } ?? "\(index + 1)")"
                            + " of '.\(caseName)' cannot be nil; "
                            + "its type is \(payload.type.swiftName)")
                }
                let literalType = try inferType(
                    of: resolved, types: types, enums: enums,
                    operators: context.operators)
                if let literalType,
                   !assignmentCompatible(
                       expected: payload.type, actual: literalType) {
                    throw TLAError.semantic(
                        line: argument.value.line,
                        column: argument.value.column > 0
                            ? argument.value.column : nil,
                        message: "argument "
                            + "\(payload.label.map { "'\($0)'" } ?? "\(index + 1)")"
                            + " of '.\(caseName)' is "
                            + "\(literalType.swiftName), expected "
                            + "\(payload.type.swiftName)")
                }
                _ = try patternValue(resolved, context: context)
                conjuncts.append(Expr(
                    .binary(
                        .equal,
                        Expr(
                            .enumPayload(
                                base: resolvedSubject,
                                caseName: caseName, index: index),
                            line: argument.value.line),
                        resolved),
                    line: argument.value.line))
            }
            if arguments.enumerated().allSatisfy({
                boundIndices.contains($0.offset)
            }) {
                // Every mentioned position binds or wildcards;
                // unmentioned positions (the DSL spelling)
                // wildcard too, so the case is covered.
                coveredCases.insert(caseName)
            }
            for binding in pattern.bindings where binding.name != "_" {
                if types[binding.name] != nil
                    || enums[binding.name] != nil {
                    throw TLAError.semantic(
                        line: pattern.expr.line,
                        message: "switch binding '\(binding.name)' "
                            + "collides with an existing name; "
                            + "rename it (locals do not shadow "
                            + "in a model)")
                }
                caseBindings.append((
                    name: binding.name,
                    value: Expr(
                        .enumPayload(
                            base: resolvedSubject,
                            caseName: caseName, index: binding.index),
                        line: pattern.expr.line),
                    type: subjectCase.payloads[binding.index].type))
            }
            equalities.append(conjuncts.dropFirst().reduce(conjuncts[0]) {
                Expr(.binary(.and, $0, $1), line: pattern.expr.line)
            })
        }
        let caseGuard = disjunction(equalities)
        allGuards.append(caseGuard)
        patternGuards.append((
            isDefault: false, guard: caseGuard, bindings: caseBindings))
    }
    guard defaultCount <= 1 else {
        throw TLAError.semantic(line: line, message: "switch has more than one 'default' case")
    }
    if defaultCount == 0 {
        switch subjectType {
        case .enumeration(_, let cases):
            let missing = cases.map(\.name).filter {
                !coveredCases.contains($0)
            }
            if !missing.isEmpty {
                throw TLAError.semantic(
                    line: line,
                    message: "switch over \(subjectType.swiftName) is not exhaustive; "
                        + "missing \(missing.map { ".\($0)" }.joined(separator: ", ")) "
                        + "(add the cases or a 'default'; a literal "
                        + "payload pattern covers only that payload)")
            }
        case .bool:
            if !(covered.contains(.bool(true)) && covered.contains(.bool(false))) {
                throw TLAError.semantic(
                    line: line,
                    message: "switch over Bool is not exhaustive; "
                        + "cover both true and false or add a 'default'"
                )
            }
        case .int, .string:
            throw TLAError.semantic(
                line: line,
                message: "switch over \(subjectType.swiftName) is not exhaustive; "
                    + "add a 'default' case"
            )
        case .dictionary, .optional, .array, .set, .record:
            throw TLAError.semantic(
                line: line,
                message: "switch over \(subjectType.swiftName) is not supported yet; "
                    + "use 'if' / 'guard' conditions instead"
            )
        }
    }
    if defaultCount == 1, !allGuards.isEmpty {
        let defaultGuard = negated(disjunction(allGuards))
        patternGuards = patternGuards.map {
            $0.isDefault
                ? (isDefault: true, guard: defaultGuard, bindings: [])
                : $0
        }
    }
    return patternGuards
}

private func expandSwitch(
    subject: Expr,
    cases: [SwitchCase],
    label: String?,
    into path: ActionPath,
    line: Int,
    context: AnalysisContext
) throws(TLAError) -> [ActionPath] {
    let patternGuards = try switchCaseGuards(
        subject: subject, cases: cases, into: path, line: line,
        context: context)
    var results: [ActionPath] = []
    for (switchCase, patternGuard) in zip(cases, patternGuards) {
        var casePath = path
        if let guardCondition = patternGuard.guard, !path.inactive {
            casePath.guards.append(guardCondition)
        }
        for binding in patternGuard.bindings {
            casePath.bindings.append(
                (name: binding.name, value: binding.value))
            casePath.localTypes[binding.name] = binding.type
        }
        let bindingNames = Set(patternGuard.bindings.map(\.name))
        for expanded in try expandBody(
            switchCase.body, into: casePath, context: context) {
            var result = strippingLocals(bindingNames, from: expanded)
            // An unlabelled break here breaks the switch
            // (the innermost enclosing statement), as in
            // Swift; a continue, or a jump to an outer
            // label, propagates.
            if let jump = result.jump, jump.isBreak,
               jumpTargets(jump, label: label) {
                result.jump = nil
            }
            results.append(result)
        }
    }
    return results
}
/// The value a switch pattern matches. Only literals, enum cases, and
/// constants may be patterns; a variable or parameter pattern would be a
/// value binding in Swift, which is not supported yet.
private func patternValue(_ pattern: Expr, context: AnalysisContext) throws(TLAError) -> Value {
    switch pattern.kind {
    case .literal, .unary(.negate, _), .tupleLiteral:
        return try evaluate(pattern, environment: Environment(context.constantValues))
    case .enumCase(let typeName, let caseName, let arguments):
        var payloads: [EnumPayloadValue] = []
        for argument in arguments {
            payloads.append(EnumPayloadValue(
                label: argument.label,
                value: try patternValue(argument.value, context: context)))
        }
        return .enumeration(
            typeName: typeName ?? "", caseName: caseName,
            payloads: payloads)
    case .identifier(let name):
        guard let value = context.constantValues[name] else {
            throw TLAError.semantic(
                line: pattern.line,
                message: "switch pattern '\(name)' is not a literal or constant; "
                    + "value-binding patterns are not supported yet"
            )
        }
        return value
    case .memberAccess, .unary, .binary, .dictionaryLiteral, .index,
         .dictionaryUpdate, .nilLiteral, .coalesce, .unwrap,
         .arrayLiteral, .setLiteral, .member, .call, .append, .tail,
         .arrayUpdate, .setInsert, .setRemove, .conditional, .functionCall, .allSatisfy,
         .quantified, .setBuilder, .functionConstructor, .functionSet, .recordSet, .except, .tlaIndex, .choose, .letIn, .prime, .unchanged, .always, .eventually, .leadsTo, .actionBox, .actionDiamond, .fairness, .trap, .lambda, .enabled, .label, .subexpression, .subexpressionApply, .actionCompose,
         .enumPayload, .enumCaseMatch:
        throw TLAError.semantic(
            line: pattern.line,
            message: "switch patterns must be literals, enum cases, or constants"
        )
    }
}

private func disjunction(_ expressions: [Expr]) -> Expr {
    expressions.dropFirst().reduce(expressions[0]) { result, next in
        Expr(.binary(.or, result, next), line: next.line)
    }
}

/// Replaces identifiers in `expression` with their already-assigned
/// right-hand sides, so the result refers only to the pre-state. Inserted
/// subtrees are not re-substituted: they already refer to the pre-state.
/// Renames operator calls whose name is in `names` by prefixing
/// them: inner-module references inside an INSTANCE expansion.
func renamingCalls(
    _ expression: Expr, names: Set<String>, prefix: String
) -> Expr {
    substituting(expression, assignments: [], renaming: (names, prefix))
}

/// The substitution entry scan: which candidate names
/// appear (in the `namesAppearing` sense) and whether a
/// renaming name appears. Binder presence is the
/// expression summary's flag, so the scan stops as soon
/// as both questions are decided instead of walking a
/// binder-free tree to its end (slice 130).
private func substitutionScan(
    in expression: borrowing Expr,
    candidates: borrowing [Int],
    renamingNames: borrowing Set<Int>?,
    candidateBloom: UInt64,
    found: inout [Bool],
    remaining: inout Int,
    renamingFound: inout Bool
) {
    // A subtree reading none of the candidate names
    // decides nothing (slice 122). A candidate
    // occurring only as a binder name is not a read:
    // dropping it changes nothing, as every occurrence
    // under that binder is shadowed. Names compare by
    // interned id: identifier/call expressions and
    // binders carry theirs, so the scan hashes no
    // string per node (slice 133).
    if expression.nameBloom & candidateBloom == 0 {
        return
    }
    func visit(_ id: Int) {
        for index in candidates.indices
        where !found[index] && candidates[index] == id {
            found[index] = true
            remaining -= 1
        }
        if !renamingFound,
           renamingNames?.contains(id) == true {
            renamingFound = true
        }
    }
    switch expression.kind {
    case .identifier, .functionCall:
        visit(expression.nameID)
    case .memberAccess(let typeName, _):
        if let typeName { visit(NameInterner.id(for: typeName)) }
    case .quantified(_, let binders, _),
         .functionConstructor(let binders, _),
         .setBuilder(_, let binders, _):
        for binder in binders {
            for id in binder.boundNameIDs { visit(id) }
        }
    case .choose(let binder, _):
        for id in binder.boundNameIDs { visit(id) }
    case .letIn(let bindings, _):
        for binding in bindings {
            visit(binding.nameID)
            for id in binding.parameterIDs { visit(id) }
        }
    case .lambda(let parameters, _):
        for parameter in parameters {
            visit(NameInterner.id(for: parameter))
        }
    default:
        break
    }
    if renamingFound, remaining == 0 {
        return
    }
    forEachExpressionChild(of: expression) { child in
        substitutionScan(
            in: child, candidates: candidates,
            renamingNames: renamingNames,
            candidateBloom: candidateBloom, found: &found,
            remaining: &remaining,
            renamingFound: &renamingFound)
        return !(renamingFound && remaining == 0)
    }
}
func substituting(
    _ expression: borrowing Expr,
    assignments: [(name: String, value: Expr)],
    renaming: (names: Set<String>, prefix: String)? = nil
) -> Expr {
    substitutingByIDEntry(
        expression,
        assignments: assignments.map {
            (
                name: $0.name,
                id: NameInterner.id(for: $0.name),
                value: $0.value)
        },
        renamingIDs: renaming.map {
            (
                names: Set($0.names.map {
                    NameInterner.id(for: $0)
                }),
                prefix: $0.prefix
            )
        })
}

/// The substitution entry scan by interned id, for
/// callers that already carry assignment ids (the
/// predicate solver's definition expansion): interning
/// the assignment names again per successor took the
/// interner lock per name (slice 133).
func substitutingByIDEntry(
    _ expression: borrowing Expr,
    assignments: [(name: String, id: Int, value: Expr)],
    renamingIDs: (names: Set<Int>, prefix: String)? = nil
) -> Expr {
    // One name scan decides relevance. A substitution
    // whose names never appear returns the expression
    // untouched instead of rebuilding the whole tree,
    // and each relevant assignment value's free names
    // are collected once here rather than re-scanned
    // at every binder node below (YoYoAllGraphs'
    // successor generation spent most of its time in
    // that rebuild). Candidates compare by interned
    // id: the scan and the rebuild walk hashed or
    // compared name strings at every node before.
    var found = [Bool](
        repeating: false, count: assignments.count)
    var remaining = assignments.count
    var renamingFound = renamingIDs == nil
    let hasBinder = expression.containsBinder
    var scanBloom: UInt64 = 0
    for assignment in assignments {
        scanBloom |= Expr.nameBloomBit(forID: assignment.id)
    }
    if let renamingIDs {
        for id in renamingIDs.names {
            scanBloom |= Expr.nameBloomBit(forID: id)
        }
    }
    // The summary decides irrelevance without a
    // walk: no candidate or renaming name is read.
    if expression.nameBloom & scanBloom == 0 {
        return copy expression
    }
    substitutionScan(
        in: expression,
        candidates: assignments.map(\.id),
        renamingNames: renamingIDs?.names,
        candidateBloom: scanBloom,
        found: &found, remaining: &remaining,
        renamingFound: &renamingFound)
    var relevant: [(name: String, id: Int, value: Expr)] = []
    for index in assignments.indices where found[index] {
        relevant.append(assignments[index])
    }
    if relevant.isEmpty,
       renamingIDs == nil || !renamingFound {
        return copy expression
    }
    var bloom: UInt64 = 0
    for assignment in relevant {
        bloom |= Expr.nameBloomBit(forID: assignment.id)
    }
    if let renamingIDs {
        for id in renamingIDs.names {
            bloom |= Expr.nameBloomBit(forID: id)
        }
    }
    return substitutingByID(
        expression, assignments: relevant,
        renamingIDs: renamingIDs,
        valueNameIDs: hasBinder
            ? relevant.map { freeNameIDsAppearing(in: $0.value) }
            : Array(
                repeating: Set<Int>(),
                count: relevant.count),
        candidateBloom: bloom)
}

/// The substitution rebuild, with candidates, renaming
/// names, and assignment values' free names all as
/// interned ids (slice 133). Assignment order is the
/// entry order: identifier and call substitution take
/// the first assignment for a name, the member-access
/// base the last, exactly as the string form did.
private func substitutingByID(
    _ expression: borrowing Expr,
    assignments: [(name: String, id: Int, value: Expr)],
    renamingIDs: (names: Set<Int>, prefix: String)?,
    valueNameIDs: [Set<Int>],
    candidateBloom: UInt64
) -> Expr {
    // Prune subtrees that read none of the candidate
    // names: rebuilding them per successor was the
    // remaining YoYoAllGraphs cost (slice 122). The
    // bloom is a superset of the read names, so a
    // disjoint summary proves nothing below can be
    // replaced or renamed, and no inserted value can
    // be captured there.
    if expression.nameBloom & candidateBloom == 0 {
        return copy expression
    }
    // Capture avoidance: a binder whose name appears
    // free in an assignment value would capture that
    // value when it is inserted under the binder
    // (NanoBlockchain's `\E block \in received[node] :
    // ProcessOpenBlock(node, block)`, whose body is
    // `LET block == signedBlock.block IN ...`:
    // substituting signedBlock := block must not let
    // the LET's block capture the existential's).
    // Rename such binders first.
    let binderIDs: [Int] = switch expression.kind {
    case .quantified(_, let binders, _),
         .functionConstructor(let binders, _),
         .setBuilder(_, let binders, _):
        binders.flatMap(\.boundNameIDs)
    case .choose(let binder, _):
        binder.boundNameIDs
    case .letIn(let bindings, _):
        bindings.map(\.nameID)
            + bindings.flatMap(\.parameterIDs)
    case .lambda(let parameters, _):
        parameters.map { NameInterner.id(for: $0) }
    default:
        []
    }
    if !binderIDs.isEmpty, !assignments.isEmpty {
        // Only build the captured-name union when a
        // binder name actually appears in a value that
        // would be inserted under it; the union was
        // rebuilt at every binder node before.
        let captures = binderIDs.contains { binder in
            zip(assignments, valueNameIDs).contains {
                !binderIDs.contains($0.0.id)
                    && $0.1.contains(binder)
            }
        }
        if captures {
            let capturedNames = Set(
                zip(assignments, valueNameIDs)
                    .filter { !binderIDs.contains($0.0.id) }
                    .reduce(into: Set<Int>()) {
                        $0.formUnion($1.1)
                    }
                    .map { NameInterner.name(for: $0) })
            var taken = capturedNames.union(
                namesAppearing(in: expression))
            var counter = 0
            let renamed = alphaRenamingBinders(
                expression, avoiding: capturedNames
            ) { binder in
                var candidate: String
                repeat {
                    counter += 1
                    candidate = "\(binder)__subst\(counter)"
                } while taken.contains(candidate)
                taken.insert(candidate)
                return candidate
            }
            return substitutingByID(
                renamed, assignments: assignments,
                renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
        }
    }
    // Assignments narrowed by shadowing keep their
    // value-name sets paired. The narrowed calls used to
    // omit `valueNames`, which re-entered the entry scan
    // over the whole subtree at every binder body -- the
    // other half of the YoYoAllGraphs profile.
    func keeping(
        _ assignments: borrowing [
            (name: String, id: Int, value: Expr)
        ],
        _ valueNameIDs: borrowing [Set<Int>],
        _ predicate: (Int) -> Bool
    ) -> (
        assignments: [(name: String, id: Int, value: Expr)],
        valueNameIDs: [Set<Int>]
    ) {
        var keptAssignments: [
            (name: String, id: Int, value: Expr)
        ] = []
        var keptNames: [Set<Int>] = []
        for (assignment, names)
            in zip(assignments, valueNameIDs)
        where predicate(assignment.id) {
            keptAssignments.append(assignment)
            keptNames.append(names)
        }
        return (keptAssignments, keptNames)
    }
    switch expression.kind {
    case .literal, .nilLiteral:
        return copy expression
    case .memberAccess(let typeName, let caseName):
        // `local.ready` / `local.rawValue` where `local` is
        // substituted: the member read moves onto the
        // substituted value, as `local.0` (a member read
        // already) does. A qualified enum case's base is a
        // type name, never a substituted local.
        if let typeName,
           let assigned = assignments.last(where: {
               $0.name == typeName
           }) {
            return Expr(
                .member(base: assigned.value, name: caseName),
                line: expression.line, column: expression.column)
        }
        return copy expression
    case .enumCase(let typeName, let caseName, let arguments):
        return Expr(
            .enumCase(
                typeName: typeName, caseName: caseName,
                arguments: arguments.map {
                    CallArgument(
                        label: $0.label,
                        value: substitutingByID(
                            $0.value, assignments: assignments,
                            renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom))
                }),
            line: expression.line, column: expression.column)
    case .enumPayload(let base, let caseName, let index):
        return Expr(
            .enumPayload(
                base: substitutingByID(
                    base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                caseName: caseName, index: index),
            line: expression.line, column: expression.column)
    case .enumCaseMatch(let subject, let typeName, let caseName):
        return Expr(
            .enumCaseMatch(
                subject: substitutingByID(
                    subject, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                typeName: typeName, caseName: caseName),
            line: expression.line, column: expression.column)
    case .dictionaryLiteral(let entries):
        return Expr(
            .dictionaryLiteral(entries.map {
                DictionaryLiteralEntry(
                    key: substitutingByID($0.key, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                    value: substitutingByID($0.value, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
                )
            }),
            line: expression.line, column: expression.column
        )
    case .index(let base, let key):
        return Expr(
            .index(
                base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                key: substitutingByID(key, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
            ),
            line: expression.line, column: expression.column
        )
    case .dictionaryUpdate(let base, let key, let value):
        return Expr(
            .dictionaryUpdate(
                base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                key: substitutingByID(key, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                value: substitutingByID(value, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
            ),
            line: expression.line, column: expression.column
        )
    case .coalesce(let left, let right):
        return Expr(
            .coalesce(
                substitutingByID(left, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                substitutingByID(right, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
            ),
            line: expression.line, column: expression.column
        )
    case .unwrap(let inner):
        return Expr(.unwrap(substitutingByID(inner, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)), line: expression.line, column: expression.column)
    case .arrayLiteral(let elements):
        return Expr(
            .arrayLiteral(elements.map { substitutingByID($0, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom) }),
            line: expression.line, column: expression.column
        )
    case .setLiteral(let elements):
        return Expr(
            .setLiteral(elements.map { substitutingByID($0, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom) }),
            line: expression.line, column: expression.column
        )
    case .tupleLiteral(let elements):
        return Expr(
            .tupleLiteral(elements.map {
                CallArgument(
                    label: $0.label,
                    value: substitutingByID(
                        $0.value, assignments: assignments,
                        renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom))
            }),
            line: expression.line, column: expression.column
        )
    case .member(let base, let name):
        return Expr(
            .member(base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom), name: name),
            line: expression.line, column: expression.column
        )
    case .call(let base, let method, let arguments):
        return Expr(
            .call(
                base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                method: method,
                arguments: arguments.map { substitutingByID($0, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom) }
            ),
            line: expression.line, column: expression.column
        )
    case .allSatisfy(let base, let predicate):
        return Expr(
            .allSatisfy(
                base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                predicate: {
                    let kept = keeping(assignments, valueNameIDs) { $0 != dollarZeroNameID }
                    return substitutingByID(
                        predicate,
                        assignments: kept.assignments,
                        renamingIDs: renamingIDs,
                        valueNameIDs: kept.valueNameIDs, candidateBloom: candidateBloom)
                }()
            ),
            line: expression.line, column: expression.column
        )
    case .append(let base, let element):
        return Expr(
            .append(
                base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                element: substitutingByID(element, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
            ),
            line: expression.line, column: expression.column
        )
    case .tail(let base):
        return Expr(.tail(base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)), line: expression.line, column: expression.column)
    case .arrayUpdate(let base, let index, let value):
        return Expr(
            .arrayUpdate(
                base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                index: substitutingByID(index, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                value: substitutingByID(value, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
            ),
            line: expression.line, column: expression.column
        )
    case .setInsert(let base, let element):
        return Expr(
            .setInsert(
                base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                element: substitutingByID(element, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
            ),
            line: expression.line, column: expression.column
        )
    case .setRemove(let base, let element):
        return Expr(
            .setRemove(
                base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                element: substitutingByID(element, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
            ),
            line: expression.line, column: expression.column
        )
    case .conditional(let condition, let thenExpr, let elseExpr):
        let newCondition = substitutingByID(condition, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
        let newThen = substitutingByID(thenExpr, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
        let newElse = substitutingByID(elseExpr, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
        if newCondition.isIdentical(to: condition),
           newThen.isIdentical(to: thenExpr),
           newElse.isIdentical(to: elseExpr) {
            return copy expression
        }
        return Expr(
            .conditional(
                condition: newCondition, then: newThen,
                else: newElse),
            line: expression.line, column: expression.column
        )
    case .functionCall(let name, let arguments):
        let substitutedArguments = arguments.map {
            CallArgument(
                label: $0.label,
                value: substitutingByID($0.value, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
            )
        }
        // An operator constant substituted through
        // INSTANCE (`Constraint <- LAMBDA s, l : TRUE`,
        // TestGraphs; or `Constraint <- MyConstraint`):
        // the call itself is substituted, not just bare
        // occurrences of the name. A LAMBDA body is read
        // in the scope it was written in, so only its
        // parameters are substituted into it (with its
        // binders alpha-renamed away from the arguments'
        // names); a definition name renames the call.
        if let assignment = assignments.first(
            where: { $0.id == expression.nameID }) {
            switch assignment.value.kind {
            case .lambda(let parameters, let body)
                where parameters.count == arguments.count:
                let argumentNames = substitutedArguments.reduce(
                    into: Set<String>()
                ) { $0.formUnion(freeNamesAppearing(in: $1.value)) }
                var taken = argumentNames
                    .union(namesAppearing(in: body))
                    .union(parameters)
                var counter = 0
                let renamed = alphaRenamingBinders(
                    body, avoiding: argumentNames
                ) { binder in
                    var candidate: String
                    repeat {
                        counter += 1
                        candidate = "\(binder)__opsub\(counter)"
                    } while taken.contains(candidate)
                    taken.insert(candidate)
                    return candidate
                }
                return substituting(
                    renamed,
                    assignments: zip(
                        parameters,
                        substitutedArguments.map(\.value)
                    ).map { name, argument in (name: name, value: argument) })
            case .identifier(let target):
                return Expr(
                    .functionCall(
                        name: target,
                        arguments: substitutedArguments),
                    line: expression.line,
                    column: expression.column)
            default:
                break
            }
        }
        if let renamingIDs,
           renamingIDs.names.contains(expression.nameID) {
            return Expr(
                .functionCall(
                    name: renamingIDs.prefix + name,
                    arguments: substitutedArguments),
                line: expression.line, column: expression.column)
        }
        if zip(substitutedArguments, arguments).allSatisfy({
            $0.value.isIdentical(to: $1.value)
        }) {
            return copy expression
        }
        return Expr(
            .functionCall(
                name: name, arguments: substitutedArguments),
            line: expression.line, column: expression.column,
            nameID: expression.nameID)
    case .identifier:
        if let assignment = assignments.first(
            where: { $0.id == expression.nameID }) {
            return assignment.value
        }
        return copy expression
    case .unary(let unaryOperator, let inner):
        let newInner = substitutingByID(inner, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
        if newInner.isIdentical(to: inner) {
            return copy expression
        }
        return Expr(.unary(unaryOperator, newInner), line: expression.line, column: expression.column)
    case .binary(let binaryOperator, let left, let right):
        // Children that come back identical are
        // unchanged (the bloom prune, a shadowed
        // occurrence): a node with no changed child
        // keeps itself instead of allocating a fresh
        // node per successor (slice 134).
        let newLeft = substitutingByID(left, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
        let newRight = substitutingByID(right, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
        if newLeft.isIdentical(to: left),
           newRight.isIdentical(to: right) {
            return copy expression
        }
        return Expr(
            .binary(binaryOperator, newLeft, newRight),
            line: expression.line, column: expression.column
        )
    case .quantified(let isUniversal, let binders, let body):
        let shadowed = Set(binders.flatMap(\.boundNameIDs))
        return Expr(.quantified(
            isUniversal: isUniversal,
            binders: binders.map {
                $0.withDomain(substitutingByID($0.domain, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom))
            },
            body: {
                let kept = keeping(assignments, valueNameIDs) { !shadowed.contains($0) }
                return substitutingByID(
                    body, assignments: kept.assignments,
                    renamingIDs: renamingIDs,
                    valueNameIDs: kept.valueNameIDs, candidateBloom: candidateBloom)
            }()
        ), line: expression.line, column: expression.column)
    case .setBuilder(let element, let binders, let predicate):
        let shadowed = Set(binders.flatMap(\.boundNameIDs))
        let inner = keeping(assignments, valueNameIDs) { !shadowed.contains($0) }
        return Expr(.setBuilder(
            element: substitutingByID(element, assignments: inner.assignments, renamingIDs: renamingIDs, valueNameIDs: inner.valueNameIDs, candidateBloom: candidateBloom),
            binders: binders.map {
                $0.withDomain(substitutingByID($0.domain, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom))
            },
            predicate: predicate.map { substitutingByID($0, assignments: inner.assignments, renamingIDs: renamingIDs, valueNameIDs: inner.valueNameIDs, candidateBloom: candidateBloom) }
        ), line: expression.line, column: expression.column)
    case .functionConstructor(let binders, let body):
        let shadowed = Set(binders.flatMap(\.boundNameIDs))
        return Expr(.functionConstructor(
            binders: binders.map {
                $0.withDomain(substitutingByID($0.domain, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom))
            },
            body: {
                let kept = keeping(assignments, valueNameIDs) { !shadowed.contains($0) }
                return substitutingByID(
                    body, assignments: kept.assignments,
                    renamingIDs: renamingIDs,
                    valueNameIDs: kept.valueNameIDs, candidateBloom: candidateBloom)
            }()
        ), line: expression.line, column: expression.column)
    case .functionSet(let domain, let codomain):
        return Expr(.functionSet(
            domain: substitutingByID(domain, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
            codomain: substitutingByID(codomain, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
        ), line: expression.line, column: expression.column)
    case .recordSet(let fields):
        return Expr(.recordSet(fields: fields.map {
            TLARecordField(
                name: $0.name,
                domain: substitutingByID($0.domain, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
            )
        }), line: expression.line, column: expression.column)
    case .except(let base, let updates):
        return Expr(.except(
            base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
            updates: updates.map { update in
                TLAExceptUpdate(
                    path: update.path.map { component in
                        switch component {
                        case .key(let key):
                            return .key(substitutingByID(key, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom))
                        case .field:
                            return component
                        }
                    },
                    // `@` is not an assignable name; substitution of
                    // other names inside the value is still right.
                    value: substitutingByID(update.value, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
                )
            }
        ), line: expression.line, column: expression.column)
    case .tlaIndex(let base, let key):
        return Expr(.tlaIndex(
            base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
            key: substitutingByID(key, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
        ), line: expression.line, column: expression.column)
    case .choose(let binder, let body):
        return Expr(.choose(
            binder: binder.withDomain(substitutingByID(binder.domain, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)),
            body: {
                let kept = keeping(assignments, valueNameIDs) { $0 != binder.nameID }
                return substitutingByID(
                    body, assignments: kept.assignments,
                    renamingIDs: renamingIDs,
                    valueNameIDs: kept.valueNameIDs, candidateBloom: candidateBloom)
            }()
        ), line: expression.line, column: expression.column)
    case .letIn(let bindings, let body):
        let shadowed = Set(bindings.map(\.nameID))
        return Expr(.letIn(
            bindings: bindings.map { binding in
                TLALetBinding(
                    name: binding.name,
                    parameters: binding.parameters,
                    value: {
                        let kept = keeping(assignments, valueNameIDs) {
                            !shadowed.contains($0)
                                && !binding.parameterIDs.contains($0)
                        }
                        return substitutingByID(
                            binding.value,
                            assignments: kept.assignments,
                            renamingIDs: renamingIDs,
                            valueNameIDs: kept.valueNameIDs, candidateBloom: candidateBloom)
                    }()
                )
            },
            body: {
                let kept = keeping(assignments, valueNameIDs) { !shadowed.contains($0) }
                return substitutingByID(
                    body, assignments: kept.assignments,
                    renamingIDs: renamingIDs,
                    valueNameIDs: kept.valueNameIDs, candidateBloom: candidateBloom)
            }()
        ), line: expression.line, column: expression.column)
    case .prime(let inner):
        return Expr(.prime(substitutingByID(inner, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)), line: expression.line, column: expression.column)
    case .unchanged(let inner):
        return Expr(
            .unchanged(substitutingByID(inner, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)), line: expression.line, column: expression.column
        )
    case .always(let inner):
        return Expr(.always(substitutingByID(inner, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)), line: expression.line, column: expression.column)
    case .eventually(let inner):
        return Expr(
            .eventually(substitutingByID(inner, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)), line: expression.line, column: expression.column
        )
    case .leadsTo(let left, let right):
        return Expr(.leadsTo(
            substitutingByID(left, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
            substitutingByID(right, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
        ), line: expression.line, column: expression.column)
    case .actionBox(let body, let subscriptExpression, let isAlways):
        return Expr(.actionBox(
            body: substitutingByID(body, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
            subscript: substitutingByID(
                subscriptExpression, assignments: assignments,
                renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
            isAlways: isAlways
        ), line: expression.line, column: expression.column)
    case .actionDiamond(let body, let subscriptExpression):
        return Expr(.actionDiamond(
            body: substitutingByID(body, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
            subscript: substitutingByID(
                subscriptExpression, assignments: assignments,
                renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
        ), line: expression.line, column: expression.column)
    case .fairness(let isStrong, let subscriptExpression, let action):
        return Expr(.fairness(
            isStrong: isStrong,
            subscript: substitutingByID(
                subscriptExpression, assignments: assignments,
                renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
            action: substitutingByID(action, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
        ), line: expression.line, column: expression.column)
    case .trap:
        return copy expression
    case .lambda(let parameters, let body):
        return Expr(.lambda(
            parameters: parameters,
            body: {
                let parameterIDs = Set(parameters.map {
                    NameInterner.id(for: $0)
                })
                let kept = keeping(assignments, valueNameIDs) {
                    !parameterIDs.contains($0)
                }
                return substitutingByID(
                    body, assignments: kept.assignments,
                    renamingIDs: renamingIDs,
                    valueNameIDs: kept.valueNameIDs, candidateBloom: candidateBloom)
            }()
        ), line: expression.line, column: expression.column)
    case .enabled(let inner):
        return Expr(
            .enabled(substitutingByID(inner, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)),
            line: expression.line, column: expression.column
        )
    case .label(let name, let body):
        return Expr(
            .label(
                name: name,
                body: substitutingByID(body, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
            ),
            line: expression.line, column: expression.column
        )
    case .subexpression(let base, let selector):
        return Expr(
            .subexpression(
                base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                selector: selector
            ),
            line: expression.line, column: expression.column
        )
    case .subexpressionApply(let base, let arguments):
        return Expr(
            .subexpressionApply(
                base: substitutingByID(base, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                arguments: arguments.map {
                    substitutingByID($0, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
                }
            ),
            line: expression.line, column: expression.column
        )
    case .actionCompose(let left, let right):
        return Expr(
            .actionCompose(
                left: substitutingByID(left, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom),
                right: substitutingByID(right, assignments: assignments, renamingIDs: renamingIDs, valueNameIDs: valueNameIDs, candidateBloom: candidateBloom)
            ),
            line: expression.line, column: expression.column
        )
    }
}

/// Substitutes parameterless LET bindings into a body. A
/// binding's value may itself read another binding
/// (`LET upMsgs == ...  noSndrs == {m : m \in upMsgs}`), and
/// one substitution pass does not re-substitute inside the
/// subtrees it inserts, so the passes repeat until nothing
/// changes. An acyclic chain of n bindings resolves within
/// n passes; a cyclic value (`LET x == x + 1`) still mentions
/// its name after the cap and fails evaluation as an unknown
/// name, as before.
/// Whether a LET binding's value mentions one of the
/// LET's own binding names (VoteProof's recursive
/// function definition `LET SA[bb \in Ballot] ==
/// ... SA[c] ... IN SA[b]`): substituting such a
/// binding into the body would leave the inner
/// references unbound, so callers keep it as a LET
/// for the evaluator, which registers it as an
/// operator and applies it on demand.
func letBindingIsRecursive(
    _ binding: TLALetBinding, among names: Set<String>
) -> Bool {
    !namesAppearing(in: binding.value)
        .subtracting(binding.parameters)
        .intersection(names).isEmpty
}

func substitutingLetBindings(
    _ body: Expr, bindings: [TLALetBinding]
) -> Expr {
    let assignments = bindings.map {
        (name: $0.name, value: $0.value)
    }
    var result = body
    let bindingBloom = bindings.reduce(into: UInt64(0)) {
        $0 |= Expr.nameBloomBit(for: $1.name)
    }
    for _ in 0...bindings.count {
        // No binding name is read below: substitution
        // is the identity, decided from the summary
        // instead of a structural equality walk over
        // the whole result per pass.
        if result.nameBloom & bindingBloom == 0 { break }
        let next = substituting(result, assignments: assignments)
        if next == result { break }
        result = next
    }
    return result
}

/// Rebuilds an expression with every child replaced, for the
/// shapes without shadowing or special operands.
func rebuildingExpression(
    _ expression: borrowing Expr,
    _ transform: (borrowing Expr) -> Expr
) -> Expr {
    // A child the transform hands back identical is
    // unchanged, and a node whose children are all
    // unchanged keeps itself: the walks that prune by
    // summary (target rewriting, alpha renaming,
    // lowering) return unchanged subtrees, and
    // rebuilding their parents anyway allocated a
    // fresh node per successor (slice 134).
    func changed(_ child: borrowing Expr) -> Expr? {
        let transformed = transform(child)
        return transformed.isIdentical(to: child)
            ? nil : transformed
    }
    func changedList(
        _ children: [Expr]
    ) -> [Expr]? {
        var anyChanged = false
        let mapped = children.map { child in
            let transformed = transform(child)
            if !transformed.isIdentical(to: child) {
                anyChanged = true
            }
            return transformed
        }
        return anyChanged ? mapped : nil
    }
    func changedArguments(
        _ arguments: [CallArgument]
    ) -> [CallArgument]? {
        var anyChanged = false
        let mapped = arguments.map { argument in
            let transformed = transform(argument.value)
            if !transformed.isIdentical(to: argument.value) {
                anyChanged = true
            }
            return CallArgument(
                label: argument.label, value: transformed)
        }
        return anyChanged ? mapped : nil
    }
    let line = expression.line
    let column = expression.column
    switch expression.kind {
    case .literal, .identifier, .memberAccess, .nilLiteral, .trap:
        return copy expression
    case .unary(let unaryOperator, let inner):
        guard let inner = changed(inner) else {
            return copy expression
        }
        return Expr(.unary(unaryOperator, inner), line: line, column: column)
    case .binary(let binaryOperator, let left, let right):
        let newLeft = changed(left)
        let newRight = changed(right)
        guard newLeft != nil || newRight != nil else {
            return copy expression
        }
        return Expr(
            .binary(
                binaryOperator, newLeft ?? left,
                newRight ?? right),
            line: line, column: column
        )
    case .dictionaryLiteral(let entries):
        var anyChanged = false
        let mapped = entries.map { entry in
            let key = changed(entry.key)
            let value = changed(entry.value)
            if key != nil || value != nil {
                anyChanged = true
            }
            return DictionaryLiteralEntry(
                key: key ?? entry.key,
                value: value ?? entry.value)
        }
        guard anyChanged else { return copy expression }
        return Expr(
            .dictionaryLiteral(mapped), line: line, column: column)
    case .index(let base, let key):
        let newBase = changed(base)
        let newKey = changed(key)
        guard newBase != nil || newKey != nil else {
            return copy expression
        }
        return Expr(
            .index(base: newBase ?? base, key: newKey ?? key),
            line: line, column: column
        )
    case .dictionaryUpdate(let base, let key, let value):
        let newBase = changed(base)
        let newKey = changed(key)
        let newValue = changed(value)
        guard newBase != nil || newKey != nil
            || newValue != nil else {
            return copy expression
        }
        return Expr(.dictionaryUpdate(
            base: newBase ?? base, key: newKey ?? key,
            value: newValue ?? value
        ), line: line, column: column)
    case .coalesce(let left, let right):
        let newLeft = changed(left)
        let newRight = changed(right)
        guard newLeft != nil || newRight != nil else {
            return copy expression
        }
        return Expr(
            .coalesce(newLeft ?? left, newRight ?? right),
            line: line, column: column
        )
    case .unwrap(let inner):
        guard let inner = changed(inner) else {
            return copy expression
        }
        return Expr(.unwrap(inner), line: line, column: column)
    case .arrayLiteral(let elements):
        guard let elements = changedList(elements) else {
            return copy expression
        }
        return Expr(.arrayLiteral(elements), line: line, column: column)
    case .setLiteral(let elements):
        guard let elements = changedList(elements) else {
            return copy expression
        }
        return Expr(.setLiteral(elements), line: line, column: column)
    case .tupleLiteral(let elements):
        guard let elements = changedArguments(elements) else {
            return copy expression
        }
        return Expr(.tupleLiteral(elements), line: line, column: column)
    case .member(let base, let name):
        guard let base = changed(base) else {
            return copy expression
        }
        return Expr(
            .member(base: base, name: name), line: line, column: column
        )
    case .call(let base, let method, let arguments):
        let newBase = changed(base)
        let newArguments = changedList(arguments)
        guard newBase != nil || newArguments != nil else {
            return copy expression
        }
        return Expr(.call(
            base: newBase ?? base, method: method,
            arguments: newArguments ?? arguments
        ), line: line, column: column)
    case .allSatisfy(let base, let predicate):
        let newBase = changed(base)
        let newPredicate = changed(predicate)
        guard newBase != nil || newPredicate != nil else {
            return copy expression
        }
        return Expr(.allSatisfy(
            base: newBase ?? base,
            predicate: newPredicate ?? predicate
        ), line: line, column: column)
    case .append(let base, let element):
        let newBase = changed(base)
        let newElement = changed(element)
        guard newBase != nil || newElement != nil else {
            return copy expression
        }
        return Expr(
            .append(
                base: newBase ?? base,
                element: newElement ?? element),
            line: line, column: column
        )
    case .tail(let base):
        guard let base = changed(base) else {
            return copy expression
        }
        return Expr(.tail(base: base), line: line, column: column)
    case .arrayUpdate(let base, let index, let value):
        let newBase = changed(base)
        let newIndex = changed(index)
        let newValue = changed(value)
        guard newBase != nil || newIndex != nil
            || newValue != nil else {
            return copy expression
        }
        return Expr(.arrayUpdate(
            base: newBase ?? base, index: newIndex ?? index,
            value: newValue ?? value
        ), line: line, column: column)
    case .setInsert(let base, let element):
        let newBase = changed(base)
        let newElement = changed(element)
        guard newBase != nil || newElement != nil else {
            return copy expression
        }
        return Expr(
            .setInsert(
                base: newBase ?? base,
                element: newElement ?? element),
            line: line, column: column
        )
    case .setRemove(let base, let element):
        let newBase = changed(base)
        let newElement = changed(element)
        guard newBase != nil || newElement != nil else {
            return copy expression
        }
        return Expr(
            .setRemove(
                base: newBase ?? base,
                element: newElement ?? element),
            line: line, column: column
        )
    case .conditional(let condition, let thenExpr, let elseExpr):
        let newCondition = changed(condition)
        let newThen = changed(thenExpr)
        let newElse = changed(elseExpr)
        guard newCondition != nil || newThen != nil
            || newElse != nil else {
            return copy expression
        }
        return Expr(.conditional(
            condition: newCondition ?? condition,
            then: newThen ?? thenExpr,
            else: newElse ?? elseExpr
        ), line: line, column: column)
    case .functionCall(let name, let arguments):
        guard let arguments = changedArguments(arguments)
        else {
            return copy expression
        }
        return Expr(.functionCall(
            name: name, arguments: arguments
        ), line: line, column: column,
            nameID: expression.nameID)
    case .functionSet(let domain, let codomain):
        let newDomain = changed(domain)
        let newCodomain = changed(codomain)
        guard newDomain != nil || newCodomain != nil else {
            return copy expression
        }
        return Expr(.functionSet(
            domain: newDomain ?? domain,
            codomain: newCodomain ?? codomain
        ), line: line, column: column)
    case .recordSet(let fields):
        var anyChanged = false
        let mapped = fields.map { field in
            let domain = changed(field.domain)
            if domain != nil { anyChanged = true }
            return TLARecordField(
                name: field.name,
                domain: domain ?? field.domain)
        }
        guard anyChanged else { return copy expression }
        return Expr(
            .recordSet(fields: mapped), line: line, column: column)
    case .except(let base, let updates):
        let newBase = changed(base)
        var anyChanged = newBase != nil
        let mapped = updates.map { update in
            let path = update.path.map { component in
                switch component {
                case .key(let key):
                    if let key = changed(key) {
                        anyChanged = true
                        return TLAExceptUpdate.Component.key(key)
                    }
                    return component
                case .field:
                    return component
                }
            }
            let value = changed(update.value)
            if value != nil { anyChanged = true }
            return TLAExceptUpdate(
                path: path, value: value ?? update.value)
        }
        guard anyChanged else { return copy expression }
        return Expr(.except(
            base: newBase ?? base, updates: mapped
        ), line: line, column: column)
    case .tlaIndex(let base, let key):
        let newBase = changed(base)
        let newKey = changed(key)
        guard newBase != nil || newKey != nil else {
            return copy expression
        }
        return Expr(
            .tlaIndex(
                base: newBase ?? base, key: newKey ?? key),
            line: line, column: column
        )
    case .prime(let inner):
        guard let inner = changed(inner) else {
            return copy expression
        }
        return Expr(.prime(inner), line: line, column: column)
    case .unchanged(let inner):
        guard let inner = changed(inner) else {
            return copy expression
        }
        return Expr(.unchanged(inner), line: line, column: column)
    case .always(let inner):
        guard let inner = changed(inner) else {
            return copy expression
        }
        return Expr(.always(inner), line: line, column: column)
    case .eventually(let inner):
        guard let inner = changed(inner) else {
            return copy expression
        }
        return Expr(.eventually(inner), line: line, column: column)
    case .leadsTo(let left, let right):
        let newLeft = changed(left)
        let newRight = changed(right)
        guard newLeft != nil || newRight != nil else {
            return copy expression
        }
        return Expr(
            .leadsTo(newLeft ?? left, newRight ?? right),
            line: line, column: column
        )
    case .enabled(let inner):
        guard let inner = changed(inner) else {
            return copy expression
        }
        return Expr(.enabled(inner), line: line, column: column)
    case .enumCase(let typeName, let caseName, let arguments):
        guard let arguments = changedArguments(arguments)
        else {
            return copy expression
        }
        return Expr(.enumCase(
            typeName: typeName, caseName: caseName,
            arguments: arguments), line: line, column: column)
    case .enumPayload(let base, let caseName, let index):
        guard let base = changed(base) else {
            return copy expression
        }
        return Expr(.enumPayload(
            base: base, caseName: caseName,
            index: index), line: line, column: column)
    case .enumCaseMatch(let subject, let typeName, let caseName):
        guard let subject = changed(subject) else {
            return copy expression
        }
        return Expr(.enumCaseMatch(
            subject: subject, typeName: typeName,
            caseName: caseName), line: line, column: column)
    case .subexpressionApply(let base, let arguments):
        let newBase = changed(base)
        let newArguments = changedList(arguments)
        guard newBase != nil || newArguments != nil else {
            return copy expression
        }
        return Expr(.subexpressionApply(
            base: newBase ?? base,
            arguments: newArguments ?? arguments
        ), line: line, column: column)
    case .actionCompose(let left, let right):
        let newLeft = changed(left)
        let newRight = changed(right)
        guard newLeft != nil || newRight != nil else {
            return copy expression
        }
        return Expr(.actionCompose(
            left: newLeft ?? left, right: newRight ?? right
        ), line: line, column: column)
    case .quantified, .setBuilder, .functionConstructor, .choose,
         .letIn, .lambda, .actionBox, .actionDiamond, .fairness,
         .label, .subexpression:
        // Handled by the caller, which knows the shadowing.
        return copy expression
    }
}

/// Every name an expression mentions or binds: identifiers,
/// call names, binder names, LET names, lambda parameters.
func namesAppearing(in expression: borrowing Expr) -> Set<String> {
    // Accumulate into one set: the recursive formUnion form
    // copied the set at every node, which dominated
    // substitution-heavy successor generation
    // (SlidingPuzzles' LET expansion per state).
    var names: Set<String> = []
    collectAppearingNames(in: expression, into: &names)
    return names
}

/// The names an expression reads from its enclosing
/// scope: identifiers, call names, and member-access
/// bases that no binder, LET binding, lambda parameter,
/// or `$0` inside the expression binds. Capture
/// avoidance only needs these: a name bound inside a
/// substituted value cannot be captured by a binder in
/// the target, but `namesAppearing` counted it, so
/// substituting YoYo's LET `downMsgs == {msg \in
/// mailbox[n] : ...}` renamed every `msg` binder in
/// the body (and rebuilt it) per successor
/// (slice 127).
func freeNamesAppearing(in expression: borrowing Expr) -> Set<String> {
    var names: Set<String> = []
    var bound: [String] = []
    collectFreeNames(in: expression, bound: &bound, into: &names)
    return names
}

/// `freeNamesAppearing` by interned id: substitution's
/// capture check compares these against binder ids at
/// every binder node, and hashing the names into a
/// string set per assignment value showed in the
/// YoYoAllGraphs profile (slice 133). Identifier and
/// call expressions and binders carry their ids, so
/// only member-access bases and lambda parameters
/// intern here.
func freeNameIDsAppearing(
    in expression: borrowing Expr
) -> Set<Int> {
    var ids: Set<Int> = []
    var bound: [Int] = []
    collectFreeNameIDs(in: expression, bound: &bound, into: &ids)
    return ids
}

private func collectFreeNameIDs(
    in expression: borrowing Expr, bound: inout [Int],
    into ids: inout Set<Int>
) {
    switch expression.kind {
    case .identifier, .functionCall:
        if !bound.contains(expression.nameID) {
            ids.insert(expression.nameID)
        }
    case .memberAccess(let typeName, _):
        if let typeName {
            let id = NameInterner.id(for: typeName)
            if !bound.contains(id) { ids.insert(id) }
        }
        return
    case .quantified(_, let binders, let body),
         .functionConstructor(let binders, let body):
        var pushed = 0
        for binder in binders {
            collectFreeNameIDs(
                in: binder.domain, bound: &bound, into: &ids)
            bound.append(contentsOf: binder.boundNameIDs)
            pushed += binder.boundNameIDs.count
        }
        collectFreeNameIDs(in: body, bound: &bound, into: &ids)
        bound.removeLast(pushed)
        return
    case .setBuilder(let element, let binders, let predicate):
        var pushed = 0
        for binder in binders {
            collectFreeNameIDs(
                in: binder.domain, bound: &bound, into: &ids)
            bound.append(contentsOf: binder.boundNameIDs)
            pushed += binder.boundNameIDs.count
        }
        collectFreeNameIDs(
            in: element, bound: &bound, into: &ids)
        if let predicate {
            collectFreeNameIDs(
                in: predicate, bound: &bound, into: &ids)
        }
        bound.removeLast(pushed)
        return
    case .choose(let binder, let body):
        collectFreeNameIDs(
            in: binder.domain, bound: &bound, into: &ids)
        bound.append(contentsOf: binder.boundNameIDs)
        collectFreeNameIDs(in: body, bound: &bound, into: &ids)
        bound.removeLast(binder.boundNameIDs.count)
        return
    case .letIn(let bindings, let body):
        for binding in bindings { bound.append(binding.nameID) }
        for binding in bindings {
            bound.append(contentsOf: binding.parameterIDs)
            collectFreeNameIDs(
                in: binding.value, bound: &bound, into: &ids)
            bound.removeLast(binding.parameterIDs.count)
        }
        collectFreeNameIDs(in: body, bound: &bound, into: &ids)
        bound.removeLast(bindings.count)
        return
    case .lambda(let parameters, let body):
        bound.append(contentsOf: parameters.map {
            NameInterner.id(for: $0)
        })
        collectFreeNameIDs(in: body, bound: &bound, into: &ids)
        bound.removeLast(parameters.count)
        return
    case .allSatisfy(let base, let predicate):
        collectFreeNameIDs(in: base, bound: &bound, into: &ids)
        bound.append(dollarZeroNameID)
        collectFreeNameIDs(
            in: predicate, bound: &bound, into: &ids)
        bound.removeLast()
        return
    default:
        break
    }
    forEachExpressionChild(of: expression) { child in
        collectFreeNameIDs(in: child, bound: &bound, into: &ids)
        return true
    }
}

// `bound` is a stack, not a set union per binder: this
// scan runs per successor, and copying a name set at
// every binder node cost more than the renames it
// saved on models without the YoYo shape (slice 127).
private func collectFreeNames(
    in expression: borrowing Expr, bound: inout [String],
    into names: inout Set<String>
) {
    switch expression.kind {
    case .identifier(let name), .functionCall(let name, _):
        if !bound.contains(name) { names.insert(name) }
    case .memberAccess(let typeName, _):
        if let typeName, !bound.contains(typeName) {
            names.insert(typeName)
        }
        return
    case .quantified(_, let binders, let body),
         .functionConstructor(let binders, let body):
        // Binder lists are sequential: a later domain
        // may read an earlier binder.
        var pushed = 0
        for binder in binders {
            collectFreeNames(
                in: binder.domain, bound: &bound, into: &names)
            bound.append(contentsOf: binder.boundNames)
            pushed += binder.boundNames.count
        }
        collectFreeNames(in: body, bound: &bound, into: &names)
        bound.removeLast(pushed)
        return
    case .setBuilder(let element, let binders, let predicate):
        var pushed = 0
        for binder in binders {
            collectFreeNames(
                in: binder.domain, bound: &bound, into: &names)
            bound.append(contentsOf: binder.boundNames)
            pushed += binder.boundNames.count
        }
        collectFreeNames(
            in: element, bound: &bound, into: &names)
        if let predicate {
            collectFreeNames(
                in: predicate, bound: &bound, into: &names)
        }
        bound.removeLast(pushed)
        return
    case .choose(let binder, let body):
        collectFreeNames(
            in: binder.domain, bound: &bound, into: &names)
        bound.append(contentsOf: binder.boundNames)
        collectFreeNames(in: body, bound: &bound, into: &names)
        bound.removeLast(binder.boundNames.count)
        return
    case .letIn(let bindings, let body):
        for binding in bindings { bound.append(binding.name) }
        for binding in bindings {
            bound.append(contentsOf: binding.parameters)
            collectFreeNames(
                in: binding.value, bound: &bound, into: &names)
            bound.removeLast(binding.parameters.count)
        }
        collectFreeNames(in: body, bound: &bound, into: &names)
        bound.removeLast(bindings.count)
        return
    case .lambda(let parameters, let body):
        bound.append(contentsOf: parameters)
        collectFreeNames(in: body, bound: &bound, into: &names)
        bound.removeLast(parameters.count)
        return
    case .allSatisfy(let base, let predicate):
        collectFreeNames(in: base, bound: &bound, into: &names)
        bound.append("$0")
        collectFreeNames(
            in: predicate, bound: &bound, into: &names)
        bound.removeLast()
        return
    default:
        break
    }
    forEachExpressionChild(of: expression) { child in
        collectFreeNames(in: child, bound: &bound, into: &names)
        return true
    }
}

private func collectAppearingNames(
    in expression: borrowing Expr, into names: inout Set<String>
) {
    switch expression.kind {
    case .identifier(let name), .functionCall(let name, _):
        names.insert(name)
    case .memberAccess(let typeName, _):
        // `local.0` / `local.ready`: the base is a name
        // substitution can replace (see substituting's
        // memberAccess case), so it counts as appearing.
        if let typeName { names.insert(typeName) }
    case .quantified(_, let binders, _),
         .functionConstructor(let binders, _),
         .setBuilder(_, let binders, _):
        for binder in binders {
            for name in binder.boundNames { names.insert(name) }
        }
    case .choose(let binder, _):
        for name in binder.boundNames { names.insert(name) }
    case .letIn(let bindings, _):
        for binding in bindings {
            names.insert(binding.name)
            for parameter in binding.parameters {
                names.insert(parameter)
            }
        }
    case .lambda(let parameters, _):
        for parameter in parameters { names.insert(parameter) }
    default:
        break
    }
    forEachExpressionChild(of: expression) { child in
        collectAppearingNames(in: child, into: &names)
        return true
    }
}

/// Whether an expression mentions any of `names` in the
/// `namesAppearing` sense, stopping at the first hit:
/// substitution's capture check asks this at every binder
/// node, and building the full name set of every assignment
/// value there was the SlidingPuzzles profile's largest
/// routine.
func expressionMentionsAny(
    of names: borrowing Set<String>, in expression: borrowing Expr
) -> Bool {
    switch expression.kind {
    case .identifier(let name), .functionCall(let name, _):
        if names.contains(name) { return true }
    case .memberAccess(let typeName, _):
        if let typeName, names.contains(typeName) { return true }
    case .quantified(_, let binders, _),
         .functionConstructor(let binders, _),
         .setBuilder(_, let binders, _):
        if binders.contains(where: {
            $0.boundNames.contains(where: names.contains)
        }) { return true }
    case .choose(let binder, _):
        if binder.boundNames.contains(where: names.contains) {
            return true
        }
    case .letIn(let bindings, _):
        if bindings.contains(where: {
            names.contains($0.name)
                || $0.parameters.contains(where: names.contains)
        }) { return true }
    case .lambda(let parameters, _):
        if parameters.contains(where: names.contains) {
            return true
        }
    default:
        break
    }
    var mentioned = false
    forEachExpressionChild(of: expression) { child in
        mentioned = expressionMentionsAny(of: names, in: child)
        return !mentioned
    }
    return mentioned
}

/// Alpha-renames binders whose name is in `avoiding`, so a
/// substitution whose values mention those names can be
/// inserted without capture or a rebinding clash. Occurrence
/// renaming goes through `substituting`, which respects inner
/// shadowing. Binder lists are sequential: a later domain may
/// read an earlier binder.
func alphaRenamingBinders(
    _ expression: borrowing Expr, avoiding: Set<String>,
    freshName: (String) -> String
) -> Expr {
    func renames(for names: [String]) -> [(String, String)] {
        names.filter { avoiding.contains($0) }
            .map { ($0, freshName($0)) }
    }
    func occurrences(
        _ expr: borrowing Expr, _ renames: [(String, String)]
    ) -> Expr {
        guard !renames.isEmpty else { return copy expr }
        return substituting(
            expr,
            assignments: renames.map {
                (name: $0.0,
                 value: Expr(.identifier($0.1), line: expr.line))
            })
    }
    func renamedBinders(
        _ binders: [TLABinder]
    ) -> (binders: [TLABinder], renames: [(String, String)]) {
        var earlier: [(String, String)] = []
        var result: [TLABinder] = []
        for binder in binders {
            let domain = rename(occurrences(binder.domain, earlier))
            let own = renames(for: binder.boundNames)
            earlier += own
            let lookup = Dictionary(uniqueKeysWithValues: own)
            var copy = TLABinder(
                name: lookup[binder.name] ?? binder.name,
                domain: domain)
            copy.tupleNames = binder.tupleNames?.map {
                lookup[$0] ?? $0
            }
            result.append(copy)
        }
        return (result, earlier)
    }
    func rename(_ expr: borrowing Expr) -> Expr {
        // A subtree with no binder has nothing to
        // rename: free occurrences are renamed by the
        // `occurrences` substitution under the binder
        // that binds them, not here. Rebuilding such
        // subtrees per successor was part of the
        // remaining-timeout profiles (slice 127).
        guard expr.containsBinder else { return copy expr }
        let line = expr.line
        let column = expr.column
        switch expr.kind {
        case .quantified(let isUniversal, let binders, let body):
            let (newBinders, all) = renamedBinders(binders)
            return Expr(.quantified(
                isUniversal: isUniversal, binders: newBinders,
                body: rename(occurrences(body, all))),
                line: line, column: column)
        case .functionConstructor(let binders, let body):
            let (newBinders, all) = renamedBinders(binders)
            return Expr(.functionConstructor(
                binders: newBinders,
                body: rename(occurrences(body, all))),
                line: line, column: column)
        case .setBuilder(let element, let binders, let predicate):
            let (newBinders, all) = renamedBinders(binders)
            return Expr(.setBuilder(
                element: rename(occurrences(element, all)),
                binders: newBinders,
                predicate: predicate.map {
                    rename(occurrences($0, all))
                }),
                line: line, column: column)
        case .choose(let binder, let body):
            let (newBinders, all) = renamedBinders([binder])
            return Expr(.choose(
                binder: newBinders[0],
                body: rename(occurrences(body, all))),
                line: line, column: column)
        case .letIn(let bindings, let body):
            let all = renames(for: bindings.map(\.name))
            let lookup = Dictionary(uniqueKeysWithValues: all)
            let newBindings = bindings.map { binding -> TLALetBinding in
                let parameterRenames = renames(for: binding.parameters)
                let parameterLookup = Dictionary(
                    uniqueKeysWithValues: parameterRenames)
                var value = occurrences(binding.value, all)
                value = occurrences(value, parameterRenames)
                var copy = TLALetBinding(
                    name: lookup[binding.name] ?? binding.name,
                    parameters: binding.parameters.map {
                        parameterLookup[$0] ?? $0
                    },
                    value: rename(value))
                copy.operatorParameters = binding.operatorParameters
                return copy
            }
            return Expr(.letIn(
                bindings: newBindings,
                body: rename(occurrences(body, all))),
                line: line, column: column)
        case .lambda(let parameters, let body):
            let all = renames(for: parameters)
            let lookup = Dictionary(uniqueKeysWithValues: all)
            return Expr(.lambda(
                parameters: parameters.map { lookup[$0] ?? $0 },
                body: rename(occurrences(body, all))),
                line: line, column: column)
        case .actionBox(let body, let subscriptExpression, let isAlways):
            return Expr(.actionBox(
                body: rename(body),
                subscript: rename(subscriptExpression),
                isAlways: isAlways), line: line, column: column)
        case .actionDiamond(let body, let subscriptExpression):
            return Expr(.actionDiamond(
                body: rename(body),
                subscript: rename(subscriptExpression)),
                line: line, column: column)
        case .fairness(let isStrong, let subscriptExpression, let action):
            return Expr(.fairness(
                isStrong: isStrong,
                subscript: rename(subscriptExpression),
                action: rename(action)), line: line, column: column)
        case .label(let name, let body):
            return Expr(.label(name: name, body: rename(body)),
                        line: line, column: column)
        case .subexpression(let base, let selector):
            return Expr(.subexpression(
                base: rename(base), selector: selector),
                line: line, column: column)
        case .subexpressionApply(let base, let arguments):
            return Expr(.subexpressionApply(
                base: rename(base),
                arguments: arguments.map(rename)),
                line: line, column: column)
        case .actionCompose(let left, let right):
            return Expr(.actionCompose(
                left: rename(left), right: rename(right)),
                line: line, column: column)
        default:
            return rebuildingExpression(expr) { rename($0) }
        }
    }
    return rename(expression)
}

func negated(_ expression: Expr) -> Expr {
    if case .unary(.not, let inner) = expression.kind {
        return inner
    }
    if case .literal(.bool(let value)) = expression.kind {
        return Expr(.literal(.bool(!value)), line: expression.line, column: expression.column)
    }
    return Expr(.unary(.not, expression), line: expression.line, column: expression.column)
}

func valueType(of value: Value, enums: [String: EnumDecl] = [:]) -> ValueType {
    switch value {
    case .int: return .int
    case .bool: return .bool
    case .string: return .string
    case .enumeration(let typeName, let caseName, _):
        if let decl = enums[typeName],
           let resolved = try? enumValueType(decl, enums: enums) {
            return resolved
        }
        return .enumeration(
            name: typeName, cases: [EnumCaseType(name: caseName)])
    case .dictionary(let entries):
        guard let first = entries.first else {
            return .dictionary(key: .string, value: .int, keys: [])
        }
        let keyType = valueType(of: first.key, enums: enums)
        return .dictionary(
            key: keyType,
            value: valueType(of: first.value, enums: enums),
            keys: canonicalKeys(entries.map(\.key), keyType: keyType)
        )
    case .optional(let wrapped):
        return .optional(wrapped.map { valueType(of: $0, enums: enums) } ?? .int)
    case .array(let elements):
        return .array(element: elements.first.map { valueType(of: $0, enums: enums) } ?? .int)
    case .set(let elements):
        return .set(element: elements.first.map { valueType(of: $0, enums: enums) } ?? .int)
    case .modelValue:
        // A TLA+ model value has no Swift type; .string is a dummy
        // that only the TLA+ frontend's dummy types ever see.
        return .string
    case .infiniteSet:
        // Likewise no Swift type; a set of ints is the dummy.
        return .set(element: .int)
    }
}

/// The key domain of a dictionary type in canonical order: enum cases in
/// declaration order, String keys sorted. Two dictionary types with the
/// same domain then compare equal however the literal was written.
func canonicalKeys(_ keys: [Value], keyType: ValueType) -> [Value] {
    if case .enumeration(_, let cases) = keyType {
        return keys.sorted { left, right in
            let leftIndex = cases.firstIndex {
                $0.name == (caseName(of: left) ?? "")
            } ?? cases.count
            let rightIndex = cases.firstIndex {
                $0.name == (caseName(of: right) ?? "")
            } ?? cases.count
            return leftIndex < rightIndex
        }
    }
    return keys.sorted { $0.description < $1.description }
}

private func caseName(of value: Value) -> String? {
    if case .enumeration(_, let caseName, _) = value { return caseName }
    return nil
}

/// Whether a value of `actual` type may be assigned where `expected` is
/// declared: exact match, optional promotion (`pending = 3`), and
/// dictionary key domains must match exactly.
func assignmentCompatible(expected: ValueType, actual: ValueType) -> Bool {
    if expected == actual { return true }
    if case .optional(let wrapped) = expected {
        return assignmentCompatible(expected: wrapped, actual: actual)
    }
    if case .array(let expectedElement) = expected,
       case .array(let actualElement) = actual {
        return assignmentCompatible(expected: expectedElement, actual: actualElement)
    }
    if case .set(let expectedElement) = expected,
       case .set(let actualElement) = actual {
        return assignmentCompatible(expected: expectedElement, actual: actualElement)
    }
    if case .record(let expectedFields) = expected,
       case .record(let actualFields) = actual {
        // Tuple labels do not take part in identity: a
        // labelled tuple assigns to an unlabelled one of the
        // same element types, and the other way round.
        return expectedFields.count == actualFields.count
            && zip(expectedFields, actualFields).allSatisfy {
                $0.name == $1.name
                    && assignmentCompatible(
                        expected: $0.type ?? .int,
                        actual: $1.type ?? .int)
            }
    }
    if case .dictionary(let expectedKey, let expectedValue, _) = expected,
       case .dictionary(let actualKey, let actualValue, _) = actual {
        return expectedKey == actualKey
            && assignmentCompatible(
                expected: expectedValue, actual: actualValue)
    }
    return false
}

/// Whether two types may be compared with `==`: assignment compatibility
/// either way, plus dictionaries with the same key/value types but
/// different key domains (comparing against a partial literal).
func equalityCompatible(_ left: ValueType, _ right: ValueType) -> Bool {
    if assignmentCompatible(expected: left, actual: right)
        || assignmentCompatible(expected: right, actual: left) {
        return true
    }
    if case .dictionary(let leftKey, let leftValue, _) = left,
       case .dictionary(let rightKey, let rightValue, _) = right {
        return leftKey == rightKey && equalityCompatible(leftValue, rightValue)
    }
    if case .array(let leftElement) = left, case .array(let rightElement) = right {
        return equalityCompatible(leftElement, rightElement)
    }
    if case .set(let leftElement) = left, case .set(let rightElement) = right {
        return equalityCompatible(leftElement, rightElement)
    }
    // An array literal compares against a set variable: Swift spells
    // set literals as array literals, so `[.a, .b] == seen` is a set
    // comparison. Analysis rewrites the literal where it can; this
    // covers the cases where the expected type was not yet known.
    if case .set(let leftElement) = left, case .array(let rightElement) = right {
        return equalityCompatible(leftElement, rightElement)
    }
    if case .array(let leftElement) = left, case .set(let rightElement) = right {
        return equalityCompatible(leftElement, rightElement)
    }
    return false
}

/// The declared type of a constant/variable: the annotation reconciled
/// with the initial value. A String-keyed dictionary's key domain comes
/// from its initial keys; an enum-keyed one must initialise every case.
func reconciledType(
    name: String,
    annotation: ValueType?,
    inferred: ValueType?,
    value: Value,
    line: Int,
    enums: [String: EnumDecl]
) throws(TLAError) -> ValueType {
    guard let annotation else {
        if let inferred { return inferred }
        throw TLAError.semantic(
            line: line,
            message: "cannot infer the type of '\(name)'; add a type annotation"
        )
    }
    if case .dictionary(let keyType, let dictValueType, let keys) = annotation {
        guard case .dictionary(let entries) = value else {
            throw TLAError.semantic(
                line: line,
                message: "'\(name)' is annotated \(annotation.swiftName) "
                    + "but its value is \(valueType(of: value, enums: enums).swiftName)"
            )
        }
        var seen: Set<Value> = []
        for entry in entries where !seen.insert(entry.key).inserted {
            throw TLAError.semantic(
                line: line,
                message: "dictionary '\(name)' has duplicate key \(entry.key)"
            )
        }
        if case .enumeration = keyType {
            let missing = keys.filter { !seen.contains($0) }
            if !missing.isEmpty {
                throw TLAError.semantic(
                    line: line,
                    message: "dictionary '\(name)' must initialise every \(keyType.swiftName) case; "
                        + "missing \(missing.map { "\($0)" }.joined(separator: ", "))"
                )
            }
            if let inferred, case .dictionary(_, let inferredValue, _) = inferred,
               !assignmentCompatible(expected: dictValueType, actual: inferredValue) {
                throw TLAError.semantic(
                    line: line,
                    message: "'\(name)' is annotated \(annotation.swiftName) "
                        + "but its values are \(inferredValue.swiftName)"
                )
            }
            let extra = entries.map(\.key).filter { !keys.contains($0) }
            if !extra.isEmpty {
                throw TLAError.semantic(
                    line: line,
                    message: "dictionary '\(name)' has keys outside \(keyType.swiftName): "
                        + extra.map { "\($0)" }.joined(separator: ", ")
                )
            }
            return annotation
        }
        // String keys: the initial keys are the domain.
        if let inferred, case .dictionary(_, let inferredValue, _) = inferred,
           !assignmentCompatible(expected: dictValueType, actual: inferredValue) {
            throw TLAError.semantic(
                line: line,
                message: "'\(name)' is annotated \(annotation.swiftName) "
                    + "but its values are \(inferredValue.swiftName)"
            )
        }
        return .dictionary(
            key: keyType, value: dictValueType,
            keys: canonicalKeys(entries.map(\.key), keyType: keyType)
        )
    }
    if case .optional(nil) = value, !isOptional(annotation) {
        throw TLAError.semantic(
            line: line,
            message: "'\(name)' is annotated \(annotation.swiftName) but its value is nil"
        )
    }
    if let inferred, !assignmentCompatible(expected: annotation, actual: inferred) {
        throw TLAError.semantic(
            line: line,
            message: "'\(name)' is annotated \(annotation.swiftName) "
                + "but its value is \(inferred.swiftName)"
        )
    }
    return annotation
}

/// Resolves a written type annotation. A String-keyed dictionary's key
/// domain is filled in from its initial value (see `reconciledType`).
func resolveAnnotation(
    _ annotation: TypeAnnotation,
    line: Int,
    enums: [String: EnumDecl],
    visiting: Set<String> = []
) throws(TLAError) -> ValueType {
    switch annotation {
    case .tuple(let fields):
        // A tuple is a record of arg1, arg2, ... fields;
        // labels ride along as access spelling only.
        guard !fields.isEmpty else {
            throw TLAError.semantic(
                line: line,
                message: "the empty tuple type '()' is Void; "
                    + "a tuple state variable needs at least "
                    + "one element")
        }
        var labels: Set<String> = []
        var recordFields: [RecordFieldType] = []
        for (index, field) in fields.enumerated() {
            if let label = field.label,
               !labels.insert(label).inserted {
                throw TLAError.semantic(
                    line: field.line,
                    message: "tuple label '\(label)' is used twice")
            }
            let fieldType = try resolveAnnotation(
                field.annotation, line: field.line,
                enums: enums, visiting: visiting)
            if case .dictionary = fieldType {
                throw TLAError.semantic(
                    line: field.line,
                    message: "a tuple element cannot be a "
                        + "dictionary yet; hold it as its own "
                        + "state variable")
            }
            if case .record = fieldType, !fieldType.isTuple {
                throw TLAError.semantic(
                    line: field.line,
                    message: "a tuple element cannot be a "
                        + "record view")
            }
            recordFields.append(RecordFieldType(
                name: "arg\(index + 1)", type: fieldType,
                label: field.label))
        }
        return .record(fields: recordFields)
    case .named(let name):
        return try resolveType(named: name, line: line, enums: enums, visiting: visiting)
    case .optional(let wrapped):
        let wrappedType = try resolveAnnotation(wrapped, line: line, enums: enums, visiting: visiting)
        switch wrappedType {
        case .optional:
            throw TLAError.semantic(
                line: line, message: "nested optionals are not supported yet"
            )
        case .dictionary:
            throw TLAError.semantic(
                line: line, message: "optional dictionaries are not supported yet"
            )
        case .record:
            // An optional tuple is Null or the record.
            if wrappedType.isTuple { return .optional(wrappedType) }
            throw TLAError.semantic(
                line: line, message: "optional dictionaries are not supported yet"
            )
        case .array, .set:
            throw TLAError.semantic(
                line: line, message: "optional collections are not supported yet"
            )
        case .int, .bool, .string, .enumeration:
            return .optional(wrappedType)
        }
    case .array(let element), .set(let element):
        let elementType = try resolveAnnotation(element, line: line, enums: enums, visiting: visiting)
        switch elementType {
        case .dictionary, .array, .set:
            throw TLAError.semantic(
                line: line,
                message: "nested collections are not supported yet; "
                    + "elements must be Int, Bool, String, an enum, an optional of those, or a tuple of those"
            )
        case .record:
            if !elementType.isTuple {
                throw TLAError.semantic(
                    line: line,
                    message: "nested collections are not supported yet; "
                        + "elements must be Int, Bool, String, an enum, an optional of those, or a tuple of those")
            }
        case .int, .bool, .string, .enumeration, .optional:
            break
        }
        if case .array = annotation {
            return .array(element: elementType)
        }
        return .set(element: elementType)
    case .dictionary(let key, let value):
        let keyType = try resolveAnnotation(key, line: line, enums: enums, visiting: visiting)
        let valueType = try resolveAnnotation(value, line: line, enums: enums, visiting: visiting)
        switch valueType {
        case .dictionary, .array, .set:
            throw TLAError.semantic(
                line: line, message: "nested collections are not supported yet"
            )
        case .record:
            if !valueType.isTuple {
                throw TLAError.semantic(
                    line: line, message: "nested collections are not supported yet")
            }
        case .int, .bool, .string, .enumeration, .optional:
            break
        }
        switch keyType {
        case .enumeration(let name, let cases):
            _ = (name, cases)
            return .dictionary(
                key: keyType, value: valueType,
                keys: keyType.domain
            )
        case .string:
            return .dictionary(key: keyType, value: valueType, keys: [])
        default:
            throw TLAError.semantic(
                line: line,
                message: "dictionary keys must be an enum or String, found \(keyType.swiftName)"
            )
        }
    }
}

/// Resolves a type annotation as written: a built-in, or a model enum.
func resolveType(
    named name: String,
    line: Int,
    enums: [String: EnumDecl],
    visiting: Set<String> = []
) throws(TLAError) -> ValueType {
    if name == "Double" || name == "Float" {
        throw TLAError.semantic(
            line: line,
            message: "'\(name)' is not supported yet; model numbers are "
                + "Int (tla-ts's number is bounded integers, and mapping "
                + "to TLA+ Reals is a later decision)"
        )
    }
    if let builtIn = ValueType(swiftName: name) { return builtIn }
    if let enumDecl = enums[name] {
        return try enumValueType(enumDecl, enums: enums, visiting: visiting)
    }
    throw TLAError.semantic(
        line: line,
        message: "unsupported type '\(name)'; only Int, Bool, String, "
            + "enums declared in the model, and collections of those are supported yet"
    )
}

/// An enum declaration resolved to its value type: each
/// case's payload annotations resolved in turn. A payload
/// that reaches back to the enum itself (directly or
/// through another enum or a collection) would make the
/// domain infinite, so it is a semantic error naming the
/// cycle, as a recursive value type is in Swift without
/// `indirect`.
func enumValueType(
    _ decl: EnumDecl,
    enums: [String: EnumDecl],
    visiting: Set<String> = []
) throws(TLAError) -> ValueType {
    guard !visiting.contains(decl.name) else {
        throw TLAError.semantic(
            line: decl.line,
            message: "enum '\(decl.name)' has a recursive "
                + "associated value; its domain would be "
                + "infinite, so payloads cannot reach back "
                + "to the enum itself")
    }
    // Raw values: an Int or String raw type, each case's
    // value explicit or implicit (Int counts up from 0 or
    // from the last explicit value, String defaults to the
    // case name), unique across the enum, and never beside
    // associated values -- Swift's own rules, so a model
    // that compiles here means the same in Swift.
    var rawValues: [String: Value] = [:]
    if let rawType = decl.rawType {
        guard rawType == "Int" || rawType == "String" else {
            throw TLAError.semantic(
                line: decl.line,
                message: "enum '\(decl.name)' has raw type "
                    + "'\(rawType)'; only Int and String raw "
                    + "values are supported")
        }
        var nextInt = 0
        var seen: Set<Value> = []
        for enumCase in decl.cases {
            guard enumCase.payloads.isEmpty else {
                throw TLAError.semantic(
                    line: enumCase.line,
                    message: "enum case '\(enumCase.name)' has "
                        + "associated values, so '\(decl.name)' "
                        + "cannot have raw values; Swift forbids "
                        + "the combination")
            }
            let raw: Value
            if let explicit = enumCase.rawValue {
                switch (rawType, explicit) {
                case ("Int", .int), ("String", .string):
                    raw = explicit
                default:
                    throw TLAError.semantic(
                        line: enumCase.line,
                        message: "raw value of case "
                            + "'\(enumCase.name)' is not a "
                            + "\(rawType), the raw type of "
                            + "'\(decl.name)'")
                }
            } else if rawType == "Int" {
                raw = .int(nextInt)
            } else {
                raw = .string(enumCase.name)
            }
            guard seen.insert(raw).inserted else {
                throw TLAError.semantic(
                    line: enumCase.line,
                    message: "raw value \(raw) of case "
                        + "'\(enumCase.name)' duplicates an "
                        + "earlier case of '\(decl.name)'; raw "
                        + "values must be unique")
            }
            rawValues[enumCase.name] = raw
            if case .int(let value) = raw {
                let (next, overflow) = value
                    .addingReportingOverflow(1)
                if overflow, enumCase.name != decl.cases.last?.name {
                    throw TLAError.semantic(
                        line: enumCase.line,
                        message: "the implicit raw value after "
                            + "'\(enumCase.name)' overflows Int")
                }
                nextInt = overflow ? value : next
            }
        }
    } else if let explicit = decl.cases.first(where: {
        $0.rawValue != nil
    }) {
        throw TLAError.semantic(
            line: explicit.line,
            message: "case '\(explicit.name)' has a raw value "
                + "but '\(decl.name)' declares no raw type; "
                + "write 'enum \(decl.name): Int' or "
                + "'enum \(decl.name): String'")
    }
    var cases: [EnumCaseType] = []
    for enumCase in decl.cases {
        var payloads: [EnumPayloadType] = []
        for payload in enumCase.payloads {
            let type = try resolveAnnotation(
                payload.annotation, line: enumCase.line,
                enums: enums, visiting: visiting.union([decl.name]))
            switch type {
            case .dictionary:
                throw TLAError.semantic(
                    line: enumCase.line,
                    message: "enum case '\(enumCase.name)' has a "
                        + "dictionary associated value; payloads "
                        + "must be Int, Bool, String, an enum, "
                        + "an optional, a collection of those, "
                        + "or a tuple of those")
            case .record:
                if !type.isTuple {
                    throw TLAError.semantic(
                        line: enumCase.line,
                        message: "enum case '\(enumCase.name)' has a "
                            + "dictionary associated value; payloads "
                            + "must be Int, Bool, String, an enum, "
                            + "an optional, a collection of those, "
                            + "or a tuple of those")
                }
            case .int, .bool, .string, .enumeration, .optional,
                 .array, .set:
                break
            }
            payloads.append(
                EnumPayloadType(label: payload.label, type: type))
        }
        cases.append(EnumCaseType(
            name: enumCase.name, payloads: payloads,
            rawValue: rawValues[enumCase.name]))
    }
    return .enumeration(name: decl.name, cases: cases)
}

/// The tuple/record field a member name reads: by canonical
/// name (`arg1`), by written label (`count`), or by position
/// (`0`, `1`, ...). Nil when no field answers to it.
func tupleField(
    _ fields: [RecordFieldType], named name: String
) -> RecordFieldType? {
    if let field = fields.first(where: {
        $0.name == name || $0.label == name
    }) {
        return field
    }
    if let position = Int(name), fields.indices.contains(position) {
        return fields[position]
    }
    return nil
}

/// A tuple element assignment's target: the root name and
/// the canonical arg field, when `name`/`key` spell one --
/// the source form `pair.count = ...` (dotted name, the
/// field as a string key) or the DSL form `AssignField`
/// (plain name, the field as a string key). Nil when the
/// target is not a record; an unknown field is diagnosed.
func recordAssignTarget(
    name: String, key: Expr, type: ValueType?, line: Int
) throws(TLAError) -> (root: String, field: RecordFieldType)? {
    guard case .record(let fields) = type else { return nil }
    let root: String
    let fieldName: String
    if let dot = name.firstIndex(of: ".") {
        root = String(name[..<dot])
        fieldName = String(name[name.index(after: dot)...])
    } else {
        root = name
        guard case .literal(.string(let given)) = key.kind else {
            return nil
        }
        fieldName = given
    }
    guard let field = tupleField(fields, named: fieldName),
          field.type != nil
    else {
        throw TLAError.semantic(
            line: line,
            message: "tuple has no element '\(fieldName)'; "
                + "the elements are "
                + fields.map { $0.label ?? $0.name }
                    .joined(separator: ", "))
    }
    return (root, field)
}

/// `priority.rawValue` as a case-comparison chain: the
/// checker evaluates values, which carry no raw table, so
/// analysis desugars the read where the enum type is known.
/// The DSL builds the same chain, so every frontend
/// generates the same TLA+.
func rawValueExpression(
    base: Expr, type: ValueType, line: Int, column: Int = 0
) throws(TLAError) -> Expr {
    guard case .enumeration(let name, let cases) = type else {
        throw TLAError.semantic(
            line: line,
            message: "'.rawValue' requires a raw enum value, "
                + "found \(type.swiftName)")
    }
    guard cases.allSatisfy({ $0.rawValue != nil }),
          let last = cases.last, let lastRaw = last.rawValue
    else {
        throw TLAError.semantic(
            line: line,
            message: "'\(name)' has no raw values; declare it "
                + "'enum \(name): Int' or 'enum \(name): String' "
                + "to read '.rawValue'")
    }
    if case .literal(.enumeration(_, let caseName, _)) = base.kind,
       let found = cases.first(where: { $0.name == caseName }),
       let raw = found.rawValue {
        return Expr(.literal(raw), line: line)
    }
    var result = Expr(.literal(lastRaw), line: line)
    for enumCase in cases.dropLast().reversed() {
        result = Expr(
            .conditional(
                condition: Expr(
                    .binary(
                        .equal, base,
                        Expr(
                            .literal(.enumeration(
                                typeName: name,
                                caseName: enumCase.name)),
                            line: line)),
                    line: line),
                then: Expr(
                    .literal(enumCase.rawValue!), line: line),
                else: result),
            line: line)
    }
    return result
}

/// `Priority(rawValue: raw)` as a comparison chain over the
/// raw values, answering the matching case or nil.
func rawInitExpression(
    raw: Expr, type: ValueType, line: Int, column: Int = 0
) throws(TLAError) -> Expr {
    guard case .enumeration(let name, let cases) = type,
          cases.allSatisfy({ $0.rawValue != nil })
    else {
        throw TLAError.semantic(
            line: line,
            message: "'\(type.swiftName)' has no raw values, so "
                + "'\(type.swiftName)(rawValue:)' does not exist; "
                + "declare the enum with an Int or String raw type")
    }
    var result = Expr(.nilLiteral, line: line)
    for enumCase in cases.reversed() {
        result = Expr(
            .conditional(
                condition: Expr(
                    .binary(
                        .equal, raw,
                        Expr(
                            .literal(enumCase.rawValue!),
                            line: line)),
                    line: line),
                then: Expr(
                    .literal(.optional(.enumeration(
                        typeName: name,
                        caseName: enumCase.name))),
                    line: line),
                else: result),
            line: line)
    }
    return result
}

/// Rewrites `.alice` / `Account.alice` to enum literals. An unqualified
/// case needs an expected type (assignment target, annotation, the other
/// side of an equality, a switch subject); without one it is a semantic
/// error rather than a guess, as in Swift.
func resolveEnumLiterals(
    _ expression: Expr,
    expected: ValueType?,
    types: [String: ValueType],
    enums: [String: EnumDecl],
    operators: [String: OperatorSignature] = [:]
) throws(TLAError) -> Expr {
    func resolve(_ inner: Expr, _ expected: ValueType?) throws(TLAError) -> Expr {
        try resolveEnumLiterals(
            inner, expected: expected, types: types, enums: enums, operators: operators
        )
    }
    switch expression.kind {
    case .literal, .identifier, .nilLiteral:
        return expression
    case .dictionaryLiteral(let entries):
        var keyExpected: ValueType?
        var valueExpected: ValueType?
        if case .dictionary(let key, let value, _) = expected {
            keyExpected = key
            valueExpected = value
        }
        var resolvedEntries: [DictionaryLiteralEntry] = []
        for entry in entries {
            let resolvedValue = try resolve(entry.value, valueExpected)
            if let valueExpected,
               case .nilLiteral = resolvedValue.kind,
               !isOptional(valueExpected) {
                throw TLAError.semantic(
                    line: entry.value.line,
                    column: entry.value.column > 0
                        ? entry.value.column : nil,
                    message: "dictionary value cannot be nil; "
                        + "the value type is "
                        + "\(valueExpected.swiftName)")
            }
            resolvedEntries.append(DictionaryLiteralEntry(
                key: try resolve(entry.key, keyExpected),
                value: resolvedValue
            ))
        }
        return Expr(.dictionaryLiteral(resolvedEntries), line: expression.line, column: expression.column)
    case .index(let base, let key):
        let resolvedBase = try resolve(base, nil)
        var keyExpected: ValueType?
        if let baseType = try? inferType(of: resolvedBase, types: types, enums: enums, operators: operators) {
            switch baseType {
            case .dictionary(let keyType, _, _):
                keyExpected = keyType
            case .array:
                keyExpected = .int
            default:
                break
            }
        }
        return Expr(
            .index(base: resolvedBase, key: try resolve(key, keyExpected)),
            line: expression.line, column: expression.column
        )
    case .dictionaryUpdate(let base, let key, let value):
        let resolvedBase = try resolve(base, expected)
        var keyExpected: ValueType?
        var valueExpected: ValueType?
        if case .dictionary(let keyType, let valueType, _) = expected {
            keyExpected = keyType
            valueExpected = valueType
        }
        return Expr(
            .dictionaryUpdate(
                base: resolvedBase,
                key: try resolve(key, keyExpected),
                value: try resolve(value, valueExpected)
            ),
            line: expression.line, column: expression.column
        )
    case .arrayLiteral(let elements), .setLiteral(let elements):
        // A set literal is written as an array literal; the expected
        // type decides which one this is.
        var elementExpected: ValueType?
        var isSet = false
        if case .setLiteral = expression.kind { isSet = true }
        switch expected {
        case .array(let element):
            elementExpected = element
        case .set(let element):
            elementExpected = element
            isSet = true
        default:
            break
        }
        var resolved: [Expr] = []
        for element in elements {
            let resolvedElement = try resolve(element, elementExpected)
            // Against a known element type a nil element
            // is an error here (inference alone widens
            // `[1, nil]` to `[Int?]`, and an all-nil
            // literal infers nothing at all).
            if let elementExpected,
               case .nilLiteral = resolvedElement.kind,
               !isOptional(elementExpected) {
                throw TLAError.semantic(
                    line: element.line,
                    column: element.column > 0 ? element.column : nil,
                    message: "collection element cannot be nil; "
                        + "the element type is "
                        + "\(elementExpected.swiftName)")
            }
            resolved.append(resolvedElement)
        }
        return Expr(
            isSet ? .setLiteral(resolved) : .arrayLiteral(resolved),
            line: expression.line, column: expression.column
        )
    case .tupleLiteral(let elements):
        guard !elements.isEmpty else {
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "the empty tuple '()' is Void; a tuple "
                    + "value needs at least one element")
        }
        var expectedFields: [RecordFieldType]?
        switch expected {
        case .record(let fields):
            expectedFields = fields
        case .optional(.record(let fields)):
            expectedFields = fields
        default:
            break
        }
        if let expectedFields {
            guard elements.count == expectedFields.count else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "tuple has \(elements.count) "
                        + "element(s) but "
                        + "\(expected!.swiftName) has "
                        + "\(expectedFields.count)")
            }
            for (element, field) in zip(elements, expectedFields) {
                if let label = element.label,
                   let fieldLabel = field.label,
                   label != fieldLabel {
                    throw TLAError.semantic(
                        line: element.value.line,
                        message: "tuple element label is "
                            + "'\(fieldLabel):', found '\(label):'")
                }
            }
        }
        var resolvedElements: [CallArgument] = []
        for (index, element) in elements.enumerated() {
            let resolvedElement = try resolve(
                element.value, expectedFields?[index].type)
            // A nil element infers as unknown, so the
            // whole-tuple check cannot see it; check it
            // against the expected field here.
            if let fieldType = expectedFields?[index].type,
               case .nilLiteral = resolvedElement.kind,
               !isOptional(fieldType) {
                throw TLAError.semantic(
                    line: element.value.line,
                    column: element.value.column > 0
                        ? element.value.column : nil,
                    message: "tuple element \(index + 1) cannot "
                        + "be nil; its type is "
                        + "\(fieldType.swiftName)")
            }
            resolvedElements.append(CallArgument(
                label: element.label, value: resolvedElement))
        }
        return Expr(
            .tupleLiteral(resolvedElements), line: expression.line, column: expression.column)
    case .member(let base, let name):
        let resolvedBase = try resolve(base, nil)
        if name == "rawValue",
           let baseType = try? inferType(
               of: resolvedBase, types: types, enums: enums,
               operators: operators) {
            return try rawValueExpression(
                base: resolvedBase, type: baseType,
                line: expression.line, column: expression.column)
        }
        if let baseType = try? inferType(
               of: resolvedBase, types: types, enums: enums,
               operators: operators),
           case .record(let fields) = baseType,
           let field = tupleField(fields, named: name) {
            // Canonicalise a label/position read to the arg
            // field, so evaluation and code generation see
            // one spelling in every frontend.
            return Expr(
                .member(base: resolvedBase, name: field.name),
                line: expression.line, column: expression.column)
        }
        return Expr(
            .member(base: resolvedBase, name: name),
            line: expression.line, column: expression.column
        )
    case .call(let base, let method, let arguments):
        let resolvedBase = try resolve(base, nil)
        var argumentExpected: ValueType?
        if let baseType = try? inferType(of: resolvedBase, types: types, enums: enums, operators: operators) {
            switch baseType {
            case .array(let element), .set(let element):
                argumentExpected = element
            default:
                break
            }
        }
        var resolvedArguments: [Expr] = []
        for argument in arguments {
            resolvedArguments.append(try resolve(argument, argumentExpected))
        }
        return Expr(
            .call(base: resolvedBase, method: method, arguments: resolvedArguments),
            line: expression.line, column: expression.column
        )
    case .allSatisfy(let base, let predicate):
        return Expr(
            .allSatisfy(
                base: try resolve(base, nil),
                predicate: try resolve(predicate, .bool)),
            line: expression.line, column: expression.column
        )
    case .append(let base, let element):
        return Expr(
            .append(base: try resolve(base, expected), element: try resolve(element, nil)),
            line: expression.line, column: expression.column
        )
    case .tail(let base):
        return Expr(.tail(base: try resolve(base, expected)), line: expression.line, column: expression.column)
    case .arrayUpdate(let base, let index, let value):
        var valueExpected: ValueType?
        if case .array(let element) = expected {
            valueExpected = element
        }
        return Expr(
            .arrayUpdate(
                base: try resolve(base, expected),
                index: try resolve(index, .int),
                value: try resolve(value, valueExpected)
            ),
            line: expression.line, column: expression.column
        )
    case .setInsert(let base, let element), .setRemove(let base, let element):
        var elementExpected: ValueType?
        if case .set(let setElement) = expected {
            elementExpected = setElement
        }
        let resolvedBase = try resolve(base, expected)
        let resolvedElement = try resolve(element, elementExpected)
        if case .setInsert = expression.kind {
            return Expr(
                .setInsert(base: resolvedBase, element: resolvedElement),
                line: expression.line, column: expression.column
            )
        }
        return Expr(
            .setRemove(base: resolvedBase, element: resolvedElement),
            line: expression.line, column: expression.column
        )
    case .coalesce(let left, let right):
        return Expr(
            .coalesce(try resolve(left, nil), try resolve(right, expected)),
            line: expression.line, column: expression.column
        )
    case .unwrap(let inner):
        return Expr(.unwrap(try resolve(inner, nil)), line: expression.line, column: expression.column)
    case .conditional(let condition, let thenExpr, let elseExpr):
        return Expr(
            .conditional(
                condition: try resolve(condition, .bool),
                then: try resolve(thenExpr, expected),
                else: try resolve(elseExpr, expected)
            ),
            line: expression.line, column: expression.column
        )
    case .functionCall(let name, let arguments):
        if let enumDecl = enums[name] {
            // `Priority(rawValue: raw)`: the failable raw
            // initializer, answering an optional case.
            guard arguments.count == 1,
                  arguments[0].label == "rawValue"
            else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'\(name)' is an enum; construct a "
                        + "case as '.case' or convert a raw "
                        + "value as '\(name)(rawValue: ...)'")
            }
            let enumType = try enumValueType(enumDecl, enums: enums)
            let rawType: ValueType? =
                if case .enumeration(_, let cases) = enumType,
                   let first = cases.first?.rawValue {
                    switch first {
                    case .int: .int
                    case .string: .string
                    default: nil
                    }
                } else { nil }
            guard let rawType else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'\(name)' has no raw values, so "
                        + "'\(name)(rawValue:)' does not exist; "
                        + "declare it 'enum \(name): Int' or "
                        + "'enum \(name): String'")
            }
            let resolvedRaw = try resolve(
                arguments[0].value, rawType)
            if let rawInferred = try inferType(
                   of: resolvedRaw, types: types, enums: enums,
                   operators: operators),
               rawInferred != rawType {
                throw TLAError.semantic(
                    line: arguments[0].value.line,
                    message: "'\(name)(rawValue:)' takes a "
                        + "\(rawType.swiftName), found "
                        + "\(rawInferred.swiftName)")
            }
            return try rawInitExpression(
                raw: resolvedRaw, type: enumType,
                line: expression.line, column: expression.column)
        }
        let signature = operators[name]
        var resolvedArguments: [CallArgument] = []
        for (index, argument) in arguments.enumerated() {
            let argumentExpected = signature.flatMap {
                index < $0.parameters.count ? $0.parameters[index].type : nil
            }
            resolvedArguments.append(CallArgument(
                label: argument.label,
                value: try resolve(argument.value, argumentExpected)
            ))
        }
        return Expr(
            .functionCall(name: name, arguments: resolvedArguments),
            line: expression.line, column: expression.column
        )
    case .enumCase(let typeName, let caseName, let arguments):
        let enumDecl: EnumDecl
        if let typeName {
            guard let found = enums[typeName] else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'\(typeName)' is not an enum declared in the model"
                )
            }
            enumDecl = found
            if let expected,
               !assignmentCompatible(
                   expected: expected,
                   actual: try enumValueType(enumDecl, enums: enums)
               ) {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "cannot use '\(typeName).\(caseName)' where "
                        + "\(expected.swiftName) is expected"
                )
            }
        } else {
            guard let expected else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "cannot infer the enum type of "
                        + "'.\(caseName)(...)'; write the "
                        + "qualified case or add a type annotation"
                )
            }
            let unwrappedExpected: ValueType
            if case .optional(let wrapped) = expected {
                unwrappedExpected = wrapped
            } else {
                unwrappedExpected = expected
            }
            guard case .enumeration(let name, _) = unwrappedExpected,
                  let found = enums[name] else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'.\(caseName)' is not a \(expected.swiftName)"
                )
            }
            enumDecl = found
        }
        guard let caseDecl = enumDecl.caseDecl(named: caseName) else {
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "enum '\(enumDecl.name)' has no case "
                    + "'\(caseName)' (cases: "
                    + "\(enumDecl.caseNames.joined(separator: ", ")))"
            )
        }
        guard arguments.count == caseDecl.payloads.count else {
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "enum case '.\(caseName)' takes "
                    + "\(caseDecl.payloads.count) associated "
                    + "value(s), found \(arguments.count)")
        }
        let resolvedType = try enumValueType(enumDecl, enums: enums)
        guard case .enumeration(_, let resolvedCases) = resolvedType,
              let resolvedCase = resolvedCases.first(
                where: { $0.name == caseName }) else {
            return expression
        }
        var resolvedArguments: [CallArgument] = []
        for (argument, payload) in zip(arguments, resolvedCase.payloads) {
            guard argument.label == payload.label else {
                throw TLAError.semantic(
                    line: argument.value.line,
                    message: "enum case '.\(caseName)' payload "
                        + "label is "
                        + "\(payload.label.map { "'\($0):'" } ?? "unlabeled")"
                        + ", found "
                        + "\(argument.label.map { "'\($0):'" } ?? "unlabeled")")
            }
            resolvedArguments.append(CallArgument(
                label: argument.label,
                value: try resolve(argument.value, payload.type)))
        }
        return Expr(
            .enumCase(
                typeName: enumDecl.name, caseName: caseName,
                arguments: resolvedArguments),
            line: expression.line, column: expression.column)
    case .enumPayload(let base, let caseName, let index):
        return Expr(
            .enumPayload(
                base: try resolve(base, nil), caseName: caseName,
                index: index),
            line: expression.line, column: expression.column)
    case .enumCaseMatch(let subject, let typeName, let caseName):
        return Expr(
            .enumCaseMatch(
                subject: try resolve(subject, nil),
                typeName: typeName, caseName: caseName),
            line: expression.line, column: expression.column)
    case .memberAccess(let typeName, let caseName):
        // `view.open`: the parser cannot tell a record view's
        // field from a qualified enum case, so a base naming
        // a record-typed value resolves to the field read it
        // is. An unknown field is left for inference, which
        // names the fields.
        if let typeName, let variableType = types[typeName] {
            // `pair.count` / `priority.rawValue`: the parser
            // cannot tell a variable's member from a
            // qualified enum case, so a base naming a typed
            // value resolves to the member read it is.
            if case .record(let fields) = variableType {
                let fieldName = tupleField(fields, named: caseName)?
                    .name ?? caseName
                return Expr(
                    .member(
                        base: Expr(
                            .identifier(typeName),
                            line: expression.line, column: expression.column),
                        name: fieldName),
                    line: expression.line, column: expression.column)
            }
            let base = Expr(
                .identifier(typeName), line: expression.line, column: expression.column)
            if caseName == "rawValue" {
                return try rawValueExpression(
                    base: base, type: variableType,
                    line: expression.line, column: expression.column)
            }
            return Expr(
                .member(base: base, name: caseName),
                line: expression.line, column: expression.column)
        }
        // `Account.allCases` as a value: the array of cases
        // in declaration order, as Swift's CaseIterable
        // spells it. A set expectation makes it a set.
        if caseName == "allCases", let typeName {
            guard let enumDecl = enums[typeName] else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'\(typeName).allCases' requires an "
                        + "enum declared in the model")
            }
            if enumDecl.hasPayloads {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'\(enumDecl.name).allCases' is not "
                        + "available: '\(enumDecl.name)' has "
                        + "associated values, so it is not "
                        + "CaseIterable; switch over the value "
                        + "or take it as a parameter instead")
            }
            let elements = enumDecl.caseNames.map {
                Expr(
                    .literal(.enumeration(
                        typeName: enumDecl.name, caseName: $0)),
                    line: expression.line, column: expression.column)
            }
            if case .set = expected {
                return Expr(.setLiteral(elements), line: expression.line, column: expression.column)
            }
            return Expr(.arrayLiteral(elements), line: expression.line, column: expression.column)
        }
        let enumDecl: EnumDecl
        if let typeName {
            guard let found = enums[typeName] else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'\(typeName)' is not an enum declared in the model"
                )
            }
            enumDecl = found
            if let expected,
               !assignmentCompatible(
                   expected: expected,
                   actual: try enumValueType(enumDecl, enums: enums)
               ) {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "cannot use '\(typeName).\(caseName)' where "
                        + "\(expected.swiftName) is expected"
                )
            }
        } else {
            guard let expected else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "cannot infer the enum type of '.\(caseName)'; "
                        + "write the qualified case or add a type annotation"
                )
            }
            let unwrappedExpected: ValueType
            if case .optional(let wrapped) = expected {
                unwrappedExpected = wrapped
            } else {
                unwrappedExpected = expected
            }
            guard case .enumeration(let name, _) = unwrappedExpected, let found = enums[name] else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'.\(caseName)' is not a \(expected.swiftName)"
                )
            }
            enumDecl = found
        }
        guard let caseDecl = enumDecl.caseDecl(named: caseName) else {
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "enum '\(enumDecl.name)' has no case '\(caseName)' "
                    + "(cases: \(enumDecl.caseNames.joined(separator: ", ")))"
            )
        }
        if !caseDecl.payloads.isEmpty {
            let spelling = caseDecl.payloads.map {
                ($0.label.map { "\($0): " } ?? "") + $0.annotation.swiftName
            }.joined(separator: ", ")
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "enum case '.\(caseName)' requires its "
                    + "associated values: write "
                    + "'.\(caseName)(\(spelling))' with values "
                    + "for the payloads")
        }
        return Expr(
            .literal(.enumeration(typeName: enumDecl.name, caseName: caseName)),
            line: expression.line, column: expression.column
        )
    case .unary(.not, let inner):
        return Expr(.unary(.not, try resolve(inner, .bool)), line: expression.line, column: expression.column)
    case .unary(.negate, let inner):
        return Expr(.unary(.negate, try resolve(inner, .int)), line: expression.line, column: expression.column)
    case .unary(.domain, _), .unary(.subset, _), .unary(.unionSet, _):
        return expression
    case .binary(let binaryOperator, let left, let right):
        switch binaryOperator {
        case .and, .or:
            return Expr(
                .binary(binaryOperator, try resolve(left, .bool), try resolve(right, .bool)),
                line: expression.line, column: expression.column
            )
        case .equal, .notEqual:
            // Each side's type is the other side's expected type, so
            // `owner == .alice` and `.alice == owner` both resolve.
            let resolvedLeft = try resolve(left, typeHint(of: right, types: types, enums: enums, operators: operators))
            let resolvedRight = try resolve(
                right, typeHint(of: resolvedLeft, types: types, enums: enums, operators: operators)
            )
            return Expr(.binary(binaryOperator, resolvedLeft, resolvedRight), line: expression.line, column: expression.column)
        case .add:
            return Expr(
                .binary(binaryOperator, try resolve(left, expected), try resolve(right, expected)),
                line: expression.line, column: expression.column
            )
        case .subtract, .multiply, .divide, .remainder, .less, .lessOrEqual,
             .greater, .greaterOrEqual:
            return Expr(
                .binary(binaryOperator, try resolve(left, .int), try resolve(right, .int)),
                line: expression.line, column: expression.column
            )
        case .implies, .iff, .membership, .notMembership, .subsetEq,
             .union, .intersect, .setMinus, .range, .product, .concat,
             .tlaDivide, .tlaRemainder, .singletonFunction, .functionMerge,
             .power, .bagCup, .bagDiff, .subBag:
            return Expr(
                .binary(binaryOperator, try resolve(left, nil), try resolve(right, nil)),
                line: expression.line, column: expression.column
            )
        }
    case .quantified, .setBuilder, .functionConstructor, .functionSet, .recordSet, .except, .tlaIndex, .choose, .letIn, .prime, .unchanged, .always, .eventually, .leadsTo, .actionBox, .actionDiamond, .fairness, .trap, .lambda, .enabled, .label, .subexpression, .subexpressionApply, .actionCompose:
        return expression
    }
}

/// The type an expression is already known to have, for resolving an
/// unqualified enum case on the other side of an equality. `nil` when not
/// yet known; real errors (unknown names) are left for `inferType`.
private func typeHint(
    of expression: Expr,
    types: [String: ValueType],
    enums: [String: EnumDecl],
    operators: [String: OperatorSignature]
) -> ValueType? {
    try? inferType(of: expression, types: types, enums: enums, operators: operators)
}

/// Whether an expression reads the `allSatisfy` element
/// `$0` (or a stray `$1`), anywhere inside it. A nested
/// `allSatisfy` predicate's `$0` is that closure's own
/// element, so the walk stops at its predicate -- which
/// is also what makes a nested quantification an
/// unsupported bound shape below.
func readsClosureElement(_ expression: Expr) -> Bool {
    if case .identifier(let name) = expression.kind,
       name.hasPrefix("$") {
        return true
    }
    if case .allSatisfy(let base, _) = expression.kind {
        return readsClosureElement(base)
    }
    return expressionChildren(of: expression)
        .contains(where: readsClosureElement)
}

/// The coefficient of `$0` in a linear reading of an
/// expression, or nil when the element appears
/// nonlinearly (squared, divided, inside a call or a
/// nested quantification). A side that never reads the
/// element has coefficient 0.
func closureElementCoefficient(_ expression: Expr) -> Int? {
    switch expression.kind {
    case .identifier("$0"):
        return 1
    case .unary(.negate, let inner):
        return closureElementCoefficient(inner).map { -$0 }
    case .binary(.add, let left, let right):
        guard let leftCoefficient = closureElementCoefficient(left),
              let rightCoefficient = closureElementCoefficient(right)
        else { return nil }
        let (sum, overflow) = leftCoefficient
            .addingReportingOverflow(rightCoefficient)
        return overflow ? nil : sum
    case .binary(.subtract, let left, let right):
        guard let leftCoefficient = closureElementCoefficient(left),
              let rightCoefficient = closureElementCoefficient(right)
        else { return nil }
        let (difference, overflow) = leftCoefficient
            .subtractingReportingOverflow(rightCoefficient)
        return overflow ? nil : difference
    case .binary(.multiply, let left, let right):
        func constantValue(_ expr: Expr) -> Int? {
            switch expr.kind {
            case .literal(.int(let value)):
                return value
            case .unary(.negate, let inner):
                return constantValue(inner).map { -$0 }
            default:
                return nil
            }
        }
        if let factor = constantValue(left),
           let coefficient = closureElementCoefficient(right) {
            let (product, overflow) = factor
                .multipliedReportingOverflow(by: coefficient)
            return overflow ? nil : product
        }
        if let factor = constantValue(right),
           let coefficient = closureElementCoefficient(left) {
            let (product, overflow) = factor
                .multipliedReportingOverflow(by: coefficient)
            return overflow ? nil : product
        }
        return readsClosureElement(expression) ? nil : 0
    default:
        return readsClosureElement(expression) ? nil : 0
    }
}

/// An `allSatisfy` predicate's bound shape: a linear
/// comparison whose element coefficient is nonzero, as
/// `coefficient * $0 + rest <op> 0` split into the
/// coefficient, the operator, and the two sides. Nil for
/// every other shape -- the supported subset is exactly
/// the all-elements bound the proof fragment decides, so
/// analysis refuses the rest by name instead of letting
/// it reach the checker unproven.
func allSatisfyBoundShape(
    _ predicate: Expr
) -> (coefficient: Int, op: BinaryOperator,
      left: Expr, right: Expr)? {
    func containsAllSatisfy(_ expression: Expr) -> Bool {
        if case .allSatisfy = expression.kind { return true }
        return expressionChildren(of: expression)
            .contains(where: containsAllSatisfy)
    }
    guard !containsAllSatisfy(predicate),
          case .binary(let op, let left, let right)
            = predicate.kind,
          [.less, .lessOrEqual, .greater, .greaterOrEqual,
           .equal, .notEqual].contains(op),
          let leftCoefficient = closureElementCoefficient(left),
          let rightCoefficient = closureElementCoefficient(right)
    else { return nil }
    let (coefficient, overflow) = leftCoefficient
        .subtractingReportingOverflow(rightCoefficient)
    guard !overflow, coefficient != 0 else { return nil }
    return (coefficient, op, left, right)
}

/// `; did you mean 'count'?` for the closest candidate
/// within a small edit distance, or nothing when no
/// candidate is close. A case-only difference always
/// suggests; otherwise the distance must be at most 2
/// on a name of at least three characters, so a
/// transposition (`cuont`) suggests but a short or
/// unrelated name does not. Ties break by distance,
/// then alphabetically, so the message is deterministic
/// however the candidate dictionary was built.
func suggestion(for name: String, among candidates: [String]) -> String {
    var best: (name: String, distance: Int)?
    for candidate in candidates where candidate != name {
        let distance = candidate.lowercased() == name.lowercased()
            ? 0 : editDistance(name, candidate)
        let longest = max(name.count, candidate.count)
        guard distance == 0
                || (distance <= 2 && longest >= 3
                    && distance * 2 <= longest + 2)
        else { continue }
        if let current = best,
           (distance, candidate) >= (current.distance, current.name) {
            continue
        }
        best = (candidate, distance)
    }
    guard let best else { return "" }
    return "; did you mean '\(best.name)'?"
}

/// Levenshtein distance over characters.
private func editDistance(_ a: String, _ b: String) -> Int {
    let a = Array(a), b = Array(b)
    if a.isEmpty { return b.count }
    if b.isEmpty { return a.count }
    var previous = Array(0...b.count)
    for i in 1...a.count {
        var current = [i]
        for j in 1...b.count {
            current.append(min(
                previous[j] + 1,
                current[j - 1] + 1,
                previous[j - 1] + (a[i - 1] == b[j - 1] ? 0 : 1)))
        }
        previous = current
    }
    return previous[b.count]
}

/// Lightweight type inference over the subset. Returns `nil` only when the
/// type genuinely cannot be known yet; throws on unknown names and on
/// operand mismatches that are already decidable.
func inferType(
    of expression: Expr,
    types: [String: ValueType],
    enums: [String: EnumDecl] = [:],
    operators: [String: OperatorSignature] = [:]
) throws(TLAError) -> ValueType? {
    switch expression.kind {
    case .literal(let value):
        return valueType(of: value, enums: enums)
    case .memberAccess(let typeName, let caseName):
        // Normally resolved to a literal before inference; a qualified
        // case still has a known type, an unqualified one does not yet.
        guard let typeName else { return nil }
        // `view.open` before resolution: a record view's
        // field, at the field's own type.
        if case .record(let fields) = types[typeName] {
            guard let found = tupleField(fields, named: caseName)
            else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "record view has no field '\(caseName)'; "
                        + "the fields are "
                        + fields.map { $0.label ?? $0.name }
                            .joined(separator: ", "))
            }
            return found.type
        }
        guard let enumDecl = enums[typeName] else {
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "'\(typeName)' is not an enum declared in the model"
            )
        }
        if caseName == "allCases" {
            if enumDecl.hasPayloads {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'\(enumDecl.name).allCases' is not "
                        + "available: '\(enumDecl.name)' has "
                        + "associated values, so it is not "
                        + "CaseIterable")
            }
            return .array(
                element: try enumValueType(enumDecl, enums: enums))
        }
        return try enumValueType(enumDecl, enums: enums)
    case .enumCase(let typeName, let caseName, let arguments):
        guard let typeName, let enumDecl = enums[typeName] else {
            return nil
        }
        let enumType = try enumValueType(enumDecl, enums: enums)
        // A payload argument is checked against the
        // payload's type here, where every construction
        // is inferred: assignment, an initial value, a
        // helper result, a collection element. Without
        // this, `.failed(code: true)` reached the
        // checker with a Bool where the domain says Int.
        if case .enumeration(_, let cases) = enumType,
           let enumCase = cases.first(where: { $0.name == caseName }),
           arguments.count == enumCase.payloads.count {
            for (index, pair) in zip(arguments, enumCase.payloads)
                .enumerated() {
                let (argument, payload) = pair
                let name = payload.label.map { "'\($0)'" }
                    ?? "\(index + 1)"
                if case .nilLiteral = argument.value.kind,
                   !isOptional(payload.type) {
                    throw TLAError.semantic(
                        line: argument.value.line,
                        column: argument.value.column > 0
                            ? argument.value.column : nil,
                        message: "argument \(name) of '.\(caseName)' "
                            + "cannot be nil; its type is "
                            + "\(payload.type.swiftName)")
                }
                let argumentType = try inferType(
                    of: argument.value, types: types, enums: enums,
                    operators: operators)
                if let argumentType,
                   !assignmentCompatible(
                       expected: payload.type, actual: argumentType) {
                    throw TLAError.semantic(
                        line: argument.value.line,
                        column: argument.value.column > 0
                            ? argument.value.column : nil,
                        message: "argument \(name) of '.\(caseName)' "
                            + "is \(argumentType.swiftName), expected "
                            + "\(payload.type.swiftName)")
                }
            }
        }
        return enumType
    case .enumPayload(let base, let caseName, let index):
        guard let baseType = try inferType(
            of: base, types: types, enums: enums, operators: operators),
              case .enumeration(_, let cases) = baseType,
              let enumCase = cases.first(where: { $0.name == caseName }),
              enumCase.payloads.indices.contains(index)
        else { return nil }
        return enumCase.payloads[index].type
    case .enumCaseMatch:
        return .bool
    case .identifier(let name):
        guard let type = types[name] else {
            throw TLAError.semantic(
                line: expression.line,
                column: expression.column > 0
                    ? expression.column : nil,
                message: "unknown name '\(name)'"
                    + suggestion(
                        for: name,
                        among: Array(types.keys)
                            + Array(enums.keys)))
        }
        return type
    case .nilLiteral:
        return nil
    case .dictionaryLiteral(let entries):
        guard !entries.isEmpty else { return nil }
        var inferredKeyType: ValueType?
        var accumulatedValueType: ValueType?
        var sawNilValue = false
        var keys: [Value] = []
        for entry in entries {
            let entryKeyType = try inferType(of: entry.key, types: types, enums: enums, operators: operators)
            let entryValueType = try inferType(of: entry.value, types: types, enums: enums, operators: operators)
            if let inferredKeyType, let entryKeyType, inferredKeyType != entryKeyType {
                throw TLAError.semantic(
                    line: entry.key.line,
                    message: "dictionary keys must all have the same type; "
                        + "found \(inferredKeyType.swiftName) and \(entryKeyType.swiftName)"
                )
            }
            if let accumulatedValueType, let entryValueType,
               !equalityCompatible(accumulatedValueType, entryValueType) {
                throw TLAError.semantic(
                    line: entry.value.line,
                    message: "dictionary values must all have the same type; "
                        + "found \(accumulatedValueType.swiftName) and \(entryValueType.swiftName)"
                )
            }
            inferredKeyType = inferredKeyType ?? entryKeyType
            // A nil value makes the value type optional once a wrapped
            // value is seen; all-nil needs an annotation.
            if case .nilLiteral = entry.value.kind {
                sawNilValue = true
            }
            if let entryValueType {
                if let accumulatedValueType,
                   assignmentCompatible(expected: accumulatedValueType, actual: entryValueType) {
                    // keep the wider type
                } else {
                    accumulatedValueType = entryValueType
                }
            }
            switch entry.key.kind {
            case .literal(let keyValue):
                if keys.contains(keyValue) {
                    throw TLAError.semantic(
                        line: entry.key.line,
                        message: "duplicate dictionary key \(keyValue)"
                    )
                }
                keys.append(keyValue)
            default:
                throw TLAError.semantic(
                    line: entry.key.line,
                    message: "dictionary literal keys must be literals or enum cases"
                )
            }
        }
        guard let inferredKeyType else { return nil }
        switch inferredKeyType {
        case .enumeration, .string:
            break
        default:
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "dictionary keys must be an enum or String, found \(inferredKeyType.swiftName)"
            )
        }
        if let accumulatedValueType, case .dictionary = accumulatedValueType {
            throw TLAError.semantic(
                line: expression.line, message: "nested dictionaries are not supported yet"
            )
        }
        if let accumulatedValueType, case .record = accumulatedValueType,
           !accumulatedValueType.isTuple {
            throw TLAError.semantic(
                line: expression.line, message: "nested dictionaries are not supported yet"
            )
        }
        let valueType = accumulatedValueType.map { accumulated in
            sawNilValue && !isOptional(accumulated)
                ? ValueType.optional(accumulated) : accumulated
        }
        return .dictionary(
            key: inferredKeyType,
            value: valueType ?? .optional(.int),
            keys: canonicalKeys(keys, keyType: inferredKeyType)
        )
    case .index(let base, let key):
        let baseType = try inferType(of: base, types: types, enums: enums, operators: operators)
        if case .record(let fields) = baseType {
            // `view["count"]`: a record view's field, at the
            // field's own type. The key is the field name, so
            // it must be a string literal naming a field.
            guard case .literal(.string(let field)) = key.kind else {
                throw TLAError.semantic(
                    line: key.line,
                    message: "a record view's field is read by name, "
                        + "as 'view.count' or 'view[\"count\"]'; "
                        + "the fields are "
                        + fields.map(\.name).joined(separator: ", "))
            }
            guard let found = tupleField(fields, named: field)
            else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "record view has no field '\(field)'; "
                        + "the fields are "
                        + fields.map { $0.label ?? $0.name }
                            .joined(separator: ", "))
            }
            return found.type
        }
        if case .array(let element) = baseType {
            if case .nilLiteral = key.kind {
                throw TLAError.semantic(
                    line: key.line,
                    column: key.column > 0 ? key.column : nil,
                    message: "array index cannot be nil; "
                        + "an index is an Int")
            }
            let indexType = try inferType(of: key, types: types, enums: enums, operators: operators)
            if let indexType, indexType != .int {
                throw TLAError.semantic(
                    line: key.line,
                    message: "array index is \(indexType.swiftName), expected Int"
                )
            }
            return element
        }
        guard case .dictionary(let keyType, let valueType, let keys) = baseType else {
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "subscript requires a dictionary or array, found "
                    + (baseType?.swiftName ?? "an unknown type")
            )
        }
        if case .nilLiteral = key.kind {
            throw TLAError.semantic(
                line: key.line,
                column: key.column > 0 ? key.column : nil,
                message: "dictionary key cannot be nil; "
                    + "the dictionary is keyed by "
                    + "\(keyType.swiftName)")
        }
        let actualKeyType = try inferType(of: key, types: types, enums: enums, operators: operators)
        if let actualKeyType, actualKeyType != keyType {
            throw TLAError.semantic(
                line: key.line,
                message: "dictionary key is \(actualKeyType.swiftName) "
                    + "but the dictionary is keyed by \(keyType.swiftName)"
            )
        }
        if case .literal(let keyValue) = key.kind {
            if !keys.contains(keyValue) {
                throw TLAError.semantic(
                    line: key.line,
                    message: "key \(keyValue) is not in the dictionary's key domain "
                        + "(\(keys.map { "\($0)" }.joined(separator: ", ")))"
                )
            }
        } else if case .string = keyType {
            // A dynamic String key ranges over {"", "a", "b"}, which is
            // not a subset of the dictionary's keys: the read would not
            // be total. Enum keys range over exactly the domain.
            throw TLAError.semantic(
                line: key.line,
                message: "a dynamic String key is not supported; its domain is not "
                    + "a subset of the dictionary's keys. Use an enum key or a literal"
            )
        }
        return valueType
    case .dictionaryUpdate(let base, let key, let value):
        if let baseType = try inferType(
            of: base, types: types, enums: enums, operators: operators) {
            return baseType
        }
        guard let keyType = try inferType(
                of: key, types: types, enums: enums, operators: operators),
              let valueType = try inferType(
                of: value, types: types, enums: enums, operators: operators)
        else { return nil }
        return .dictionary(key: keyType, value: valueType, keys: [])
    case .arrayLiteral(let elements), .setLiteral(let elements):
        guard !elements.isEmpty else { return nil }
        var accumulated: ValueType?
        var sawNilElement = false
        for element in elements {
            if case .nilLiteral = element.kind {
                sawNilElement = true
            }
            let elementType = try inferType(of: element, types: types, enums: enums, operators: operators)
            // Enum literals inferred without the declaration
            // carry only their own case (`allCases` resolves
            // to exactly such a literal); same-name enums are
            // one element type, cases unioned.
            if case .enumeration(let name, let cases) = accumulated,
               case .enumeration(let otherName, let otherCases)
                = elementType,
               name == otherName {
                accumulated = .enumeration(
                    name: name,
                    cases: cases + otherCases.filter {
                        !cases.contains($0)
                    })
                continue
            }
            if let accumulated, let elementType,
               !equalityCompatible(accumulated, elementType) {
                throw TLAError.semantic(
                    line: element.line,
                    message: "collection elements must all have the same type; "
                        + "found \(accumulated.swiftName) and \(elementType.swiftName)"
                )
            }
            if let elementType {
                if let accumulated,
                   assignmentCompatible(expected: accumulated, actual: elementType) {
                    // keep the wider type
                } else {
                    accumulated = elementType
                }
            }
        }
        guard var accumulated else { return nil }
        // `[1, nil]` is `[Int?]`, as in Swift: the nil
        // widens the element type instead of vanishing
        // from inference (which let it fit `[Int]`).
        if sawNilElement, !isOptional(accumulated) {
            accumulated = .optional(accumulated)
        }
        switch accumulated {
        case .dictionary, .array, .set:
            throw TLAError.semantic(
                line: expression.line, message: "nested collections are not supported yet"
            )
        case .record:
            if !accumulated.isTuple {
                throw TLAError.semantic(
                    line: expression.line, message: "nested collections are not supported yet")
            }
        case .int, .bool, .string, .enumeration, .optional:
            break
        }
        if case .setLiteral = expression.kind {
            return .set(element: accumulated)
        }
        return .array(element: accumulated)
    case .tupleLiteral(let elements):
        guard !elements.isEmpty else {
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "the empty tuple '()' is Void; a tuple "
                    + "value needs at least one element")
        }
        var fields: [RecordFieldType] = []
        for (index, element) in elements.enumerated() {
            guard let elementType = try inferType(
                of: element.value, types: types, enums: enums,
                operators: operators)
            else { return nil }
            if case .dictionary = elementType {
                throw TLAError.semantic(
                    line: element.value.line,
                    message: "a tuple element cannot be a "
                        + "dictionary yet; hold it as its own "
                        + "state variable")
            }
            fields.append(RecordFieldType(
                name: "arg\(index + 1)", type: elementType,
                label: element.label))
        }
        return .record(fields: fields)
    case .member(let base, let name):
        // An empty collection literal has no element type to
        // infer, but its count and emptiness are known: a
        // local `var seen: [Int] = []` substituted into a
        // branch that never appended still counts.
        if name == "count" || name == "isEmpty" {
            let isEmptyLiteral: Bool
            switch base.kind {
            case .arrayLiteral(let elements), .setLiteral(let elements):
                isEmptyLiteral = elements.isEmpty
            case .literal(.array(let elements)):
                isEmptyLiteral = elements.isEmpty
            case .literal(.set(let elements)):
                isEmptyLiteral = elements.isEmpty
            default:
                isEmptyLiteral = false
            }
            if isEmptyLiteral {
                return name == "count" ? .int : .bool
            }
        }
        let baseType = try inferType(of: base, types: types, enums: enums, operators: operators)
        if name == "rawValue",
           case .enumeration(let enumName, let cases) = baseType {
            guard let first = cases.first?.rawValue,
                  cases.allSatisfy({ $0.rawValue != nil })
            else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'\(enumName)' has no raw values; "
                        + "declare it 'enum \(enumName): Int' or "
                        + "'enum \(enumName): String' to read "
                        + "'.rawValue'")
            }
            switch first {
            case .int: return .int
            case .string: return .string
            default: return nil
            }
        }
        if case .record(let fields) = baseType {
            // `view.count`: a record view's field, at the
            // field's own type -- a field named `count` is
            // the field, not a collection's count. A tuple
            // element answers to its label and its position
            // as well as its canonical arg field.
            guard let found = tupleField(fields, named: name)
            else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "record view has no field '\(name)'; "
                        + "the fields are "
                        + fields.map { $0.label ?? $0.name }
                            .joined(separator: ", "))
            }
            return found.type
        }
        switch (name, baseType) {
        case ("count", .array), ("count", .set), ("count", .string):
            return .int
        case ("isEmpty", .array), ("isEmpty", .set),
             ("isEmpty", .string):
            return .bool
        case ("first", .array(let element)):
            return .optional(element)
        case ("count", _), ("isEmpty", _), ("first", _):
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "'.\(name)' requires \(name == "first" ? "an array" : "an array, set, or string"), "
                    + "found \(baseType?.swiftName ?? "an unknown type")"
            )
        case ("values", _):
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "'.values' is only supported as the base of "
                    + "'reduce(0, +)' (the dictionary total) or "
                    + "'allSatisfy { $0 >= 0 }'"
            )
        default:
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "member '.\(name)' is not supported; collections support "
                    + ".count, .isEmpty, and .first (arrays), and a "
                    + "record view's fields are read by name, and a "
                    + "string's .count / .isEmpty"
            )
        }
    case .allSatisfy(let base, let predicate):
        // `queue.allSatisfy { $0 >= 0 }` /
        // `pending.allSatisfy { $0 <= 3 }` /
        // `balances.values.allSatisfy { $0 >= 0 }`: an
        // all-elements bound over an integer collection.
        // The predicate is restricted to a linear
        // comparison bound on the element, the shape the
        // proof fragment decides; anything else is refused
        // here rather than reaching the checker unproven.
        guard allSatisfyBoundShape(predicate) != nil else {
            throw TLAError.semantic(
                line: predicate.line,
                message: "'allSatisfy' supports a linear "
                    + "comparison bound on the element, as in "
                    + "'queue.allSatisfy { $0 >= 0 }'")
        }
        if case .member(let inner, "values") = base.kind {
            let innerType = try inferType(
                of: inner, types: types, enums: enums,
                operators: operators)
            guard case .dictionary(_, .int, _) = innerType
            else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'values.allSatisfy' requires a "
                        + "dictionary with Int values, found "
                        + "\(innerType?.swiftName ?? "an unknown type")")
            }
        } else {
            let baseType = try inferType(
                of: base, types: types, enums: enums,
                operators: operators)
            switch baseType {
            case .array(.int), .set(.int):
                break
            default:
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'allSatisfy' requires an [Int] or "
                        + "Set<Int>, found "
                        + "\(baseType?.swiftName ?? "an unknown type")")
            }
        }
        // The bound beside the element is an ordinary Int
        // expression in the enclosing scope.
        var predicateTypes = types
        predicateTypes["$0"] = .int
        _ = try inferType(
            of: predicate, types: predicateTypes, enums: enums,
            operators: operators)
        return .bool
    case .call(let base, let method, let arguments):
        if method == "reduce" {
            // `queue.reduce(0, +)` / `pending.reduce(0, +)` /
            // `balances.values.reduce(0, +)`: the element sum.
            guard arguments.count == 1,
                  case .literal(.int(0)) = arguments[0].kind
            else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "only 'reduce(0, +)' is supported "
                        + "(the element sum)"
                )
            }
            if case .member(let inner, "values") = base.kind {
                let innerType = try inferType(
                    of: inner, types: types, enums: enums,
                    operators: operators)
                guard case .dictionary(_, .int, _) = innerType
                else {
                    throw TLAError.semantic(
                        line: expression.line, column: expression.column > 0 ? expression.column : nil,
                        message: "'values.reduce(0, +)' requires a "
                            + "dictionary with Int values, found "
                            + "\(innerType?.swiftName ?? "an unknown type")"
                    )
                }
                return .int
            }
            let baseType = try inferType(
                of: base, types: types, enums: enums,
                operators: operators)
            switch baseType {
            case .array(.int), .set(.int):
                return .int
            default:
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'reduce(0, +)' requires an [Int] or "
                        + "Set<Int>, found "
                        + "\(baseType?.swiftName ?? "an unknown type")"
                )
            }
        }
        let baseType = try inferType(of: base, types: types, enums: enums, operators: operators)
        // String operations: a string is a sequence of
        // characters, so these read as Len / SubSeq /
        // existential forms in the generated module and
        // evaluate the same way here. The slice methods
        // read as String, where Swift spells them
        // Substring (so `String(label.prefix(2))` and the
        // bare form are the same term).
        if method == "stringify" {
            // Interpolation's conversion, built by the
            // parser and the DSL's `Stringify`.
            guard arguments.isEmpty else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "string interpolation converts one value")
            }
            switch baseType {
            case .int, .bool, .string:
                return .string
            case .enumeration(_, let cases)
                where cases.allSatisfy({ $0.payloads.isEmpty }):
                return .string
            default:
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "string interpolation supports Int, "
                        + "Bool, String, and plain enum cases, found "
                        + "\(baseType?.swiftName ?? "an unknown type"); "
                        + "convert the value explicitly first")
            }
        }
        if ["hasPrefix", "hasSuffix", "prefix", "suffix",
            "dropFirst", "dropLast", "uppercased",
            "lowercased"].contains(method)
            || (method == "contains" && baseType == .string) {
            guard baseType == .string else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'\(method)' requires a string, found "
                        + "\(baseType?.swiftName ?? "an unknown type")")
            }
            switch method {
            case "hasPrefix", "hasSuffix", "contains":
                guard arguments.count == 1 else {
                    throw TLAError.semantic(
                        line: expression.line, column: expression.column > 0 ? expression.column : nil,
                        message: "'\(method)' takes 1 argument, "
                            + "found \(arguments.count)")
                }
                if case .nilLiteral = arguments[0].kind {
                    throw TLAError.semantic(
                        line: arguments[0].line,
                        column: arguments[0].column > 0
                            ? arguments[0].column : nil,
                        message: "'\(method)' argument cannot "
                            + "be nil; it is a String")
                }
                let argumentType = try inferType(
                    of: arguments[0], types: types, enums: enums,
                    operators: operators)
                if let argumentType, argumentType != .string {
                    throw TLAError.semantic(
                        line: arguments[0].line,
                        message: "'\(method)' argument is "
                            + "\(argumentType.swiftName), expected String")
                }
                return .bool
            case "prefix", "suffix":
                guard arguments.count == 1 else {
                    throw TLAError.semantic(
                        line: expression.line, column: expression.column > 0 ? expression.column : nil,
                        message: "'\(method)' takes 1 argument, "
                            + "found \(arguments.count)")
                }
                if case .nilLiteral = arguments[0].kind {
                    throw TLAError.semantic(
                        line: arguments[0].line,
                        column: arguments[0].column > 0
                            ? arguments[0].column : nil,
                        message: "'\(method)' argument cannot "
                            + "be nil; it is an Int")
                }
                let argumentType = try inferType(
                    of: arguments[0], types: types, enums: enums,
                    operators: operators)
                if let argumentType, argumentType != .int {
                    throw TLAError.semantic(
                        line: arguments[0].line,
                        message: "'\(method)' argument is "
                            + "\(argumentType.swiftName), expected Int")
                }
                return .string
            case "dropFirst", "dropLast":
                guard arguments.count <= 1 else {
                    throw TLAError.semantic(
                        line: expression.line, column: expression.column > 0 ? expression.column : nil,
                        message: "'\(method)' takes at most 1 "
                            + "argument, found \(arguments.count)")
                }
                if let argument = arguments.first {
                    let argumentType = try inferType(
                        of: argument, types: types, enums: enums,
                        operators: operators)
                    if let argumentType, argumentType != .int {
                        throw TLAError.semantic(
                            line: argument.line,
                            message: "'\(method)' argument is "
                                + "\(argumentType.swiftName), expected Int")
                    }
                }
                return .string
            default: // uppercased / lowercased
                guard arguments.isEmpty else {
                    throw TLAError.semantic(
                        line: expression.line, column: expression.column > 0 ? expression.column : nil,
                        message: "'\(method)' takes no arguments, "
                            + "found \(arguments.count)")
                }
                return .string
            }
        }
        switch method {
        case "contains":
            let elementType: ValueType
            switch baseType {
            case .array(let element), .set(let element):
                elementType = element
            default:
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'contains' requires an array or set, "
                        + "found \(baseType?.swiftName ?? "an unknown type")"
                )
            }
            guard arguments.count == 1 else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'contains' takes 1 argument, found \(arguments.count)"
                )
            }
            if case .nilLiteral = arguments[0].kind,
               !isOptional(elementType) {
                throw TLAError.semantic(
                    line: arguments[0].line,
                    column: arguments[0].column > 0
                        ? arguments[0].column : nil,
                    message: "'contains' argument cannot be nil; "
                        + "the collection holds "
                        + "\(elementType.swiftName)")
            }
            let argumentType = try inferType(of: arguments[0], types: types, enums: enums, operators: operators)
            // Assignment compatibility, not equality: an
            // `Int?` does not fit `[Int].contains`, while
            // the wrapped `Int` fits `[Int?].contains`.
            if let argumentType,
               !assignmentCompatible(
                   expected: elementType, actual: argumentType) {
                throw TLAError.semantic(
                    line: arguments[0].line,
                    column: arguments[0].column > 0
                        ? arguments[0].column : nil,
                    message: "'contains' argument is \(argumentType.swiftName) "
                        + "but the collection holds \(elementType.swiftName)"
                )
            }
            return .bool
        case "append", "removeFirst", "insert", "remove":
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "'\(method)' is only supported as a statement on a state "
                    + "variable; its return value is not supported "
                    + "(read .first / .contains first)"
            )
        default:
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "method '\(method)' is not supported; collections support "
                    + "append, removeFirst, insert, remove, contains, "
                    + "reduce(0, +), and allSatisfy { $0 >= 0 }"
            )
        }
    case .append(let base, let element):
        if let baseType = try inferType(
            of: base, types: types, enums: enums, operators: operators) {
            return baseType
        }
        // An empty literal base carries no element type; the
        // appended element does.
        return try inferType(
            of: element, types: types, enums: enums, operators: operators
        ).map { .array(element: $0) }
    case .tail(let base):
        return try inferType(of: base, types: types, enums: enums, operators: operators)
    case .arrayUpdate(let base, _, let value):
        if let baseType = try inferType(
            of: base, types: types, enums: enums, operators: operators) {
            return baseType
        }
        return try inferType(
            of: value, types: types, enums: enums, operators: operators
        ).map { .array(element: $0) }
    case .setInsert(let base, let element), .setRemove(let base, let element):
        if let baseType = try inferType(
            of: base, types: types, enums: enums, operators: operators) {
            return baseType
        }
        return try inferType(
            of: element, types: types, enums: enums, operators: operators
        ).map { .set(element: $0) }
    case .coalesce(let left, let right):
        let leftType = try inferType(of: left, types: types, enums: enums, operators: operators)
        let rightType = try inferType(of: right, types: types, enums: enums, operators: operators)
        if let leftType {
            guard case .optional(let wrapped) = leftType else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'??' requires an optional on the left, found \(leftType.swiftName)"
                )
            }
            if let rightType, !assignmentCompatible(expected: wrapped, actual: rightType),
               !assignmentCompatible(expected: .optional(wrapped), actual: rightType) {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'??' default is \(rightType.swiftName) "
                        + "but the optional wraps \(wrapped.swiftName)"
                )
            }
            if case .nilLiteral = right.kind {
                // `maybe ?? nil` is still optional.
                return .optional(wrapped)
            }
            return rightType.flatMap { assignmentCompatible(expected: .optional(wrapped), actual: $0) && $0 != wrapped ? $0 : wrapped } ?? wrapped
        }
        return rightType
    case .unwrap(let inner):
        let innerType = try inferType(of: inner, types: types, enums: enums, operators: operators)
        if case .optional(let wrapped) = innerType {
            return wrapped
        }
        return innerType
    case .conditional(let condition, let thenExpr, let elseExpr):
        let conditionType = try inferType(
            of: condition, types: types, enums: enums, operators: operators
        )
        if case .nilLiteral = condition.kind {
            throw TLAError.semantic(
                line: condition.line, column: condition.column > 0 ? condition.column : nil,
                message: "ternary condition must be Bool, found nil"
            )
        }
        if let conditionType, conditionType != .bool {
            throw TLAError.semantic(
                line: condition.line, column: condition.column > 0 ? condition.column : nil,
                message: "ternary condition must be Bool, found \(conditionType.swiftName)"
            )
        }
        let thenType = try inferType(of: thenExpr, types: types, enums: enums, operators: operators)
        let elseType = try inferType(of: elseExpr, types: types, enums: enums, operators: operators)
        // A nil branch makes the result optional, as in
        // Swift, instead of vanishing from inference.
        if case .nilLiteral = thenExpr.kind, let elseType {
            return isOptional(elseType) ? elseType : .optional(elseType)
        }
        if case .nilLiteral = elseExpr.kind, let thenType {
            return isOptional(thenType) ? thenType : .optional(thenType)
        }
        if let thenType, let elseType {
            if assignmentCompatible(expected: thenType, actual: elseType) { return thenType }
            if assignmentCompatible(expected: elseType, actual: thenType) { return elseType }
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "ternary branches must have the same type; "
                    + "found \(thenType.swiftName) and \(elseType.swiftName)"
            )
        }
        return thenType ?? elseType
    case .functionCall(let name, let arguments):
        if let enumDecl = enums[name],
           arguments.count == 1,
           arguments[0].label == "rawValue" {
            let enumType = try enumValueType(enumDecl, enums: enums)
            guard case .enumeration(_, let cases) = enumType,
                  cases.allSatisfy({ $0.rawValue != nil })
            else {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "'\(name)' has no raw values, so "
                        + "'\(name)(rawValue:)' does not exist")
            }
            return .optional(enumType)
        }
        guard let signature = operators[name] else {
            throw TLAError.semantic(
                line: expression.line,
                column: expression.column > 0
                    ? expression.column : nil,
                message: "unknown function '\(name)'"
                    + suggestion(
                        for: name, among: Array(operators.keys))
                    + "; only pure helpers declared "
                    + "in the model may be called from an expression "
                    + "(actions cannot be called)"
            )
        }
        guard arguments.count == signature.parameters.count else {
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "'\(name)' takes \(signature.parameters.count) argument(s), "
                    + "found \(arguments.count)"
            )
        }
        for (argument, parameter) in zip(arguments, signature.parameters) {
            if argument.label != parameter.label {
                let expectedLabel = parameter.label.map { "'\($0):'" } ?? "no label"
                let foundLabel = argument.label.map { "'\($0):'" } ?? "no label"
                throw TLAError.semantic(
                    line: argument.value.line,
                    message: "argument to '\(name)' must use \(expectedLabel), "
                        + "found \(foundLabel)"
                )
            }
            let argumentType = try inferType(
                of: argument.value, types: types, enums: enums, operators: operators
            )
            if let argumentType,
               !assignmentCompatible(expected: parameter.type, actual: argumentType) {
                throw TLAError.semantic(
                    line: argument.value.line,
                    message: "argument '\(parameter.name)' of '\(name)' is "
                        + "\(argumentType.swiftName), expected \(parameter.type.swiftName)"
                )
            }
            if case .nilLiteral = argument.value.kind, !isOptional(parameter.type) {
                throw TLAError.semantic(
                    line: argument.value.line,
                    message: "argument '\(parameter.name)' of '\(name)' cannot be nil; "
                        + "its type is \(parameter.type.swiftName)"
                )
            }
        }
        return signature.returnType
    case .unary(.not, let inner):
        if case .nilLiteral = inner.kind {
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "'!' requires Bool, found nil"
            )
        }
        let innerType = try inferType(of: inner, types: types, enums: enums, operators: operators)
        if let innerType, innerType != .bool {
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "'!' requires Bool, found \(innerType.swiftName)"
            )
        }
        return .bool
    case .unary(.negate, let inner):
        if case .nilLiteral = inner.kind {
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "unary '-' requires Int, found nil"
            )
        }
        let innerType = try inferType(of: inner, types: types, enums: enums, operators: operators)
        if let innerType, innerType != .int {
            throw TLAError.semantic(
                line: expression.line, column: expression.column > 0 ? expression.column : nil,
                message: "unary '-' requires Int, found \(innerType.swiftName)"
            )
        }
        return .int
    case .binary(let binaryOperator, let left, let right):
        let leftType = try inferType(of: left, types: types, enums: enums, operators: operators)
        let rightType = try inferType(of: right, types: types, enums: enums, operators: operators)
        func require(_ expected: ValueType, _ symbol: String) throws(TLAError) {
            // A bare nil infers as unknown, so it needs
            // its own check: `count + nil` is a type
            // error, not a crash at check time.
            for operand in [left, right] {
                if case .nilLiteral = operand.kind {
                    throw TLAError.semantic(
                        line: operand.line,
                        column: operand.column > 0
                            ? operand.column : nil,
                        message: "'\(symbol)' requires "
                            + "\(expected.swiftName), found nil"
                    )
                }
            }
            for type in [leftType, rightType] {
                if let type, type != expected {
                    throw TLAError.semantic(
                        line: expression.line, column: expression.column > 0 ? expression.column : nil,
                        message: "'\(symbol)' requires \(expected.swiftName), found \(type.swiftName)"
                    )
                }
            }
        }
        switch binaryOperator {
        case .and:
            try require(.bool, "&&")
            return .bool
        case .or:
            try require(.bool, "||")
            return .bool
        case .add:
            if leftType == .string || rightType == .string {
                try require(.string, "+")
                return .string
            }
            try require(.int, "+")
            return .int
        case .subtract:
            try require(.int, "-")
            return .int
        case .multiply:
            try require(.int, "*")
            return .int
        case .divide:
            try require(.int, "/")
            return .int
        case .remainder:
            try require(.int, "%")
            return .int
        case .less, .lessOrEqual, .greater, .greaterOrEqual:
            try require(.int, "comparison")
            return .bool
        case .equal, .notEqual:
            // A set variable does not compare with an
            // array variable; only the literal spelling
            // (`seen == [.a, .b]`) is a set comparison,
            // as Swift spells set literals as array
            // literals.
            func isLiteral(_ expr: Expr) -> Bool {
                switch expr.kind {
                case .arrayLiteral, .setLiteral: return true
                default: return false
                }
            }
            let setArrayMix: Bool = {
                switch (leftType, rightType) {
                case (.set, .array), (.array, .set):
                    return true
                default:
                    return false
                }
            }()
            if setArrayMix, !isLiteral(left), !isLiteral(right),
               let leftType, let rightType {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "cannot compare \(leftType.swiftName) with \(rightType.swiftName)"
                )
            }
            if let leftType, let rightType, !equalityCompatible(leftType, rightType) {
                throw TLAError.semantic(
                    line: expression.line, column: expression.column > 0 ? expression.column : nil,
                    message: "cannot compare \(leftType.swiftName) with \(rightType.swiftName)"
                )
            }
            return .bool
        case .implies, .iff, .membership, .notMembership, .subsetEq, .subBag:
            return .bool
        case .power:
            try require(.int, "^")
            return .int
        case .tlaDivide, .tlaRemainder:
            try require(.int, "\\div")
            return .int
        case .union, .intersect, .setMinus, .range, .product, .concat,
             .singletonFunction, .functionMerge, .bagCup, .bagDiff:
            return leftType
        }
    case .unary(.domain, _), .unary(.subset, _), .unary(.unionSet, _):
        return nil
    case .quantified, .setBuilder, .functionConstructor, .functionSet, .recordSet, .except, .tlaIndex, .choose, .letIn, .prime, .unchanged, .always, .eventually, .leadsTo, .actionBox, .actionDiamond, .fairness, .trap, .lambda, .enabled, .label, .subexpression, .subexpressionApply, .actionCompose:
        return nil
    }
}

/// Evaluates an expression. The dispatch is split into one
/// function per expression family on purpose: a single giant switch
/// gives every recursive call a huge stack frame in unoptimised
/// builds, and a long conjunction then overflows the small
/// cooperative-thread stack on macOS after about a dozen conjuncts.
func evaluate(
    _ expression: borrowing Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int = 0,
    variables: borrowing [String] = []
) throws(TLAError) -> Value {
    // A closed-constant set construction (the
    // neighbour-offset product and `{2, 3}` in
    // GameOfLife's `score`, re-evaluated per cell
    // per state) memoises its value on the node:
    // eligibility is the closed-constant check the
    // operator memo uses, and a hit requires every
    // relevant name to still resolve to the same
    // definition box and read clean in the
    // environment, so a shadowing binder or LET
    // never reads the cached value (slice 142).
    if expression.isClosedConstantCandidate,
       operators.hasConstantNames {
        return try evaluateClosedConstantCandidate(
            expression, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables)
    }
    return try evaluateDispatch(
        expression, environment: &environment,
        operators: &operators, depth: depth,
        variables: variables)
}

private func evaluateClosedConstantCandidate(
    _ expression: borrowing Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value {
    // Lock-free hints first (slice 148): an
    // ineligible plan never changes, and a
    // ready value's plan has no relevant
    // names to revalidate.
    if expression.isClosedIneligible {
        return try evaluateDispatch(
            expression, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables)
    }
    if let ready = expression.closedReadyValueIfReady() {
        return ready
    }
    if let cache = expression.closedConstantCache() {
        guard cache.eligible else {
            return try evaluateDispatch(
                expression, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
        }
        let planMatches = cache.relevant.allSatisfy {
            entry in
            operators.box(id: entry.id).map {
                ObjectIdentifier($0)
            } == entry.box
        }
        let clean = cache.relevant.allSatisfy { entry in
            guard let value = environment.value(
                forID: entry.id)
            else { return true }
            guard let constant = entry.constant
            else { return false }
            return value == constant
        }
        if planMatches, clean, let value = cache.value {
            return value
        }
        let result = try evaluateDispatch(
            expression, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables)
        if planMatches, clean, cache.value == nil,
           closedConstantValueCacheable(result) {
            var stored = cache
            stored.value = result
            expression.storeClosedConstantCache(stored)
        }
        return result
    }
    // First evaluation in a table that knows its
    // constants: decide eligibility once. A node
    // first read where a relevant name resolves
    // differently (a LET shadow) keeps that plan
    // and simply misses elsewhere, as the
    // state-memo plan does.
    let eligible = operators.constantNames.map {
        isClosedConstantExpression(
            copy expression, bound: [],
            operators: copy operators,
            constantNames: $0,
            variables: copy variables,
            visited: [])
    } ?? false
    let relevant: [(
        id: Int, constant: Value?,
        box: ObjectIdentifier?
    )] = eligible
        ? memoisationRelevantNames(
            copy expression, bound: [],
            operators: copy operators
        ).map { entry in
            (
                id: entry.id,
                constant: entry.constant,
                box: operators.box(id: entry.id).map {
                    ObjectIdentifier($0)
                })
        }
        : []
    let clean = relevant.allSatisfy { entry in
        guard let value = environment.value(forID: entry.id)
        else { return true }
        guard let constant = entry.constant else {
            return false
        }
        return value == constant
    }
    let result = try evaluateDispatch(
        expression, environment: &environment,
        operators: &operators, depth: depth,
        variables: variables)
    expression.storeClosedConstantCache(
        Expr.ClosedConstantCache(
            relevant: relevant, eligible: eligible,
            value: eligible && clean
                && closedConstantValueCacheable(result)
                ? result : nil))
    return result
}

/// A domain-sized closed value (the 65,536
/// functions of `[Pos -> BOOLEAN]`, enumerated
/// once while solving Init) is not retained on
/// its node for the life of the model.
private func closedConstantValueCacheable(
    _ value: borrowing Value
) -> Bool {
    switch value {
    case .set(let elements):
        return elements.count <= 8192
    case .dictionary(let entries):
        return entries.count <= 8192
    case .array(let elements):
        return elements.count <= 8192
    default:
        return true
    }
}

private func evaluateDispatch(
    _ expression: borrowing Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int = 0,
    variables: borrowing [String] = []
) throws(TLAError) -> Value {
    switch expression.kind {
    case .literal(_), .identifier(_), .memberAccess(_, _), .nilLiteral, .dictionaryLiteral(_), .arrayLiteral(_), .setLiteral(_), .tupleLiteral(_), .member(_, _), .call(_, _, _), .append(_, _), .tail(_), .arrayUpdate(_, _, _), .setInsert(_, _), .setRemove(_, _), .index(_, _), .dictionaryUpdate(_, _, _), .coalesce(_, _), .unwrap(_), .conditional(_, _, _), .allSatisfy(_, _), .enumCase(_, _, _), .enumPayload(_, _, _), .enumCaseMatch(_, _, _):
        return try evaluatePrimary(
            expression, environment: &environment,
            operators: &operators, depth: depth, variables: variables
        )
    case .functionCall(_, _), .quantified(_, _, _), .setBuilder(_, _, _), .functionConstructor(_, _), .functionSet(_, _), .recordSet(_):
        return try evaluateCallAndSet(
            expression, environment: &environment,
            operators: &operators, depth: depth, variables: variables
        )
    case .except(_, _), .tlaIndex(_, _), .choose(_, _), .letIn(_, _), .prime(_), .enabled(_), .unchanged(_), .always(_), .eventually(_), .leadsTo(_, _), .actionBox(_, _, _), .actionDiamond(_, _), .fairness(_, _, _), .trap(_), .lambda(_, _), .label(_, _), .subexpression(_, _), .subexpressionApply(_, _), .actionCompose(_, _):
        return try evaluateExceptAndControl(
            expression, environment: &environment,
            operators: &operators, depth: depth, variables: variables
        )
    case .unary(_, _):
        return try evaluateUnary(
            expression, environment: &environment,
            operators: &operators, depth: depth, variables: variables
        )
    case .binary(_, _, _):
        return try evaluateBinary(
            expression, environment: &environment,
            operators: &operators, depth: depth, variables: variables
        )
    }
}

/// Owned-environment convenience for non-hot callers
/// (analysis-time constant evaluation, tests): copies the
/// environment and operator table into mutable locals and
/// forwards to the trail-based evaluator.
func evaluate(
    _ expression: Expr,
    environment: Environment,
    operators: OperatorTable = [:],
    depth: Int = 0,
    variables: [String] = []
) throws(TLAError) -> Value {
    var environment = environment
    var operators = operators
    return try evaluate(
        expression, environment: &environment,
        operators: &operators, depth: depth, variables: variables)
}

/// Evaluates an operator's expression with its captured
/// operator and environment bindings installed (see
/// `AnalyzedOperator.capturedOperators`), restoring the
/// caller's bindings on exit.
private func evaluateCaptured(
    _ analyzedOperator: borrowing AnalyzedOperator,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value {
    if analyzedOperator.capturedOperators.isEmpty,
       analyzedOperator.capturedEnvironment.isEmpty {
        return try evaluate(
            analyzedOperator.expression, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
    }
    let installedEnvironment = environment.install(
        analyzedOperator.capturedEnvironment)
    let installedOperators = operators.install(
        analyzedOperator.capturedOperators)
    defer {
        environment.restoreInstalled(installedEnvironment)
        operators.restoreInstalled(installedOperators)
    }
    return try evaluate(
        analyzedOperator.expression, environment: &environment,
        operators: &operators, depth: depth, variables: variables)
}

/// `evaluateCaptured` for a boxed operator,
/// reading the box's cached call-path fields:
/// passing `box.value` copied the whole operator
/// struct per identifier read and lazy
/// application (slice 144).
private func evaluateCaptured(
    _ box: borrowing OperatorBox,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value {
    if !box.hasCaptures {
        return try evaluate(
            box.expression, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables)
    }
    let installedEnvironment = environment.install(
        box.capturedEnvironment)
    let installedOperators = operators.install(
        box.capturedOperators)
    defer {
        environment.restoreInstalled(installedEnvironment)
        operators.restoreInstalled(installedOperators)
    }
    return try evaluate(
        box.expression, environment: &environment,
        operators: &operators, depth: depth,
        variables: variables)
}

/// Whether a parameterless operator's value depends
/// only on constants: pure (no runtime-observing or
/// side-effecting names, no primes/temporal forms) and
/// closed (every free name is a constant, a binder, or
/// another such operator). Such a value is memoised in
/// its OperatorBox: EWD998ChanID's RingOfNodes is a
/// CHOOSE over 3,125 functions read repeatedly while
/// solving Init, and re-evaluating it per read timed
/// the model out. A recursive reference counts as
/// closed when the rest is (nat2node's function
/// constructor reads itself at a smaller index); the
/// first evaluation still has to terminate and succeed
/// before anything is cached, so errors and divergence
/// behave as before.
private func isClosedConstantOperator(
    _ box: borrowing OperatorBox, operators: OperatorTable,
    constantNames: Set<String>, variables: [String],
    visited: Set<String> = []
) -> Bool {
    if let eligibility = box.eligibility() {
        return eligibility
    }
    let analyzedOperator = box.value
    guard analyzedOperator.parameters.isEmpty,
          analyzedOperator.operatorParameters.isEmpty,
          analyzedOperator.capturedOperators.isEmpty,
          analyzedOperator.capturedEnvironment.isEmpty
    else {
        box.storeEligibility(false)
        return false
    }
    let eligible = isClosedConstantExpression(
        analyzedOperator.expression, bound: [],
        operators: operators, constantNames: constantNames,
        variables: variables,
        visited: visited.union([analyzedOperator.name]))
    if eligible {
        box.storeRelevantNames(
            memoisationRelevantNames(
                analyzedOperator.expression, bound: [],
                operators: operators),
            call: false)
    }
    box.storeEligibility(eligible)
    return eligible
}

/// Whether a body is straight-line and small enough
/// that evaluating it is cheaper than the call
/// memo's locks and argument hashing (MCCRDT's LET
/// `Max(a, b) == IF a > b THEN a ELSE b`, called per
/// node pair per successor; slice 143). Any call,
/// binder, constructor, or index can hide real work
/// (a referenced definition, a domain enumeration,
/// a function lookup), so those bodies stay
/// memoised; a long straight-line body does too.
private func isCheapStraightLineBody(_ body: Expr) -> Bool {
    var remaining = 16
    var stack = [body]
    while let expression = stack.popLast() {
        remaining -= 1
        if remaining < 0 { return false }
        switch expression.kind {
        case .functionCall, .call, .quantified,
             .setBuilder, .functionConstructor,
             .functionSet, .recordSet, .choose,
             .letIn, .except, .tlaIndex, .index,
             .dictionaryUpdate, .arrayUpdate,
             .append, .setInsert, .setRemove,
             .allSatisfy, .lambda, .enabled,
             .prime, .unchanged, .always,
             .eventually, .leadsTo, .actionBox,
             .actionDiamond, .fairness, .trap,
             .subexpression, .subexpressionApply,
             .actionCompose:
            return false
        default:
            break
        }
        _ = forEachExpressionChild(of: expression) { child in
            stack.append(copy child)
            return true
        }
    }
    return true
}

/// Whether an operator call's value depends only on
/// its arguments and constants, so it can memoise by
/// argument values.
private func isPureOperatorCall(
    _ box: borrowing OperatorBox, operators: OperatorTable,
    variables: [String]
) -> Bool {
    if let eligibility = box.callEligibilityValue() {
        return eligibility
    }
    let analyzedOperator = box.value
    let eligible = !analyzedOperator.parameters.isEmpty
        && analyzedOperator.operatorParameters.isEmpty
        && analyzedOperator.capturedOperators.isEmpty
        && analyzedOperator.capturedEnvironment.isEmpty
        && !isCheapStraightLineBody(analyzedOperator.expression)
        && operators.constantNames.map { constantNames in
            isClosedConstantExpression(
                analyzedOperator.expression,
                bound: Set(analyzedOperator.parameters.map(\.name)),
                operators: operators,
                constantNames: constantNames,
                variables: variables,
                visited: [analyzedOperator.name])
        } ?? false
    if eligible {
        box.storeRelevantNames(
            memoisationRelevantNames(
                analyzedOperator.expression,
                bound: Set(
                    analyzedOperator.parameters.map(\.name)),
                operators: operators),
            call: true)
    }
    box.storeCallEligibility(eligible)
    return eligible
}

/// The state-memo plan for a parameterised operator
/// (slice 136): the free names its body transitively
/// reads, each with the definition box it resolved to
/// here, when the body is pure -- no impure names, no
/// primes or temporal forms, no caller-supplied
/// operator parameters or captures -- so its value is
/// a function of its arguments and those names'
/// environment values alone. Nil when ineligible.
/// Decided once per box; a later table resolving a
/// planned name to a different box simply does not
/// use the cache (see the call path), so a LET shadow
/// can never be served a value computed under another
/// definition. Parameterless operators are excluded:
/// their repeated reads within a scope are the LET
/// first-value cache's job, and an invariant read once
/// per new state would pay the key fingerprint for no
/// hit.
func stateMemoPlan(
    _ box: borrowing OperatorBox, operators: OperatorTable
) -> [(id: Int, box: ObjectIdentifier?)]? {
    if let stored = box.storedStateMemoPlan() {
        return stored
    }
    let analyzedOperator = box.value
    let plan: [(id: Int, box: ObjectIdentifier?)]?
    if analyzedOperator.parameters.isEmpty
        || !analyzedOperator.operatorParameters.isEmpty
        || !analyzedOperator.capturedOperators.isEmpty
        || !analyzedOperator.capturedEnvironment.isEmpty
        || !isStateMemoisableExpression(
            analyzedOperator.expression,
            bound: Set(analyzedOperator.parameters.map(\.name)),
            operators: operators,
            visited: [analyzedOperator.name])
    {
        plan = nil
    } else {
        plan = memoisationRelevantNames(
            analyzedOperator.expression,
            bound: Set(analyzedOperator.parameters.map(\.name)),
            operators: operators
        ).map { entry in
            (
                id: entry.id,
                box: operators.box(id: entry.id).map {
                    ObjectIdentifier($0)
                }
            )
        }
    }
    box.storeStateMemoPlan(plan)
    return plan
}

/// Whether an expression's value is a pure function of
/// the environment values of its free names: the
/// closed-constant check with state reads allowed.
/// A referenced definition is checked through, modulo
/// its parameters; an operator parameter of a
/// referenced definition is supplied at the call site
/// inside the body (a LAMBDA, checked as a child), so
/// it is pure exactly when that argument is, as with
/// LET operators. Captured bindings are refused: they
/// resolve names outside the table this walk reads.
private func isStateMemoisableExpression(
    _ expression: Expr, bound: Set<String>,
    operators: OperatorTable, visited: Set<String>,
    boundOperators: Set<String> = []
) -> Bool {
    func memoisable(
        _ expr: Expr, bound: Set<String> = bound,
        boundOperators: Set<String> = boundOperators
    ) -> Bool {
        isStateMemoisableExpression(
            expr, bound: bound, operators: operators,
            visited: visited, boundOperators: boundOperators)
    }
    switch expression.kind {
    case .literal, .nilLiteral, .memberAccess:
        return true
    case .identifier(let name):
        if bound.contains(name) { return true }
        let plain = name.split(separator: "!").last
            .map(String.init) ?? name
        if memoisationImpureNames.contains(plain)
            || plain == "IOEnv"
        {
            return false
        }
        if visited.contains(name) { return true }
        guard let referenced = operators.box(name: name)
        else { return true }
        guard referenced.value.parameters.isEmpty,
              referenced.value.operatorParameters.isEmpty,
              referenced.value.capturedOperators.isEmpty,
              referenced.value.capturedEnvironment.isEmpty
        else { return false }
        return isStateMemoisableExpression(
            referenced.value.expression, bound: [],
            operators: operators,
            visited: visited.union([name]))
    case .functionCall(let name, let arguments):
        let plain = name.split(separator: "!").last
            .map(String.init) ?? name
        if memoisationImpureNames.contains(plain) {
            return false
        }
        if bound.contains(name) {
            return boundOperators.contains(name)
                && arguments.allSatisfy { memoisable($0.value) }
        }
        if let referenced = operators.box(name: name) {
            guard referenced.value.capturedOperators.isEmpty,
                  referenced.value.capturedEnvironment.isEmpty
            else { return false }
            if !visited.contains(name),
               !isStateMemoisableExpression(
                   referenced.value.expression,
                   bound: Set(
                       referenced.value.parameters.map(\.name)),
                   operators: operators,
                   visited: visited.union([name]),
                   boundOperators: Set(
                       referenced.value.operatorParameters.keys))
            {
                return false
            }
        }
        return arguments.allSatisfy { memoisable($0.value) }
    case .quantified(_, let binders, let body),
         .functionConstructor(let binders, let body):
        return binders.allSatisfy { memoisable($0.domain) }
            && memoisable(
                body,
                bound: bound.union(binders.flatMap(\.boundNames)),
                boundOperators: boundOperators.subtracting(
                    binders.flatMap(\.boundNames)))
    case .setBuilder(let element, let binders, let predicate):
        let inner = bound.union(binders.flatMap(\.boundNames))
        let innerOperators = boundOperators.subtracting(
            binders.flatMap(\.boundNames))
        return binders.allSatisfy { memoisable($0.domain) }
            && memoisable(
                element, bound: inner,
                boundOperators: innerOperators)
            && (predicate.map {
                memoisable(
                    $0, bound: inner,
                    boundOperators: innerOperators)
            } ?? true)
    case .choose(let binder, let body):
        return memoisable(binder.domain)
            && memoisable(
                body, bound: bound.union(binder.boundNames),
                boundOperators: boundOperators.subtracting(
                    binder.boundNames))
    case .letIn(let bindings, let body):
        let names = bound.union(bindings.map(\.name))
        let letOperators = boundOperators.union(
            bindings.filter { !$0.parameters.isEmpty }
                .map(\.name))
        return bindings.allSatisfy { binding in
            isStateMemoisableExpression(
                binding.value,
                bound: names.union(binding.parameters),
                operators: operators, visited: visited,
                boundOperators: letOperators
                    .union(binding.operatorParameters.keys)
                    .subtracting(binding.parameters.filter {
                        binding.operatorParameters[$0] == nil
                    }))
        } && memoisable(
            body, bound: names, boundOperators: letOperators)
    case .lambda(let parameters, let body):
        return memoisable(
            body, bound: bound.union(parameters),
            boundOperators: boundOperators.subtracting(parameters))
    case .prime, .unchanged, .enabled, .always, .eventually,
         .leadsTo, .actionBox, .actionDiamond, .fairness,
         .trap, .subexpression, .subexpressionApply,
         .actionCompose:
        return false
    default:
        return expressionChildren(of: expression).allSatisfy {
            memoisable($0)
        }
    }
}

/// The free names a memoised operator body depends on,
/// transitively through definitions, each with the
/// constant value it must read as in the environment
/// (nil when it must be unbound there: a definition
/// name, Nat, and the like).
private func memoisationRelevantNames(
    _ expression: Expr, bound: Set<String>,
    operators: OperatorTable
) -> [(id: Int, constant: Value?)] {
    var names: Set<String> = []
    func walk(
        _ expr: Expr, bound: Set<String>, visited: Set<String>
    ) {
        switch expr.kind {
        case .identifier(let name):
            guard !bound.contains(name) else { return }
            names.insert(name)
            if operators.constantValues?[name] == nil,
               !visited.contains(name),
               let definition = operators[name],
               definition.parameters.isEmpty {
                walk(
                    definition.expression, bound: [],
                    visited: visited.union([name]))
            }
        case .functionCall(let name, let arguments):
            for argument in arguments {
                walk(argument.value, bound: bound, visited: visited)
            }
            guard !bound.contains(name) else { return }
            names.insert(name)
            // Expand through operator parameters too
            // (slice 136): the callee body may read state
            // beside its operator argument (ChooseOne's
            // shape), and the state-memo key must name
            // those reads. The operator parameter itself
            // is bound in the expansion, so it is not
            // inserted; the supplied argument was walked
            // above.
            if !visited.contains(name),
               let definition = operators[name],
               definition.parameters.count == arguments.count {
                walk(
                    definition.expression,
                    bound: Set(definition.parameters.map(\.name)),
                    visited: visited.union([name]))
            }
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            var inner = bound
            for binder in binders {
                walk(binder.domain, bound: inner, visited: visited)
                inner.formUnion(binder.boundNames)
            }
            walk(body, bound: inner, visited: visited)
        case .setBuilder(let element, let binders, let predicate):
            var inner = bound
            for binder in binders {
                walk(binder.domain, bound: inner, visited: visited)
                inner.formUnion(binder.boundNames)
            }
            walk(element, bound: inner, visited: visited)
            if let predicate {
                walk(predicate, bound: inner, visited: visited)
            }
        case .choose(let binder, let body):
            walk(binder.domain, bound: bound, visited: visited)
            walk(
                body, bound: bound.union(binder.boundNames),
                visited: visited)
        case .letIn(let bindings, let body):
            let inner = bound.union(bindings.map(\.name))
            for binding in bindings {
                walk(
                    binding.value,
                    bound: inner.union(binding.parameters),
                    visited: visited)
            }
            walk(body, bound: inner, visited: visited)
        case .lambda(let parameters, let body):
            walk(
                body, bound: bound.union(parameters),
                visited: visited)
        case .except(let base, let updates):
            walk(base, bound: bound, visited: visited)
            for update in updates {
                for component in update.path {
                    if case .key(let key) = component {
                        walk(key, bound: bound, visited: visited)
                    }
                }
                walk(
                    update.value, bound: bound.union(["@"]),
                    visited: visited)
            }
        case .allSatisfy(let base, let predicate):
            walk(base, bound: bound, visited: visited)
            walk(
                predicate, bound: bound.union(["$0"]),
                visited: visited)
        default:
            for child in expressionChildren(of: expr) {
                walk(child, bound: bound, visited: visited)
            }
        }
    }
    walk(expression, bound: bound, visited: [])
    return names.map {
        (id: NameInterner.id(for: $0),
         constant: operators.constantValues?[$0])
    }
}

/// Whether the environment reads every relevant name
/// as the memoised value expects: constants at their
/// constant values, definition names unbound. A binder
/// or parameter shadowing one of them makes the
/// environment unclean, and the cache must neither be
/// read nor stored there.
/// Whether a parameterless LET binding may memoise its
/// first evaluation for the LET's scope: the value is
/// fixed there, so re-reading it must not re-evaluate.
/// Function constructors stay lazy per index, and a
/// binding that reads itself is left alone. The value's
/// free names resolve in the caller's environment at
/// each read, so caching is only sound when nothing in
/// the body rebinds one of them (a binder shadowing a
/// variable or constant the value reads) and the value
/// observes nothing impure (letValueCacheSafe).
func letValueCacheEligible(
    _ binding: borrowing TLALetBinding,
    body: borrowing Expr,
    operators: borrowing OperatorTable
) -> Bool {
    // Reading a sibling binding does not block caching:
    // the sibling's value is fixed for the scope too
    // (TC4's RR == TCR(T \\ {r}) reads its sibling r;
    // refusing to cache RR re-evaluated TCR at every
    // read in the comprehension predicate, branching
    // exponentially down the recursion). Only a
    // self-read stays uncached. The cache is stored
    // after the first successful evaluation, so a
    // mutually recursive pair that never produces a
    // value caches nothing.
    //
    // The decision walks the value's relevant names
    // and the body's rebound names, and was recomputed
    // at every LET evaluation (slice 136: about 7% of
    // SlidingPuzzles). It is a pure function of the
    // binding and body trees and the operator table,
    // so it caches by expression identity plus the
    // table fingerprint on the table's shared cache.
    guard binding.parameters.isEmpty,
          binding.operatorParameters.isEmpty,
          !binding.value.kind.isLazyFunctionForm
    else { return false }
    let fingerprint = operators.fingerprint()
    // The guard above already decided the
    // binding takes no parameters and no
    // operator parameters, so the key does
    // not carry (and hash) those empty lists
    // per LET evaluation (slice 148).
    let key = PredicateSolver.MentionsCache
        .LetEligibilityKey(
            value: binding.value.identityToken,
            body: body.identityToken,
            nameID: binding.nameID,
            fingerprintFirst: fingerprint.0,
            fingerprintSecond: fingerprint.1)
    if let cached = operators.mentionsCache.letEligibility(
        for: key)
    {
        return cached
    }
    let eligible = !letBindingIsRecursive(
        binding, among: [binding.name])
        && letValueCacheSafe(
            binding.value, body: body, operators: operators)
    operators.mentionsCache.storeLetEligibility(
        eligible, retained: [binding.value, copy body],
            for: key)
    return eligible
}

/// Whether a parameterless LET value may memoise its
/// first evaluation for the LET's scope (see the letIn
/// case in the evaluator).
private func letValueCacheSafe(
    _ value: Expr, body: Expr, operators: OperatorTable
) -> Bool {
    let relevant = Set(memoisationRelevantNames(
        value, bound: [], operators: operators
    ).map { NameInterner.name(for: $0.id) })
    for name in relevant {
        let plain = name.split(separator: "!")
            .last.map(String.init) ?? name
        if memoisationImpureNames.contains(plain) {
            return false
        }
    }
    var rebound: Set<String> = []
    func collect(_ expr: Expr) {
        switch expr.kind {
        case .quantified(_, let binders, _),
             .functionConstructor(let binders, _):
            rebound.formUnion(binders.flatMap(\.boundNames))
        case .setBuilder(_, let binders, _):
            rebound.formUnion(binders.flatMap(\.boundNames))
        case .choose(let binder, _):
            rebound.formUnion(binder.boundNames)
        case .letIn(let bindings, _):
            rebound.formUnion(bindings.map(\.name))
            for binding in bindings {
                rebound.formUnion(binding.parameters)
            }
        case .lambda(let parameters, _):
            rebound.formUnion(parameters)
        case .except:
            rebound.insert("@")
        case .allSatisfy:
            rebound.insert("$0")
        default:
            break
        }
        for child in expressionChildren(of: expr) {
            collect(child)
        }
    }
    collect(body)
    return relevant.isDisjoint(with: rebound)
}

private func memoisationEnvironmentClean(
    _ box: borrowing OperatorBox, call: Bool,
    environment: Environment
) -> Bool {
    guard let relevant = box.relevantNames(call: call)
    else { return false }
    for entry in relevant {
        guard let value = environment.value(forID: entry.id)
        else { continue }
        guard let constant = entry.constant,
              value == constant
        else { return false }
    }
    return true
}

private let memoisationImpureNames: Set<String> = [
    "PrintT", "Print", "TLCGet", "TLCSet", "TLCGetOrDefault",
    "TLCGetAndSet", "TLCCache", "PickSuccessor", "Trace",
    "CounterExample", "ToTrace", "_Counts", "_PrintCounts",
    "_Track", "_CheckName", "_JsonTrace", "JsonSerialize",
    "ndJsonSerialize", "JsonDeserialize", "ndJsonDeserialize",
    "Serialize", "Deserialize", "Assert", "AssertEq",
    "AssertError", "RandomElement", "RandomSubset",
    "RandomSetOfSubsets", "RandomSubsetSet",
    "TestRandomSetOfSubsets", "TLCEvalDefinition",
]

func isClosedConstantExpression(
    _ expression: Expr, bound: Set<String>,
    operators: OperatorTable, constantNames: Set<String>,
    variables: [String], visited: Set<String>,
    boundOperators: Set<String> = []
) -> Bool {
    func closed(
        _ expr: Expr, bound: Set<String> = bound,
        boundOperators: Set<String> = boundOperators
    ) -> Bool {
        isClosedConstantExpression(
            expr, bound: bound, operators: operators,
            constantNames: constantNames, variables: variables,
            visited: visited, boundOperators: boundOperators)
    }
    switch expression.kind {
    case .literal, .nilLiteral, .memberAccess:
        return true
    case .identifier(let name):
        if bound.contains(name) { return true }
        if constantNames.contains(name) { return true }
        if variables.contains(name) { return false }
        if ["Nat", "Int", "STRING", "Any", "ANY", "EmptyBag",
            "IOEnv"]
            .contains(name),
           operators[name] == nil {
            return true
        }
        if visited.contains(name) { return true }
        guard let referenced = operators.box(name: name)
        else { return false }
        return isClosedConstantOperator(
            referenced, operators: operators,
            constantNames: constantNames, variables: variables,
            visited: visited)
    case .functionCall(let name, let arguments):
        let plain = name.split(separator: "!").last
            .map(String.init) ?? name
        if memoisationImpureNames.contains(plain) {
            return false
        }
        if bound.contains(name) {
            // A LET operator is not caller-supplied: its
            // body was checked where the LET is written
            // (the letIn case below, in definition scope,
            // where its captured names resolve), so a
            // call to it is pure exactly when that check
            // passed. This is what lets TC1 memoise by
            // argument despite calling its LET operator
            // BoundedSeq. Any other bound name is an
            // operator parameter: its operator comes
            // from the caller and may read state or act.
            return boundOperators.contains(name)
                && arguments.allSatisfy { closed($0.value) }
        }
        if let referenced = operators.box(name: name) {
            // A parameterized definition is closed when
            // its body is, modulo its parameters.
            guard referenced.value.operatorParameters.isEmpty,
                  referenced.value.capturedOperators.isEmpty,
                  referenced.value.capturedEnvironment.isEmpty
            else { return false }
            if !visited.contains(name),
               !isClosedConstantExpression(
                   referenced.value.expression,
                   bound: Set(
                       referenced.value.parameters.map(\.name)),
                   operators: operators,
                   constantNames: constantNames,
                   variables: variables,
                   visited: visited.union([name])) {
                return false
            }
        }
        return arguments.allSatisfy { closed($0.value) }
    case .quantified(_, let binders, let body),
         .functionConstructor(let binders, let body):
        // A binder shadows a LET operator of the same
        // name for calls in the body.
        return binders.allSatisfy { closed($0.domain) }
            && closed(
                body,
                bound: bound.union(binders.flatMap(\.boundNames)),
                boundOperators: boundOperators.subtracting(
                    binders.flatMap(\.boundNames)))
    case .setBuilder(let element, let binders, let predicate):
        let inner = bound.union(binders.flatMap(\.boundNames))
        let innerOperators = boundOperators.subtracting(
            binders.flatMap(\.boundNames))
        return binders.allSatisfy { closed($0.domain) }
            && closed(
                element, bound: inner,
                boundOperators: innerOperators)
            && (predicate.map {
                closed(
                    $0, bound: inner,
                    boundOperators: innerOperators)
            } ?? true)
    case .choose(let binder, let body):
        return closed(binder.domain)
            && closed(
                body, bound: bound.union(binder.boundNames),
                boundOperators: boundOperators.subtracting(
                    binder.boundNames))
    case .letIn(let bindings, let body):
        let names = bound.union(bindings.map(\.name))
        // The LET operators in scope in the body and in
        // each binding: this LET's parameterised
        // bindings (checked just below, in definition
        // scope) over any outer ones they shadow. A
        // binding's own parameters shadow LET operators
        // of the same name inside its body, so an
        // operator parameter is never read as the LET
        // operator it shadows.
        let letOperators = boundOperators.union(
            bindings.filter { !$0.parameters.isEmpty }
                .map(\.name))
        return bindings.allSatisfy { binding in
            isClosedConstantExpression(
                binding.value,
                bound: names.union(binding.parameters),
                operators: operators,
                constantNames: constantNames,
                variables: variables, visited: visited,
                boundOperators: letOperators.subtracting(
                    binding.parameters))
        } && closed(
            body, bound: names, boundOperators: letOperators)
    case .prime, .unchanged, .enabled, .always, .eventually,
         .leadsTo, .actionBox, .actionDiamond, .fairness,
         .trap, .lambda, .subexpression, .subexpressionApply,
         .actionCompose:
        return false
    default:
        return expressionChildren(of: expression).allSatisfy {
            closed($0)
        }
    }
}

@inline(never)
private func evaluatePrimary(
    _ expression: borrowing Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value {
    switch expression.kind {
    case .literal(let value):
        return value
    case .identifier:
        // The name is bound only on the cold paths
        // below (standard identifiers, unknown-name
        // diagnostics), from the interner: binding it
        // in the pattern copied the string at every
        // identifier read (slice 158).
        if let value = environment.value(forID: expression.nameID) {
            // A deferred operator-argument error (see the
            // function-call case): TLC evaluates arguments only
            // when the parameter is used. The marker check is a
            // single byte test: every identifier read pays it,
            // and a model value is the common queue element.
            // Classified borrowing: the if-case match
            // copied a bound model value's name string
            // at every binder read (MCCRDT's node
            // binders per successor; slice 150).
            switch identifierBinding(of: value) {
            case .deferred(let message):
                throw TLAError.evaluation(message: message)
            case .lazyFunction:
                if let box = operators.box(
                    id: expression.nameID) {
                    if let cached = box.cachedValue() {
                        return cached
                    }
                    let value = try evaluateCaptured(
                        box, environment: &environment,
                        operators: &operators, depth: depth + 1,
                        variables: variables)
                    if box.cacheFirstValue {
                        box.storeCachedValue(value)
                    }
                    return value
                }
                return value
            case .plain:
                return value
            }
        }
        // Standard-module identifiers (TLCExt, Bags, _Possible),
        // unless the model defines its own.
        if !operators.contains(id: expression.nameID) {
            // A qualified standard identifier: M!Int.
            let name = NameInterner.name(for: expression.nameID)
            let plainName = name.split(separator: "!").last
                .map(String.init) ?? name
            switch plainName {
            case "Trace":
                // Trace before every variable is assigned (in
                // Init, or in a postcondition where variables are
                // undefined) is an evaluation failure in TLC.
                let unassigned = (copy variables).filter {
                    environment[$0] == nil
                }
                if !unassigned.isEmpty {
                    throw TLAError.evaluation(
                        message: "Trace is undefined because "
                            + (unassigned.count == 1
                                ? "the variable \(unassigned[0]) is"
                                : "the variables "
                                    + unassigned.joined(separator: ", ")
                                    + " are")
                            + " unassigned")
                }
                let trace = TLCRuntime.shared.trace
                if trace.isEmpty, !variables.isEmpty {
                    return .array([.dictionary(variables.map {
                        DictionaryEntry(
                            key: .string($0), value: environment[$0]!)
                    })])
                }
                return .array(
                    trace.isEmpty
                        ? [.dictionary([])]
                        : trace.map(stateRecord)
                )
            case "CounterExample":
                return TLCRuntime.shared.counterExample
                    ?? emptyCounterExample()
            case "EmptyBag":
                return .dictionary([])
            case "IOEnv":
                // IOUtils: the process environment as a
                // record, as TLC's override returns it.
                // Cached: the environment is fixed for the
                // process, and rebuilding the record (every
                // variable, sorted) per evaluation dominated
                // TestGraphs' Workers reads and
                // EWD998ChanTrace's trace-path argument.
                return ioEnvRecord()
            case "_Counts":
                return TLCRuntime.shared.counts()
            case "_PrintCounts":
                _ = TLCRuntime.shared.counts()
                return .bool(true)
            case "Nat":
                return .infiniteSet(.nat)
            case "Int":
                return .infiniteSet(.int)
            case "STRING":
                return .infiniteSet(.string)
            case "Any", "ANY":
                return .infiniteSet(.any)
            default:
                break
            }
        }
        // A computed property (or invariant) referenced by name.
        if let box = operators.box(id: expression.nameID),
           box.parameterCount == 0 {
            guard depth < 10_000 else {
                throw TLAError.evaluation(
                    message: "operator nesting too deep at "
                        + "'\(NameInterner.name(for: expression.nameID))'")
            }
            if let cached = box.cachedValue(),
               memoisationEnvironmentClean(
                   box, call: false, environment: environment) {
                return cached
            }
            let value = try evaluateCaptured(
                box, environment: &environment,
                operators: &operators, depth: depth + 1,
                variables: variables)
            if box.cacheFirstValue {
                box.storeCachedValue(value)
            } else if let constantNames = operators.constantNames,
               isClosedConstantOperator(
                   box, operators: operators,
                   constantNames: constantNames,
                   variables: copy variables),
               memoisationEnvironmentClean(
                   box, call: false, environment: environment) {
                box.storeCachedValue(value)
            }
            return value
        }
        throw TLAError.evaluation(
            message: "unknown name "
                + "'\(NameInterner.name(for: expression.nameID))'")
    case .memberAccess(_, let caseName):
        throw TLAError.evaluation(message: "unresolved enum case '.\(caseName)'")
    case .enumCase(let typeName, let caseName, let arguments):
        var payloads: [EnumPayloadValue] = []
        for argument in arguments {
            payloads.append(EnumPayloadValue(
                label: argument.label,
                value: try evaluate(
                    argument.value, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)))
        }
        return .enumeration(
            typeName: typeName ?? "", caseName: caseName,
            payloads: payloads)
    case .enumPayload(let base, let caseName, let index):
        let value = try evaluate(
            base, environment: &environment, operators: &operators,
            depth: depth, variables: variables)
        guard case .enumeration(_, let actualCase, let payloads) = value,
              actualCase == caseName,
              payloads.indices.contains(index)
        else {
            throw TLAError.evaluation(
                message: "payload read of case '.\(caseName)' "
                    + "from \(value), which is not that case")
        }
        return payloads[index].value
    case .enumCaseMatch(let subject, _, let caseName):
        let value = try evaluate(
            subject, environment: &environment, operators: &operators,
            depth: depth, variables: variables)
        if case .enumeration(_, let actualCase, _) = value {
            return .bool(actualCase == caseName)
        }
        return .bool(false)
    case .nilLiteral:
        return .optional(nil)
    case .dictionaryLiteral(let entries):
        var evaluated: [DictionaryEntry] = []
        for entry in entries {
            evaluated.append(DictionaryEntry(
                key: try evaluate(entry.key, environment: &environment, operators: &operators, depth: depth, variables: variables),
                value: try evaluate(entry.value, environment: &environment, operators: &operators, depth: depth, variables: variables)
            ))
        }
        return .dictionary(evaluated)
    case .arrayLiteral(let elements):
        var evaluated: [Value] = []
        for element in elements {
            evaluated.append(try evaluate(element, environment: &environment, operators: &operators, depth: depth, variables: variables))
        }
        return .array(evaluated)
    case .setLiteral(let elements):
        var evaluated: [Value] = []
        for element in elements {
            evaluated.append(try evaluate(element, environment: &environment, operators: &operators, depth: depth, variables: variables))
        }
        // Normalizing {Any, Any} compares Any with itself and
        // fails in TLC; canonicalisation here would silently
        // deduplicate it away, so reject the duplicate up front.
        if evaluated.filter({ $0 == .infiniteSet(.any) }).count > 1 {
            throw TLAError.evaluation(
                message: "Attempted to compare Any with itself")
        }
        return .set(canonicalSetElements(evaluated))
    case .tupleLiteral(let elements):
        var evaluated: [DictionaryEntry] = []
        for (index, element) in elements.enumerated() {
            evaluated.append(DictionaryEntry(
                key: .string("arg\(index + 1)"),
                value: try evaluate(
                    element.value, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)))
        }
        return .dictionary(evaluated)
    case .member(let base, let name):
        // TLA+ record selection r.a converts the function
        // through toFcnRcd, enumerating its domain: a lazy
        // constructor over an infinite domain fails, where
        // r["a"] would apply at the point.
        if try forcesRecordConversion(
            base, environment: &environment, operators: &operators,
            depth: depth, variables: variables) {
            return try evaluate(
                Expr(
                    .tlaIndex(
                        base: base,
                        key: Expr(.literal(.string(name)),
                                  line: expression.line, column: expression.column)),
                    line: expression.line, column: expression.column),
                environment: &environment, operators: &operators,
                depth: depth, variables: variables)
        }
        let baseValue = try evaluate(base, environment: &environment, operators: &operators, depth: depth, variables: variables)
        if case .dictionary(let entries) = baseValue,
           let entry = entries.first(where: {
               $0.key == .string(name)
           }) {
            return entry.value
        }
        // A tuple element by position, when analysis did
        // not canonicalise the read to its arg field.
        if case .dictionary(let entries) = baseValue,
           let position = Int(name),
           let entry = entries.first(where: {
               $0.key == .string("arg\(position + 1)")
           }) {
            return entry.value
        }
        switch (name, baseValue) {
        case ("count", .array(let elements)), ("count", .set(let elements)):
            return .int(elements.count)
        case ("count", .string(let text)):
            return .int(text.count)
        case ("isEmpty", .array(let elements)), ("isEmpty", .set(let elements)):
            return .bool(elements.isEmpty)
        case ("isEmpty", .string(let text)):
            return .bool(text.isEmpty)
        case ("first", .array(let elements)):
            return .optional(elements.first)
        default:
            throw TLAError.evaluation(message: "member '.\(name)' on \(baseValue)")
        }
    case .allSatisfy(let base, let predicate):
        // Every element satisfies the bound; the closure
        // element `$0` is bound per element and restored
        // after, so a nested reading cannot leak.
        let elements: [Value]
        if case .member(let inner, "values") = base.kind {
            let innerValue = try evaluate(
                inner, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            guard case .dictionary(let entries) = innerValue
            else {
                throw TLAError.evaluation(
                    message: "'values.allSatisfy' on "
                        + "\(innerValue)")
            }
            elements = entries.map(\.value)
        } else {
            let baseValue = try evaluate(
                base, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            switch baseValue {
            case .array(let values), .set(let values):
                elements = values
            default:
                throw TLAError.evaluation(
                    message: "'allSatisfy' on \(baseValue)")
            }
        }
        let elementID = NameInterner.id(for: "$0")
        let previous = environment.value(forID: elementID)
        defer { environment.set(previous, forID: elementID) }
        for element in elements {
            environment.set(element, forID: elementID)
            let value = try evaluate(
                predicate, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            guard case .bool(let holds) = value else {
                throw TLAError.evaluation(
                    message: "'allSatisfy' predicate did not "
                        + "evaluate to Bool")
            }
            if !holds { return .bool(false) }
        }
        return .bool(true)
    case .call(let base, let method, let arguments):
        if method == "reduce" {
            // The element sum. Overflow traps, as Swift's
            // `reduce(0, +)` does.
            guard arguments.count == 1 else {
                throw TLAError.evaluation(
                    message: "'reduce' is not an expression here")
            }
            let elements: [Value]
            if case .member(let inner, "values") = base.kind {
                let innerValue = try evaluate(
                    inner, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)
                guard case .dictionary(let entries) = innerValue
                else {
                    throw TLAError.evaluation(
                        message: "'values.reduce(0, +)' on "
                            + "\(innerValue)")
                }
                elements = entries.map(\.value)
            } else {
                let baseValue = try evaluate(
                    base, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)
                switch baseValue {
                case .array(let values), .set(let values):
                    elements = values
                default:
                    throw TLAError.evaluation(
                        message: "'reduce(0, +)' on \(baseValue)")
                }
            }
            var total = 0
            for element in elements {
                guard case .int(let value) = element else {
                    throw TLAError.evaluation(
                        message: "'reduce(0, +)' over a "
                            + "non-integer element \(element)")
                }
                let (next, overflow) = total
                    .addingReportingOverflow(value)
                guard !overflow else {
                    throw TLAError.evaluation(
                        message: "integer overflow in "
                            + "'reduce(0, +)' (Swift traps here)")
                }
                total = next
            }
            return .int(total)
        }
        if method == "stringify" {
            // Interpolation's conversion, with Swift's
            // spellings: Bool is "true" / "false" (not
            // TLC's ToString), a plain enum case is its
            // name, and a string is itself.
            let baseValue = try evaluate(
                base, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            switch baseValue {
            case .int(let value):
                return .string("\(value)")
            case .bool(let value):
                return .string(value ? "true" : "false")
            case .string:
                return baseValue
            case .enumeration(_, let caseName, let payloads)
                where payloads.isEmpty:
                return .string(caseName)
            default:
                throw TLAError.evaluation(
                    message: "string interpolation of \(baseValue)")
            }
        }
        if ["hasPrefix", "hasSuffix", "prefix", "suffix",
            "dropFirst", "dropLast", "uppercased",
            "lowercased"].contains(method) {
            let baseValue = try evaluate(
                base, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            guard case .string(let text) = baseValue else {
                throw TLAError.evaluation(
                    message: "'\(method)' on \(baseValue)")
            }
            func stringArgument() throws(TLAError) -> String {
                guard arguments.count == 1 else {
                    throw TLAError.evaluation(
                        message: "'\(method)' is not an expression here")
                }
                let value = try evaluate(
                    arguments[0], environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)
                guard case .string(let argument) = value else {
                    throw TLAError.evaluation(
                        message: "'\(method)' argument \(value)")
                }
                return argument
            }
            func lengthArgument(
                default fallback: Int?
            ) throws(TLAError) -> Int {
                if arguments.isEmpty, let fallback {
                    return fallback
                }
                guard arguments.count == 1 else {
                    throw TLAError.evaluation(
                        message: "'\(method)' is not an expression here")
                }
                let value = try evaluate(
                    arguments[0], environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)
                guard case .int(let length) = value else {
                    throw TLAError.evaluation(
                        message: "'\(method)' argument \(value)")
                }
                // Swift traps on a negative slice length;
                // the step crashes instead of clamping.
                guard length >= 0 else {
                    throw TLAError.evaluation(
                        message: "'\(method)(\(length))' traps in "
                            + "Swift (negative length)")
                }
                return length
            }
            switch method {
            case "hasPrefix":
                return .bool(text.hasPrefix(try stringArgument()))
            case "hasSuffix":
                return .bool(text.hasSuffix(try stringArgument()))
            case "prefix":
                return .string(
                    String(text.prefix(try lengthArgument(default: nil))))
            case "suffix":
                return .string(
                    String(text.suffix(try lengthArgument(default: nil))))
            case "dropFirst":
                return .string(
                    String(text.dropFirst(try lengthArgument(default: 1))))
            case "dropLast":
                return .string(
                    String(text.dropLast(try lengthArgument(default: 1))))
            case "uppercased":
                // ASCII letters only, as the generated
                // helper operator maps them; other
                // characters pass through unchanged.
                return .string(String(text.map { character in
                    character.isASCII && character.isLowercase
                        ? Character(character.uppercased())
                        : character
                }))
            default: // lowercased
                return .string(String(text.map { character in
                    character.isASCII && character.isUppercase
                        ? Character(character.lowercased())
                        : character
                }))
            }
        }
        guard method == "contains", arguments.count == 1 else {
            throw TLAError.evaluation(message: "method '\(method)' is not an expression")
        }
        let baseValue = try evaluate(base, environment: &environment, operators: &operators, depth: depth, variables: variables)
        let element = try evaluate(arguments[0], environment: &environment, operators: &operators, depth: depth, variables: variables)
        switch baseValue {
        case .array(let elements), .set(let elements):
            return .bool(elements.contains { valuesEqual($0, element) })
        case .string(let text):
            guard case .string(let needle) = element else {
                throw TLAError.evaluation(
                    message: "'contains' argument \(element)")
            }
            // Swift's contains("") holds; the generated
            // existential over start positions agrees.
            return .bool(needle.isEmpty || text.contains(needle))
        default:
            throw TLAError.evaluation(message: "'contains' on \(baseValue)")
        }
    case .append(let base, let element):
        let baseValue = try evaluate(base, environment: &environment, operators: &operators, depth: depth, variables: variables)
        guard case .array(let elements) = baseValue else {
            throw TLAError.evaluation(message: "append on a non-array value")
        }
        return .array(elements + [try evaluate(element, environment: &environment, operators: &operators, depth: depth, variables: variables)])
    case .tail(let base):
        let baseValue = try evaluate(base, environment: &environment, operators: &operators, depth: depth, variables: variables)
        guard case .array(let elements) = baseValue else {
            throw TLAError.evaluation(message: "removeFirst on a non-array value")
        }
        guard !elements.isEmpty else {
            throw TLAError.evaluation(
                message: "removeFirst() on an empty array (Swift traps here)"
            )
        }
        return .array(Array(elements.dropFirst()))
    case .arrayUpdate(let base, let index, let value):
        let baseValue = try evaluate(base, environment: &environment, operators: &operators, depth: depth, variables: variables)
        let indexValue = try evaluate(index, environment: &environment, operators: &operators, depth: depth, variables: variables)
        guard case .array(var elements) = baseValue, case .int(let position) = indexValue else {
            throw TLAError.evaluation(message: "array update on a non-array value")
        }
        guard elements.indices.contains(position) else {
            throw TLAError.evaluation(
                message: "array index \(position) out of bounds (count \(elements.count))"
            )
        }
        elements[position] = try evaluate(value, environment: &environment, operators: &operators, depth: depth, variables: variables)
        return .array(elements)
    case .setInsert(let base, let element):
        let baseValue = try evaluate(base, environment: &environment, operators: &operators, depth: depth, variables: variables)
        guard case .set(let elements) = baseValue else {
            throw TLAError.evaluation(message: "insert on a non-set value")
        }
        return .set(canonicalSetElements(
            elements + [try evaluate(element, environment: &environment, operators: &operators, depth: depth, variables: variables)]
        ))
    case .setRemove(let base, let element):
        let baseValue = try evaluate(base, environment: &environment, operators: &operators, depth: depth, variables: variables)
        guard case .set(let elements) = baseValue else {
            throw TLAError.evaluation(message: "remove on a non-set value")
        }
        let removed = try evaluate(element, environment: &environment, operators: &operators, depth: depth, variables: variables)
        return .set(elements.filter { !valuesEqual($0, removed) })
    case .index(let base, let key):
        let baseValue = try evaluate(base, environment: &environment, operators: &operators, depth: depth, variables: variables)
        let keyValue = try evaluate(key, environment: &environment, operators: &operators, depth: depth, variables: variables)
        if case .array(let elements) = baseValue {
            guard case .int(let position) = keyValue else {
                throw TLAError.evaluation(message: "array index is not an Int")
            }
            guard elements.indices.contains(position) else {
                throw TLAError.evaluation(
                    message: "array index \(position) out of bounds (count \(elements.count))"
                )
            }
            return elements[position]
        }
        guard case .dictionary(let entries) = baseValue,
              let entry = entries.first(where: { $0.key == keyValue }) else {
            throw TLAError.evaluation(message: "dictionary has no value for key \(keyValue)")
        }
        return entry.value
    case .dictionaryUpdate(let base, let key, let value):
        let baseValue = try evaluate(base, environment: &environment, operators: &operators, depth: depth, variables: variables)
        let keyValue = try evaluate(key, environment: &environment, operators: &operators, depth: depth, variables: variables)
        let newValue = try evaluate(value, environment: &environment, operators: &operators, depth: depth, variables: variables)
        guard case .dictionary(var entries) = baseValue else {
            throw TLAError.evaluation(message: "dictionary update on a non-dictionary value")
        }
        if let index = entries.firstIndex(where: { $0.key == keyValue }) {
            entries[index] = DictionaryEntry(key: keyValue, value: newValue)
        } else {
            entries.append(DictionaryEntry(key: keyValue, value: newValue))
        }
        return .dictionary(entries)
    case .coalesce(let left, let right):
        let leftValue = try evaluate(left, environment: &environment, operators: &operators, depth: depth, variables: variables)
        if case .optional(let wrapped) = leftValue {
            if let wrapped { return wrapped }
            return try evaluate(right, environment: &environment, operators: &operators, depth: depth, variables: variables)
        }
        return leftValue
    case .unwrap(let inner):
        let innerValue = try evaluate(inner, environment: &environment, operators: &operators, depth: depth, variables: variables)
        if case .optional(let wrapped) = innerValue {
            guard let wrapped else {
                throw TLAError.evaluation(message: "unwrapped nil")
            }
            return wrapped
        }
        return innerValue
    case .conditional(let condition, let thenExpr, let elseExpr):
        guard case .bool(let holds) = try evaluate(
            condition, environment: &environment, operators: &operators, depth: depth, variables: variables
        ) else {
            throw TLAError.evaluation(message: "ternary condition is not Bool")
        }
        return try evaluate(
            holds ? thenExpr : elseExpr,
            environment: &environment, operators: &operators, depth: depth, variables: variables
        )
    default:
        throw TLAError.evaluation(message: "unreachable")
    }
}

@inline(never)
/// The memoised tail of an operator call, shared by
/// the general path (captured / operator / lazy
/// arguments installed as bindings) and the direct
/// path (parameters installed through tokens): the
/// caller has installed the parameter bindings, and
/// `callCacheArguments` is the argument values, or
/// nil when an argument shape or a known-ineligible
/// box already ruled memoisation out (slice 143).
private func evaluateOperatorCallBody(
    box: borrowing OperatorBox,
    callCacheArguments: [Value]?,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value {
    // Counted with an early stop at the cap: the
    // walk used to visit every node of a large
    // argument only to reject it (slice 128).
    // Written without the flatMap closure so the
    // borrowed box is never captured (slice 157).
    func withinNodeCap(_ arguments: [Value]) -> Bool {
        var remaining = 64
        var stack = arguments
        while let value = stack.popLast() {
            remaining -= 1
            if remaining < 0 { return false }
            switch value {
            case .dictionary(let entries):
                for entry in entries {
                    stack.append(entry.key)
                    stack.append(entry.value)
                }
            case .array(let elements),
                 .set(let elements):
                stack.append(contentsOf: elements)
            default:
                break
            }
        }
        return true
    }
    let cacheArguments: [Value]? =
        if let arguments = callCacheArguments,
           withinNodeCap(arguments),
           isPureOperatorCall(
               box, operators: operators,
               variables: copy variables),
           memoisationEnvironmentClean(
               box, call: true, environment: environment)
        {
            arguments
        } else {
            nil
        }
    if let cacheArguments,
       let cached = box.cachedCallValue(
           arguments: cacheArguments) {
        return cached
    }
    // State memo (slice 136): keyed after the
    // parameter bindings install, because a
    // referenced definition's free read of a
    // parameter's name resolves to the argument
    // under dynamic scoping, and the key must name
    // the value the body will actually read. A
    // planned name resolving to a different
    // definition box than at plan time (a LET
    // shadow) skips the cache entirely. Lazy,
    // operator, and deferred-error arguments left
    // `callCacheArguments` nil and skip it too.
    let stateMemoFingerprint: StateFingerprint? =
        if cacheArguments == nil,
           let arguments = callCacheArguments,
           arguments.count == box.parameterCount,
           depth < 1_000,
           let plan = stateMemoPlan(
               box, operators: operators),
           plan.allSatisfy({ entry in
               operators.box(id: entry.id).map {
                   ObjectIdentifier($0)
               } == entry.box
           })
        {
            memoFingerprint(
                arguments: arguments,
                relevant: plan.map {
                    environment.value(forID: $0.id)
                })
        } else {
            nil
        }
    if let stateMemoFingerprint,
       let cached = box.cachedStateMemoValue(
           fingerprint: stateMemoFingerprint) {
        return box.returnTypeIsScalar
            ? cached
            : normalized(cached, as: box.returnType)
    }
    let rawResult = try evaluate(
        box.expression, environment: &environment,
        operators: &operators, depth: depth + 1,
        variables: variables)
    let result = box.returnTypeIsScalar
        ? rawResult
        : normalized(rawResult, as: box.returnType)
    if let cacheArguments {
        box.storeCallValue(
            arguments: cacheArguments, value: result)
    }
    if let stateMemoFingerprint {
        box.storeStateMemoValue(
            fingerprint: stateMemoFingerprint,
            value: rawResult)
    }
    return result
}

/// The elements of a plain bound set domain
/// (MCCRDT's `Node` at every binder,
/// GameOfLife's LET `nbrs` and Sum's `S`),
/// read from the environment entry:
/// evaluating the identifier generically
/// copied the set value out only to extract
/// the same elements, a retain/release pair
/// per binder per successor (slice 154). A
/// bound non-set -- a deferred-error or
/// lazy-function marker, a scalar -- returns
/// nil and keeps the generic evaluation and
/// its exact failure, as does an unbound
/// name.
private func boundSetDomainElements(
    _ domain: borrowing Expr,
    environment: borrowing Environment
) -> [Value]? {
    guard case .identifier = domain.kind,
          let entryIndex = environment.index(
              ofID: domain.nameID),
          case .set(let elements) =
              environment.entries[entryIndex].value
    else { return nil }
    return elements
}

/// One binder's domain, evaluated and normalised as
/// the binder-combination paths do: an infinite-set
/// name is a clear error, and enumerating the domain
/// validates comparability, as in TLC. The
/// single-binder fast paths (slice 143) share it so
/// their failure shapes cannot drift from the
/// general paths'.
private func evaluateBinderDomain(
    _ binder: borrowing TLABinder,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> [Value] {
    if let name = unboundInfiniteSetName(
        binder.domain, environment: environment,
        operators: operators)
    {
        throw TLAError.evaluation(
            message: "cannot enumerate the infinite set \(name) "
                + "for binder '\(binder.name)'; bound it with a finite set"
        )
    }
    if let elements = boundSetDomainElements(
        binder.domain, environment: environment)
    {
        try validateComparableElements(elements)
        return elements
    }
    let domain = try setElements(
        of: evaluate(
            binder.domain, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables),
        context: "domain of binder '\(binder.name)'")
    try validateComparableElements(domain)
    return domain
}

/// The two domains of a two-binder form, evaluated
/// up front in binder order with the general
/// multi-binder paths' combination cap decided
/// after each domain (an over-cap first domain
/// throws before the second evaluates; an empty
/// domain on either side lifts the cap, as the
/// combination count never materialises). The
/// two-plain-binder forms repeat per successor in
/// both remaining-timeout models (MCCRDT's
/// `\A n, o \in Node` and Min set-builder,
/// GameOfLife's `Pos`), and the general paths
/// allocated a domains array, binding-token
/// arrays per binder node, and recursed through
/// a capturing closure per node (slice 151).
private func evaluateBinderPairDomains(
    _ first: TLABinder, _ second: TLABinder,
    combinationCap: Int,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> ([Value], [Value]) {
    let firstDomain = try evaluateBinderDomain(
        first, environment: &environment,
        operators: &operators, depth: depth,
        variables: variables)
    if !firstDomain.isEmpty,
       firstDomain.count > combinationCap {
        throw TLAError.evaluation(
            message: "binder domains are too large to enumerate")
    }
    let secondDomain = try evaluateBinderDomain(
        second, environment: &environment,
        operators: &operators, depth: depth,
        variables: variables)
    if !firstDomain.isEmpty, !secondDomain.isEmpty,
       firstDomain.count > combinationCap
           / secondDomain.count {
        throw TLAError.evaluation(
            message: "binder domains are too large to enumerate")
    }
    return (firstDomain, secondDomain)
}

private func evaluateCallAndSet(
    _ expression: borrowing Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value {
    switch expression.kind {
    case .functionCall(let name, let arguments):
        guard let box = operators.box(id: expression.nameID) else {
            // The sequence builtins are the queue benchmark's
            // inner loop: dispatch them by interned id, without
            // splitting the name or mapping the arguments into a
            // fresh array per call. Anything else (including a
            // qualified M!Append and a wrong argument count)
            // keeps the general builtin path and its errors.
            if let value = try evaluateSequenceBuiltin(
                nameID: expression.nameID, arguments: arguments,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables
            ) {
                return value
            }
            // Standard-module operators (Sequences, FiniteSets, TLC)
            // from the TLA+ frontend.
            return try evaluateBuiltin(
                name: String(name.split(separator: "!").last ?? ""),
                arguments: arguments.map(\.value),
                environment: &environment, operators: &operators, depth: depth, variables: variables
            )
        }
        guard depth < 10_000 else {
            throw TLAError.evaluation(message: "operator nesting too deep at '\(name)'")
        }
        // Direct path (slice 143): no captures and
        // no operator parameters, and no argument
        // takes the lazy-constructor branch below,
        // so parameters install through tokens
        // directly -- the general path built two
        // binding tuple arrays and two installed
        // token arrays per call (GameOfLife's
        // `score(p)`, MCCRDT's `Min(...)` / LET
        // `Max(a, b)` per successor). The lazy
        // shapes are decided before any argument
        // evaluates, so falling back never
        // re-evaluates a side effect. Argument
        // evaluation order, deferred errors, and
        // the memoised tail are the general path's.
        if !box.hasCaptures,
           box.operatorParameterArities.isEmpty,
           arguments.allSatisfy({ argument in
               // The box shape decides without
               // retaining the box, and a plain
               // identifier's environment value is
               // read only where a lazy-constructor
               // argument is actually possible
               // (slice 148): `score(p)` copied the
               // point tuple and retained a box
               // lookup per cell per state to
               // decide `p` was not lazy. The
               // conditions are the general path's,
               // in the same combination.
               switch argument.value.kind {
               case .functionConstructor:
                   return false
               case .identifier:
                   guard let shape = operators.boxShape(
                       id: argument.value.nameID),
                       shape.parameterCount == 0
                   else { return true }
                   if shape
                       .isFunctionConstructorDefinition
                   {
                       return false
                   }
                   if shape.isLazyConstructorArgument,
                      environment.value(
                          forID: argument.value.nameID)
                          == lazyFunctionMarker
                   {
                       return false
                   }
                   return true
               case .functionCall(_, let callArguments):
                   if let shape = operators.boxShape(
                       id: argument.value.nameID),
                      shape.parameterCount
                          == callArguments.count,
                      shape
                          .isFunctionConstructorDefinition
                   {
                       return false
                   }
                   return true
               default:
                   return true
               }
           })
        {
            let memoEligibility = box.memoEligibility()
            var callCacheArguments: [Value]? =
                box.parameterCount == 0
                    || (memoEligibility.call == false
                        && memoEligibility
                            .stateMemoIneligible)
                ? nil : []
            // Small arity (score(p), Max(a, b),
            // Min(...)): the argument values and
            // binding tokens live in locals instead
            // of two heap arrays per call (slice
            // 147). Argument evaluation order, the
            // deferred-error shape, install order
            // (a later parameter of the same name
            // wins), and restore are the general
            // direct path's below.
            if box.parameterCount <= 2 {
                let evaluatedCount = min(
                    arguments.count, box.parameterCount)
                var firstValue: Value?
                var secondValue: Value?
                for index in 0..<evaluatedCount {
                    let argumentValue: Value
                    do {
                        let rawValue = try evaluate(
                            arguments[index].value,
                            environment: &environment,
                            operators: &operators,
                            depth: depth,
                            variables: variables)
                        argumentValue =
                            box.parameterTypesAreScalar
                            ? rawValue
                            : normalized(
                                rawValue,
                                as: box
                                    .parameterTypes[index])
                        callCacheArguments?.append(
                            argumentValue)
                    } catch let error {
                        if case .evaluation(let message)
                            = error
                        {
                            callCacheArguments = nil
                            argumentValue = .modelValue(
                                "\u{1}deferred:" + message)
                        } else {
                            throw error
                        }
                    }
                    if index == 0 {
                        firstValue = argumentValue
                    } else {
                        secondValue = argumentValue
                    }
                }
                var firstToken: Environment.Binding?
                var secondToken: Environment.Binding?
                if let firstValue {
                    firstToken = environment.installOne(
                        id: box.parameterIDs[0],
                        value: firstValue)
                }
                if let secondValue {
                    secondToken = environment.installOne(
                        id: box.parameterIDs[1],
                        value: secondValue)
                }
                defer {
                    if let secondToken {
                        environment.restore(secondToken)
                    }
                    if let firstToken {
                        environment.restore(firstToken)
                    }
                }
                return try evaluateOperatorCallBody(
                    box: box,
                    callCacheArguments: callCacheArguments,
                    environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)
            }
            var argumentValues: [Value] = []
            argumentValues.reserveCapacity(
                min(arguments.count, box.parameterCount))
            for (type, argument) in zip(
                box.parameterTypes, arguments)
            {
                do {
                    let rawValue = try evaluate(
                        argument.value,
                        environment: &environment,
                        operators: &operators,
                        depth: depth,
                        variables: variables)
                    let argumentValue =
                        box.parameterTypesAreScalar
                        ? rawValue
                        : normalized(rawValue, as: type)
                    argumentValues.append(argumentValue)
                    callCacheArguments?.append(argumentValue)
                } catch let error {
                    if case .evaluation(let message) = error {
                        callCacheArguments = nil
                        argumentValues.append(
                            .modelValue(
                                "\u{1}deferred:" + message))
                    } else {
                        throw error
                    }
                }
            }
            let tokens = environment.bindings(
                forIDs: argumentValues.count
                    == box.parameterCount
                    ? box.parameterIDs
                    : Array(
                        box.parameterIDs.prefix(
                            argumentValues.count)))
            for (token, value) in zip(
                tokens, argumentValues)
            {
                environment.set(value, for: token)
            }
            defer { environment.restoreBindings(tokens) }
            return try evaluateOperatorCallBody(
                box: box,
                callCacheArguments: callCacheArguments,
                environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
        }
        // Trail scoping: arguments evaluate in the caller's
        // bindings first, then parameters bind in place and
        // restore on exit — no environment/operator-table
        // copy per call (a copy retains every entry, and the
        // first write copy-on-writes the backing store).
        // Captured bindings first, so this call's arguments
        // override them where names coincide.
        var environmentBindings: [(id: Int, value: Value)] =
            box.capturedEnvironment.map {
                ($0.id, $0.value)
            }
        var operatorBindings: [(id: Int, box: OperatorBox)] =
            box.capturedOperators.map {
                ($0.id, $0.box)
            }
        // Sized once: appending one binding per
        // parameter otherwise regrows the array on
        // every call (slice 139). The operator
        // bindings reserve only when captures exist:
        // most calls bind no operator, and reserving
        // allocated a buffer they never used
        // (slice 142).
        environmentBindings.reserveCapacity(
            environmentBindings.count + box.parameterCount)
        if !operatorBindings.isEmpty {
            operatorBindings.reserveCapacity(
                operatorBindings.count + box.parameterCount)
        }
        // Pure operator calls memoise by argument values
        // (TransitiveClosure's TC1(R) per relation), and
        // state-reading pure calls by arguments plus
        // their free names' environment values (slice
        // 136). An operator already known ineligible for
        // both collects no argument array at all
        // (slice 128).
        let memoEligibility = box.memoEligibility()
        var callCacheArguments: [Value]? =
            box.parameterCount == 0
                || (memoEligibility.call == false
                    && memoEligibility.stateMemoIneligible)
            ? nil : []
        for (parameter, argument) in zip(box.parameters, arguments) {
            if let arity = box.operatorParameterArities[parameter.nameID] {
                // An operator argument is bound, not evaluated: a
                // LAMBDA becomes an operator over its parameters, an
                // operator name aliases that operator. Captured names
                // resolve in the call environment, which threads the
                // enclosing locals through (a shadowing parameter of
                // the callee with the captured name would win; SANY
                // forbids most such rebinding).
                operatorBindings.append((
                    parameter.nameID,
                    OperatorBox(try operatorArgument(
                        argument.value, arity: arity,
                        environment: environment,
                        operators: &operators,
                        line: expression.line,
                        column: expression.column))))
                callCacheArguments = nil
                continue
            }
            // A constructor argument, or a name/call whose
            // definition is one (GameOfLife's Sum(sc, points),
            // sc a function-constructor definition reading
            // grid), stays lazy.
            // Asked of the box by the argument's
            // interned id: re-interning the name and
            // copying the operator out of the table per
            // identifier argument was MCCRDT's call
            // overhead (slice 139). The definition is
            // only read when it is a constructor.
            // An identifier already bound to a lazy
            // constructor (the marker in the
            // environment, a parameterless constructor
            // box in the table) passes its box onward
            // as-is: the box already carries the
            // captures from where the constructor was
            // written, so re-capturing here both
            // allocated a fresh box with sorted
            // capture arrays at every recursion level
            // of GameOfLife's Sum(sc, points) and
            // wrongly re-resolved the constructor's
            // free names in the passing scope, where
            // a shadowing binding changed its value
            // (slice 141).
            if case .identifier = argument.value.kind,
               environment.value(
                   forID: argument.value.nameID)
                   == lazyFunctionMarker,
               let boundBox = operators.box(
                   id: argument.value.nameID),
               boundBox.parameterCount == 0,
               boundBox.isLazyConstructorArgument {
                operatorBindings.append(
                    (parameter.nameID, boundBox))
                environmentBindings.append((
                    parameter.nameID,
                    lazyFunctionMarker))
                callCacheArguments = nil
                continue
            }
            let lazyConstructor: Expr? = {
                if case .functionConstructor = argument.value.kind {
                    return argument.value
                }
                switch argument.value.kind {
                case .identifier:
                    if let definitionBox = operators.box(
                        id: argument.value.nameID),
                       definitionBox.parameterCount == 0,
                       definitionBox
                           .isFunctionConstructorDefinition {
                        return definitionBox.expression
                    }
                case .functionCall(_, let callArguments):
                    if let definitionBox = operators.box(
                        id: argument.value.nameID),
                       definitionBox.parameterCount
                           == callArguments.count,
                       definitionBox
                           .isFunctionConstructorDefinition {
                        return substituting(
                            definitionBox.expression,
                            assignments: zip(
                                definitionBox.parameters,
                                callArguments
                            ).map {
                                (name: $0.0.name, value: $0.1.value)
                            })
                    }
                default:
                    break
                }
                return nil
            }()
            if let lazyConstructor,
               case .functionConstructor(let binders, _)
                   = lazyConstructor.kind {
                // A constructor argument stays lazy: f[1] applies
                // it at a point without enumerating its domain.
                // Its free names capture the caller's
                // environment, so a callee parameter of the
                // same name does not make the constructor
                // evaluate in terms of itself.
                var lazy = AnalyzedOperator(
                    name: parameter.name, kind: .helper, parameters: [],
                    returnType: .int, expression: lazyConstructor,
                    line: expression.line)
                let captured = capturedBindings(
                    forBody: lazyConstructor,
                    excludingIDs: binders.flatMap(\.boundNameIDs),
                    environment: environment, operators: operators)
                lazy.capturedEnvironment = captured.environment
                lazy.capturedOperators = captured.operators
                operatorBindings.append((
                    parameter.nameID,
                    OperatorBox(
                        lazy,
                        isLazyConstructorArgument: true)))
                environmentBindings.append((
                    parameter.nameID,
                    lazyFunctionMarker))
                callCacheArguments = nil
                continue
            }
            do {
                let rawValue = try evaluate(
                    argument.value, environment: &environment,
                    operators: &operators, depth: depth, variables: variables
                )
                let argumentValue = parameter.type.isScalar
                    ? rawValue
                    : normalized(rawValue, as: parameter.type)
                environmentBindings.append((
                    parameter.nameID, argumentValue))
                callCacheArguments?.append(argumentValue)
            } catch let error {
                // TLC binds operator arguments lazily: an argument
                // whose evaluation fails only fails if the body
                // actually uses the parameter (F(TRUE, 1 \\div 0)
                // where the parameter sits in a dead branch).
                // Defer the error behind a marker the identifier
                // case rethrows on use. (Side effects of evaluating
                // the argument, such as PrintT, still happen.)
                if case .evaluation(let message) = error {
                    callCacheArguments = nil
                    environmentBindings.append((
                        parameter.nameID,
                        .modelValue("\u{1}deferred:" + message)))
                } else {
                    throw error
                }
            }
        }
        // Install in the pass that saves (slice 132):
        // three scans per binding become one, and
        // captured operators keep their box.
        let installedEnvironment = environment.install(
            environmentBindings)
        let installedOperators = operators.install(
            operatorBindings)
        defer {
            environment.restoreInstalled(installedEnvironment)
            operators.restoreInstalled(installedOperators)
        }
        return try evaluateOperatorCallBody(
            box: box,
            callCacheArguments: callCacheArguments,
            environment: &environment,
            operators: &operators, depth: depth,
            variables: variables)
    case .quantified(let isUniversal, let binders, let body):
        if binders.count == 1,
           mayNeedSetStreaming(binders[0].domain, operators: operators),
           let estimate = setStreamEstimate(
            of: binders[0].domain, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables),
           estimate.materializationFails
            || estimate.size > 2_000_000 {
            // A binder domain that cannot be
            // materialised: stream candidates with the
            // usual short-circuit. See SetStreamPlan.
            let binder = binders[0]
            let saved = environment.savedValues(
                forIDs: binder.boundNameIDs)
            defer { environment.restore(saved) }
            var decided: Bool?
            try streamSetElements(
                estimate.plan, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables
            ) { (candidate: Value, env: inout Environment,
                 ops: inout OperatorTable) throws(TLAError) -> Bool in
                if let tupleNames = binder.tupleNames {
                    guard let components = sequenceElements(
                        of: candidate),
                          components.count == tupleNames.count
                    else {
                        throw TLAError.evaluation(
                            message: "tuple binder "
                                + "'\(binder.name)' cannot "
                                + "destructure \(candidate)")
                    }
                    for (id, component) in zip(
                        binder.boundNameIDs, components
                    ) {
                        env.set(component, forID: id)
                    }
                } else {
                    env.set(candidate, forID: binder.nameID)
                }
                guard case .bool(let holds) = try evaluate(
                    body, environment: &env, operators: &ops,
                    depth: depth, variables: variables)
                else {
                    throw TLAError.evaluation(
                        message: "quantifier body did not "
                            + "evaluate to Bool")
                }
                if isUniversal, !holds {
                    decided = false
                    return false
                }
                if !isUniversal, holds {
                    decided = true
                    return false
                }
                return true
            }
            return .bool(decided ?? isUniversal)
        }
        if binders.count == 1, let tupleNames = binders[0].tupleNames {
            // Destructure lazily: a deciding element before a
            // malformed one stops the search, as in TLC.
            let domain = try evaluateBinderDomain(
                binders[0], environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            // Trail scoping through token locals,
            // as the set-builder path below
            // (slice 152).
            let firstToken = environment.binding(
                forID: binders[0].firstBoundNameID)
            let secondToken = binders[0].secondBoundNameID
                .map { environment.binding(forID: $0) }
            let extraTokens = tupleNames.count > 2
                ? environment.bindings(
                    forIDs: Array(
                        binders[0].boundNameIDs.dropFirst(2)))
                : []
            defer {
                environment.restoreBindings(extraTokens)
                if let secondToken {
                    environment.restore(secondToken)
                }
                environment.restore(firstToken)
            }
            for element in canonicalSetElements(domain) {
                guard let components = sequenceElements(of: element),
                      components.count == tupleNames.count else {
                    throw TLAError.evaluation(
                        message: "tuple binder '\(binders[0].name)' "
                            + "cannot destructure \(element)")
                }
                if !components.isEmpty {
                    environment.set(
                        components[0], for: firstToken)
                }
                if let secondToken {
                    environment.set(
                        components[1], for: secondToken)
                }
                for (token, component) in zip(
                    extraTokens, components.dropFirst(2)
                ) {
                    environment.set(component, for: token)
                }
                guard case .bool(let holds) = try evaluate(
                    body, environment: &environment, operators: &operators,
                    depth: depth, variables: variables
                ) else {
                    throw TLAError.evaluation(
                        message: "quantifier body did not evaluate to Bool")
                }
                if isUniversal, !holds { return .bool(false) }
                if !isUniversal, holds { return .bool(true) }
            }
            return .bool(isUniversal)
        }
        if binders.count == 1 {
            // Single plain binder (the tuple form is
            // above): iterate the domain directly
            // instead of building the domains array
            // and recursing through a search closure
            // per element (slice 143).
            let binder = binders[0]
            let domain = try evaluateBinderDomain(
                binder, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            guard domain.count <= 2_000_000 else {
                throw TLAError.evaluation(
                    message: "binder domains are too large to enumerate")
            }
            let token = environment.binding(
                forID: binder.nameID)
            defer { environment.restore(token) }
            for element in domain {
                environment.set(element, for: token)
                guard case .bool(let holds) = try evaluate(
                    body, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables
                ) else {
                    throw TLAError.evaluation(
                        message: "quantifier body did not "
                            + "evaluate to Bool")
                }
                if isUniversal, !holds { return .bool(false) }
                if !isUniversal, holds { return .bool(true) }
            }
            return .bool(isUniversal)
        }
        if binders.count == 2,
           binders[0].tupleNames == nil,
           binders[1].tupleNames == nil {
            // Two plain binders (MCCRDT's
            // `\A n, o \in Node` per successor):
            // nested loops over tokens located
            // once, instead of the recursive
            // search below allocating token
            // arrays per binder node (slice 151).
            // Domains evaluate up front in binder
            // order, the first binder varies
            // slowest, and short-circuiting is
            // the general path's.
            let (firstDomain, secondDomain) =
                try evaluateBinderPairDomains(
                    binders[0], binders[1],
                    combinationCap: 2_000_000,
                    environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)
            let firstToken = environment.binding(
                forID: binders[0].nameID)
            let secondToken = environment.binding(
                forID: binders[1].nameID)
            defer {
                environment.restore(secondToken)
                environment.restore(firstToken)
            }
            for first in firstDomain {
                environment.set(first, for: firstToken)
                for second in secondDomain {
                    environment.set(second, for: secondToken)
                    guard case .bool(let holds) = try evaluate(
                        body, environment: &environment,
                        operators: &operators, depth: depth,
                        variables: variables
                    ) else {
                        throw TLAError.evaluation(
                            message: "quantifier body did not "
                                + "evaluate to Bool")
                    }
                    if isUniversal, !holds {
                        return .bool(false)
                    }
                    if !isUniversal, holds {
                        return .bool(true)
                    }
                }
            }
            return .bool(isUniversal)
        }
        // Iterate binder domains recursively instead of
        // materialising the combinations array-of-arrays per
        // evaluation (\\A first, second \\in Participants in an
        // invariant built 49 bindings per successor). Domains
        // are evaluated up front, in binder order, as
        // binderCombinations does; the first binder varies
        // slowest, matching its order.
        var domains: [[Value]] = []
        var combinationCount = 1
        var sawEmptyDomain = false
        for binder in binders {
            let domain = try evaluateBinderDomain(
                binder, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            domains.append(domain)
            if domain.isEmpty { sawEmptyDomain = true }
            combinationCount *= max(domain.count, 1)
            guard sawEmptyDomain || combinationCount <= 2_000_000 else {
                throw TLAError.evaluation(
                    message: "binder domains are too large to enumerate")
            }
        }
        // Trail scoping with save/restore per binder: a
        // quantifier over five seats in an invariant copied
        // the environment five times per state before.
        func search(
            _ index: Int, environment: inout Environment,
            operators: inout OperatorTable
        ) throws(TLAError) -> Bool? {
            if index == binders.count {
                guard case .bool(let holds) = try evaluate(
                    body, environment: &environment, operators: &operators,
                    depth: depth, variables: variables
                ) else {
                    throw TLAError.evaluation(
                        message: "quantifier body did not evaluate to Bool")
                }
                if isUniversal, !holds { return false }
                if !isUniversal, holds { return true }
                return nil
            }
            let binder = binders[index]
            let tokens = environment.bindings(
                forIDs: binder.boundNameIDs)
            defer { environment.restoreBindings(tokens) }
            for element in domains[index] {
                if let tupleNames = binder.tupleNames {
                    guard let components = sequenceElements(of: element),
                          components.count == tupleNames.count else {
                        throw TLAError.evaluation(
                            message: "tuple binder '\(binder.name)' "
                                + "cannot destructure \(element)")
                    }
                    for (token, component) in zip(
                        tokens, components
                    ) {
                        environment.set(component, for: token)
                    }
                } else {
                    environment.set(element, for: tokens[0])
                }
                if let decided = try search(
                    index + 1, environment: &environment,
                    operators: &operators
                ) {
                    return decided
                }
            }
            return nil
        }
        if let decided = try search(
            0, environment: &environment, operators: &operators
        ) {
            return .bool(decided)
        }
        return .bool(isUniversal)
    case .setBuilder(let element, let binders, let predicate):
        // SpanTreeTest's Init domain
        // {E \in SUBSET (SUBSET Nodes) :
        //    \A e \in E : Cardinality(e) = 2}
        // is SUBSET {e \in SUBSET Nodes : Cardinality(e) = 2}:
        // enumerating SUBSET (SUBSET Nodes) first is the
        // blowup TLC's domain computation also avoids by
        // construction. The pattern is exact: a universal
        // predicate over the elements of the bound set.
        if binders.count == 1, binders[0].tupleNames == nil,
           case .identifier(let boundName) = element.kind,
           boundName == binders[0].name,
           case .unary(.subset, let subsetDomain) = binders[0].domain.kind,
           let predicate,
           case .quantified(true, let innerBinders, let innerBody)
               = predicate.kind,
           innerBinders.count == 1,
           innerBinders[0].tupleNames == nil,
           case .identifier(let innerDomain) = innerBinders[0].domain.kind,
           innerDomain == boundName {
            let filtered = Expr(
                .setBuilder(
                    element: Expr(
                        .identifier(innerBinders[0].name),
                        line: expression.line),
                    binders: [TLABinder(
                        name: innerBinders[0].name,
                        domain: subsetDomain)],
                    predicate: innerBody),
                line: expression.line)
            return try evaluate(
                Expr(.unary(.subset, filtered), line: expression.line),
                environment: &environment, operators: &operators,
                depth: depth, variables: variables)
        }
        if binders.count == 1,
           mayNeedSetStreaming(binders[0].domain, operators: operators),
           let estimate = setStreamEstimate(
            of: binders[0].domain, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables),
           estimate.materializationFails
            || estimate.size > 1_000_000 {
            // The binder domain cannot be materialised
            // (MCBinarySearch's Seq(Values) override):
            // generate candidates lazily and keep only
            // the survivors. See SetStreamPlan for the
            // order/duplication caveat in this regime.
            var elements: [Value] = []
            let binder = binders[0]
            let saved = environment.savedValues(
                forIDs: binder.boundNameIDs)
            defer { environment.restore(saved) }
            try streamSetElements(
                estimate.plan, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables
            ) { (candidate: Value, env: inout Environment,
                 ops: inout OperatorTable) throws(TLAError) -> Bool in
                if let tupleNames = binder.tupleNames {
                    guard let components = sequenceElements(
                        of: candidate),
                          components.count == tupleNames.count
                    else {
                        throw TLAError.evaluation(
                            message: "tuple binder "
                                + "'\(binder.name)' cannot "
                                + "destructure \(candidate)")
                    }
                    for (id, component) in zip(
                        binder.boundNameIDs, components
                    ) {
                        env.set(component, forID: id)
                    }
                } else {
                    env.set(candidate, forID: binder.nameID)
                }
                if let predicate {
                    let value = try evaluate(
                        predicate, environment: &env,
                        operators: &ops, depth: depth,
                        variables: variables)
                    guard case .bool(let holds) = value else {
                        throw TLAError.evaluation(
                            message: "set-builder predicate did "
                                + "not evaluate to Bool")
                    }
                    guard holds else { return true }
                }
                elements.append(try evaluate(
                    element, environment: &env, operators: &ops,
                    depth: depth, variables: variables))
                guard elements.count <= 100_000 else {
                    throw TLAError.evaluation(
                        message: "set builder is too large "
                            + "to enumerate")
                }
                return true
            }
            return .set(canonicalSetElements(elements))
        }
        if binders.count == 1 {
            // Single binder (GameOfLife's neighbour
            // points): iterate the domain directly
            // instead of building the domains array
            // and recursing through a collect closure
            // per element (slice 143).
            let binder = binders[0]
            let domain = try evaluateBinderDomain(
                binder, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            guard domain.count <= 1_000_000 else {
                throw TLAError.evaluation(
                    message: "binder domains are too large to enumerate")
            }
            var elements: [Value] = []
            elements.reserveCapacity(
                min(domain.count, 100_000))
            // Token locals instead of a token
            // array (and the plain binder's id
            // array behind it) per evaluation:
            // GameOfLife's neighbour points and
            // MCCRDT's single-binder builders
            // repeat this per successor
            // (slice 152). A tuple binder past
            // two components keeps tokens for
            // the rest, restored first.
            let firstToken = environment.binding(
                forID: binder.firstBoundNameID)
            let secondToken = binder.secondBoundNameID
                .map { environment.binding(forID: $0) }
            let extraTokens =
                (binder.tupleNames?.count ?? 1) > 2
                ? environment.bindings(
                    forIDs: Array(
                        binder.boundNameIDs.dropFirst(2)))
                : []
            defer {
                environment.restoreBindings(extraTokens)
                if let secondToken {
                    environment.restore(secondToken)
                }
                environment.restore(firstToken)
            }
            for entry in domain {
                if let tupleNames = binder.tupleNames {
                    guard let components = sequenceElements(
                        of: entry),
                          components.count == tupleNames.count
                    else {
                        throw TLAError.evaluation(
                            message: "tuple binder "
                                + "'\(binder.name)' cannot "
                                + "destructure \(entry)")
                    }
                    if !components.isEmpty {
                        environment.set(
                            components[0], for: firstToken)
                    }
                    if let secondToken {
                        environment.set(
                            components[1], for: secondToken)
                    }
                    for (token, component) in zip(
                        extraTokens, components.dropFirst(2))
                    {
                        environment.set(component, for: token)
                    }
                } else {
                    environment.set(entry, for: firstToken)
                }
                if let predicate {
                    let value = try evaluate(
                        predicate, environment: &environment,
                        operators: &operators, depth: depth,
                        variables: variables)
                    guard case .bool(let holds) = value else {
                        throw TLAError.evaluation(
                            message: "set-builder predicate did "
                                + "not evaluate to Bool")
                    }
                    guard holds else { continue }
                }
                elements.append(try evaluate(
                    element, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables))
                guard elements.count <= 100_000 else {
                    throw TLAError.evaluation(
                        message: "set builder is too large "
                            + "to enumerate")
                }
            }
            return .set(canonicalSetElements(elements))
        }
        if binders.count == 2,
           binders[0].tupleNames == nil,
           binders[1].tupleNames == nil {
            // Two plain binders (MCCRDT's Min
            // set-builder, GameOfLife's `Pos`):
            // nested loops over tokens located
            // once, as the quantifier path above
            // (slice 151).
            let (firstDomain, secondDomain) =
                try evaluateBinderPairDomains(
                    binders[0], binders[1],
                    combinationCap: 1_000_000,
                    environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)
            var elements: [Value] = []
            elements.reserveCapacity(min(
                firstDomain.count * secondDomain.count,
                100_000))
            let firstToken = environment.binding(
                forID: binders[0].nameID)
            let secondToken = environment.binding(
                forID: binders[1].nameID)
            defer {
                environment.restore(secondToken)
                environment.restore(firstToken)
            }
            for first in firstDomain {
                environment.set(first, for: firstToken)
                for second in secondDomain {
                    environment.set(second, for: secondToken)
                    if let predicate {
                        let value = try evaluate(
                            predicate,
                            environment: &environment,
                            operators: &operators,
                            depth: depth,
                            variables: variables)
                        guard case .bool(let holds) = value
                        else {
                            throw TLAError.evaluation(
                                message: "set-builder "
                                    + "predicate did not "
                                    + "evaluate to Bool")
                        }
                        guard holds else { continue }
                    }
                    elements.append(try evaluate(
                        element, environment: &environment,
                        operators: &operators, depth: depth,
                        variables: variables))
                    guard elements.count <= 100_000 else {
                        throw TLAError.evaluation(
                            message: "set builder is too large "
                                + "to enumerate")
                    }
                }
            }
            return .set(canonicalSetElements(elements))
        }
        // Iterate binder domains recursively instead of
        // materialising combinations (MCCRDT's Min
        // set-builder and result function constructor
        // built binding arrays per successor). Domains
        // evaluate up front in binder order, as
        // binderCombinations does.
        var domains: [[Value]] = []
        var combinationCount = 1
        var sawEmptyDomain = false
        for binder in binders {
            let domain = try evaluateBinderDomain(
                binder, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            domains.append(domain)
            if domain.isEmpty { sawEmptyDomain = true }
            combinationCount *= max(domain.count, 1)
            guard sawEmptyDomain || combinationCount <= 1_000_000 else {
                throw TLAError.evaluation(
                    message: "binder domains are too large to enumerate")
            }
        }
        var elements: [Value] = []
        func collect(
            _ index: Int, environment: inout Environment,
            operators: inout OperatorTable
        ) throws(TLAError) {
            if index == binders.count {
                if let predicate {
                    let value = try evaluate(
                        predicate, environment: &environment,
                        operators: &operators, depth: depth,
                        variables: variables)
                    guard case .bool(let holds) = value else {
                        throw TLAError.evaluation(
                            message: "set-builder predicate did "
                                + "not evaluate to Bool")
                    }
                    guard holds else { return }
                }
                elements.append(try evaluate(
                    element, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables))
                guard elements.count <= 100_000 else {
                    throw TLAError.evaluation(
                        message: "set builder is too large "
                            + "to enumerate")
                }
                return
            }
            let binder = binders[index]
            let tokens = environment.bindings(
                forIDs: binder.boundNameIDs)
            defer { environment.restoreBindings(tokens) }
            for entry in domains[index] {
                if let tupleNames = binder.tupleNames {
                    guard let components = sequenceElements(
                        of: entry),
                          components.count == tupleNames.count
                    else {
                        throw TLAError.evaluation(
                            message: "tuple binder "
                                + "'\(binder.name)' cannot "
                                + "destructure \(entry)")
                    }
                    for (token, component) in zip(
                        tokens, components
                    ) {
                        environment.set(component, for: token)
                    }
                } else {
                    environment.set(entry, for: tokens[0])
                }
                try collect(
                    index + 1, environment: &environment,
                    operators: &operators)
            }
        }
        try collect(
            0, environment: &environment, operators: &operators)
        return .set(canonicalSetElements(elements))
    case .functionConstructor(let binders, let body):
        if binders.count == 1 {
            // Single binder (GameOfLife's next grid,
            // MCCRDT's gossip view): iterate the
            // domain directly instead of building
            // the domains array, the key-component
            // array, and recursing through a build
            // closure per entry (slice 143).
            let binder = binders[0]
            let domain = try evaluateBinderDomain(
                binder, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            guard domain.count <= 1_000_000 else {
                throw TLAError.evaluation(
                    message: "binder domains are too large to enumerate")
            }
            var entries: [DictionaryEntry] = []
            entries.reserveCapacity(
                min(domain.count, 100_000))
            // Token locals, as the set-builder
            // path above (slice 152): MCCRDT's
            // gossip view and result constructors
            // and GameOfLife's next grid repeat
            // this per successor.
            let firstToken = environment.binding(
                forID: binder.firstBoundNameID)
            let secondToken = binder.secondBoundNameID
                .map { environment.binding(forID: $0) }
            let extraTokens =
                (binder.tupleNames?.count ?? 1) > 2
                ? environment.bindings(
                    forIDs: Array(
                        binder.boundNameIDs.dropFirst(2)))
                : []
            defer {
                environment.restoreBindings(extraTokens)
                if let secondToken {
                    environment.restore(secondToken)
                }
                environment.restore(firstToken)
            }
            for entry in domain {
                let key: Value
                if let tupleNames = binder.tupleNames {
                    guard let components = sequenceElements(
                        of: entry),
                          components.count == tupleNames.count
                    else {
                        throw TLAError.evaluation(
                            message: "tuple binder "
                                + "'\(binder.name)' cannot "
                                + "destructure \(entry)")
                    }
                    if !components.isEmpty {
                        environment.set(
                            components[0], for: firstToken)
                    }
                    if let secondToken {
                        environment.set(
                            components[1], for: secondToken)
                    }
                    for (token, component) in zip(
                        extraTokens, components.dropFirst(2))
                    {
                        environment.set(component, for: token)
                    }
                    key = .array(components)
                } else {
                    environment.set(entry, for: firstToken)
                    key = entry
                }
                entries.append(DictionaryEntry(
                    key: key,
                    value: try evaluate(
                        body, environment: &environment,
                        operators: &operators, depth: depth,
                        variables: variables)))
                guard entries.count <= 100_000 else {
                    throw TLAError.evaluation(
                        message: "function constructor domain "
                            + "is too large to enumerate")
                }
            }
            return .dictionary(entries)
        }
        if binders.count == 2,
           binders[0].tupleNames == nil,
           binders[1].tupleNames == nil {
            // Two plain binders: nested loops
            // over tokens located once, as the
            // quantifier and set-builder paths
            // above (slice 151). The key is the
            // pair tuple the general path builds
            // from its key-component array.
            let (firstDomain, secondDomain) =
                try evaluateBinderPairDomains(
                    binders[0], binders[1],
                    combinationCap: 1_000_000,
                    environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)
            var entries: [DictionaryEntry] = []
            entries.reserveCapacity(min(
                firstDomain.count * secondDomain.count,
                100_000))
            let firstToken = environment.binding(
                forID: binders[0].nameID)
            let secondToken = environment.binding(
                forID: binders[1].nameID)
            defer {
                environment.restore(secondToken)
                environment.restore(firstToken)
            }
            for first in firstDomain {
                environment.set(first, for: firstToken)
                for second in secondDomain {
                    environment.set(second, for: secondToken)
                    entries.append(DictionaryEntry(
                        key: .array([first, second]),
                        value: try evaluate(
                            body,
                            environment: &environment,
                            operators: &operators,
                            depth: depth,
                            variables: variables)))
                    guard entries.count <= 100_000 else {
                        throw TLAError.evaluation(
                            message: "function constructor "
                                + "domain is too large "
                                + "to enumerate")
                    }
                }
            }
            return .dictionary(entries)
        }
        var domains: [[Value]] = []
        var combinationCount = 1
        var sawEmptyDomain = false
        for binder in binders {
            let domain = try evaluateBinderDomain(
                binder, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            domains.append(domain)
            if domain.isEmpty { sawEmptyDomain = true }
            combinationCount *= max(domain.count, 1)
            guard sawEmptyDomain || combinationCount <= 1_000_000 else {
                throw TLAError.evaluation(
                    message: "binder domains are too large to enumerate")
            }
        }
        var entries: [DictionaryEntry] = []
        entries.reserveCapacity(min(combinationCount, 100_000))
        // Key components accumulate in one array,
        // appended and popped per binder, instead of
        // concatenating a fresh key array per node
        // (slice 132).
        var keyValues: [Value] = []
        keyValues.reserveCapacity(
            binders.reduce(0) { $0 + $1.boundNameIDs.count })
        func build(
            _ index: Int,
            environment: inout Environment,
            operators: inout OperatorTable
        ) throws(TLAError) {
            if index == binders.count {
                let key = binders.count == 1
                    && binders[0].tupleNames == nil
                    ? keyValues[0] : .array(keyValues)
                entries.append(DictionaryEntry(
                    key: key,
                    value: try evaluate(
                        body, environment: &environment,
                        operators: &operators, depth: depth,
                        variables: variables)))
                guard entries.count <= 100_000 else {
                    throw TLAError.evaluation(
                        message: "function constructor domain "
                            + "is too large to enumerate")
                }
                return
            }
            let binder = binders[index]
            let tokens = environment.bindings(
                forIDs: binder.boundNameIDs)
            defer { environment.restoreBindings(tokens) }
            for entry in domains[index] {
                if let tupleNames = binder.tupleNames {
                    guard let components = sequenceElements(
                        of: entry),
                          components.count == tupleNames.count
                    else {
                        throw TLAError.evaluation(
                            message: "tuple binder "
                                + "'\(binder.name)' cannot "
                                + "destructure \(entry)")
                    }
                    for (token, component) in zip(
                        tokens, components
                    ) {
                        environment.set(component, for: token)
                    }
                    keyValues.append(contentsOf: components)
                    try build(
                        index + 1,
                        environment: &environment,
                        operators: &operators)
                    keyValues.removeLast(components.count)
                } else {
                    environment.set(entry, for: tokens[0])
                    keyValues.append(entry)
                    try build(
                        index + 1,
                        environment: &environment,
                        operators: &operators)
                    keyValues.removeLast()
                }
            }
        }
        try build(
            0, environment: &environment,
            operators: &operators)
        return .dictionary(entries)
    case .functionSet(let domain, let codomain):
        let domainValue = try evaluate(domain, environment: &environment, operators: &operators, depth: depth, variables: variables)
        let codomainValue = try evaluate(codomain, environment: &environment, operators: &operators, depth: depth, variables: variables)
        // [{} -> T] is the singleton empty function and
        // [S -> {}] (S non-empty) is empty, even over Nat.
        if domainValue == .set([]) {
            return .set([.dictionary([])])
        }
        if domainValue == .infiniteSet(.any) {
            throw TLAError.evaluation(
                message: "Shouldn't call isEmpty() on value ANY")
        }
        if codomainValue == .set([]) {
            return .set([])
        }
        if case .infiniteSet = domainValue {
            return .infiniteSet(.functionSet(domain: domainValue, codomain: codomainValue))
        }
        if case .infiniteSet = codomainValue {
            return .infiniteSet(.functionSet(domain: domainValue, codomain: codomainValue))
        }
        let domainValues = try setElements(of: domainValue, context: "function-set domain")
        let codomainValues = try setElements(of: codomainValue, context: "function-set codomain")
        // Backtracking enumeration: the flatMap form
        // built every prefix array at every domain
        // element and copied it per codomain value
        // (GameOfLife's 65,536 grids; slice 132). The
        // cap is decided from the counts first, as the
        // intermediate counts only grow.
        var functionCount = 1
        for _ in domainValues {
            functionCount *= codomainValues.count
            guard functionCount <= 100_000 else {
                throw TLAError.evaluation(
                    message: "function set is too large to enumerate"
                )
            }
        }
        var functions: [Value] = []
        functions.reserveCapacity(functionCount)
        var entries: [DictionaryEntry] = []
        entries.reserveCapacity(domainValues.count)
        func buildFunction(_ index: Int) {
            if index == domainValues.count {
                functions.append(.dictionary(entries))
                return
            }
            for value in codomainValues {
                entries.append(DictionaryEntry(
                    key: domainValues[index], value: value))
                buildFunction(index + 1)
                entries.removeLast()
            }
        }
        buildFunction(0)
        // A scalar-container domain and codomain, each
        // in canonical order, enumerate functions in
        // canonical order already: adjacent functions
        // first differ where the codomain value
        // increases. Canonicalising then only
        // re-validated every grid (slice 132).
        func canonicalScalar(_ values: [Value]) -> Bool {
            guard values.allSatisfy({ isScalarContainer($0) })
            else { return false }
            for index in values.indices.dropFirst()
            where scalarContainerOrder(
                values[index - 1], values[index]) != -1 {
                return false
            }
            return true
        }
        if canonicalScalar(domainValues),
           canonicalScalar(codomainValues) {
            return .set(functions)
        }
        return .set(canonicalSetElements(functions))
    case .recordSet(let fields):
        var fieldValues: [(name: String, value: Value)] = []
        for field in fields {
            fieldValues.append((field.name, try evaluate(
                field.domain, environment: &environment,
                operators: &operators, depth: depth, variables: variables
            )))
        }
        if fieldValues.contains(where: { $0.value == .set([]) }) {
            return .set([])
        }
        if fieldValues.contains(where: {
            if case .infiniteSet = $0.value { return true }
            return false
        }) {
            return .infiniteSet(.recordSet(fieldValues.map {
                DictionaryEntry(key: .string($0.name), value: $0.value)
            }))
        }
        // Each field domain evaluates once (the
        // flatMap form evaluated it again to
        // enumerate), and records build by
        // backtracking as functions do above.
        var domains: [[Value]] = []
        var recordCount = 1
        for field in fieldValues {
            let values = try setElements(
                of: field.value,
                context: "record-set field '\(field.name)'")
            domains.append(values)
            recordCount *= values.count
            guard recordCount <= 100_000 else {
                throw TLAError.evaluation(message: "record set is too large to enumerate")
            }
        }
        var records: [Value] = []
        records.reserveCapacity(recordCount)
        var recordEntries: [DictionaryEntry] = []
        recordEntries.reserveCapacity(fields.count)
        func buildRecord(_ index: Int) {
            if index == fields.count {
                records.append(.dictionary(recordEntries))
                return
            }
            for value in domains[index] {
                recordEntries.append(DictionaryEntry(
                    key: .string(fields[index].name),
                    value: value))
                buildRecord(index + 1)
                recordEntries.removeLast()
            }
        }
        buildRecord(0)
        return .set(canonicalSetElements(records))
    default:
        throw TLAError.evaluation(message: "unreachable")
    }
}

extension Expr.Kind {
    var isFunctionConstructorOrConditional: Bool {
        switch self {
        case .functionConstructor, .conditional: return true
        default: return false
        }
    }

    /// Forms that apply at a point without enumerating a
    /// domain: a constructor, a conditional or EXCEPT over
    /// one, or a LET whose body is one.
    var isLazyFunctionForm: Bool {
        switch self {
        case .functionConstructor, .conditional, .except, .letIn:
            return true
        default: return false
        }
    }

    var isFunctionCall: Bool {
        if case .functionCall = self { return true }
        return false
    }
}

/// Applies a function constructor at one key
/// without enumerating its domain: the direct
/// `[x \in S |-> e][k]` form and a lazy
/// constructor definition read through a name
/// (GameOfLife's `sc[point]`) share it, so the
/// named form builds no synthetic index/literal
/// expression per application (slice 143).
// Binders and body are borrowed (slice 159):
// GameOfLife applies its grid constructor per
// cell per successor, and copying the binder
// array and body expression retained both per
// application. The multi-binder loops walk by
// index for the same reason (zip copied each
// binder).
private func applyFunctionConstructor(
    binders: borrowing [TLABinder],
    body: borrowing Expr,
    keyValue: Value,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value {
        // Trail scoping through tokens located once;
        // domain checks run before binding, as they
        // did against the unbound environment. The
        // single-binder form (GameOfLife's `sc[point]`
        // per neighbour point) builds no flatMap /
        // saved-values arrays (slice 143), and its
        // tokens are locals instead of a token array
        // per application (slice 152); the
        // multi-binder form keeps its token array.
        let firstToken = binders.count == 1
            ? environment.binding(
                forID: binders[0].firstBoundNameID)
            : nil
        let secondToken = binders.count == 1
            ? binders[0].secondBoundNameID.map {
                environment.binding(forID: $0)
            }
            : nil
        let extraTokens = binders.count == 1
            && (binders[0].tupleNames?.count ?? 1) > 2
            ? environment.bindings(
                forIDs: Array(
                    binders[0].boundNameIDs.dropFirst(2)))
            : []
        let tokens = binders.count == 1
            ? []
            : environment.bindings(
                forIDs: binders.flatMap(\.boundNameIDs))
        defer {
            environment.restoreBindings(tokens)
            environment.restoreBindings(extraTokens)
            if let secondToken {
                environment.restore(secondToken)
            }
            if let firstToken {
                environment.restore(firstToken)
            }
        }
        if binders.count == 1, let tupleNames = binders[0].tupleNames {
            // A function over 1..n converts to the tuple, as
            // in TLC's toTuple.
            guard let components = sequenceElements(of: keyValue),
                  components.count == tupleNames.count else {
                throw TLAError.evaluation(
                    message: "function applied to \(keyValue), "
                        + "outside its tuple domain"
                )
            }
            guard try isMember(
                keyValue, ofSetExpression: binders[0].domain,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables
            ) else {
                throw TLAError.evaluation(
                    message: "function applied outside its domain "
                        + "at \(keyValue)"
                )
            }
            if !components.isEmpty, let firstToken {
                environment.set(
                    components[0], for: firstToken)
            }
            if let secondToken {
                environment.set(
                    components[1], for: secondToken)
            }
            for (token, component) in zip(
                extraTokens, components.dropFirst(2)
            ) {
                environment.set(component, for: token)
            }
        } else if binders.count == 1 {
            guard try isMember(
                keyValue, ofSetExpression: binders[0].domain,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables
            ) else {
                throw TLAError.evaluation(
                    message: "function applied outside its domain "
                        + "at \(keyValue)"
                )
            }
            if let firstToken {
                environment.set(keyValue, for: firstToken)
            }
        } else {
            guard case .array(let components) = keyValue,
                  components.count == binders.count else {
                throw TLAError.evaluation(
                    message: "function applied to \(keyValue), "
                        + "outside its domain"
                )
            }
            for position in binders.indices {
                let component = components[position]
                guard try isMember(
                    component,
                    ofSetExpression: binders[position].domain,
                    environment: &environment, operators: &operators,
                    depth: depth, variables: variables
                ) else {
                    throw TLAError.evaluation(
                        message: "function applied outside its "
                            + "domain at \(keyValue)"
                    )
                }
            }
            for position in binders.indices {
                let component = components[position]
                if let tupleNames = binders[position].tupleNames {
                    // A tuple binder among plain binders
                    // destructures its component (a function
                    // over 1..n converts, as in toTuple).
                    guard let parts = sequenceElements(
                        of: component),
                        parts.count == tupleNames.count else {
                        throw TLAError.evaluation(
                            message: "function applied to "
                                + "\(keyValue), outside its "
                                + "tuple domain")
                    }
                    for (id, part) in zip(
                        binders[position].boundNameIDs, parts) {
                        environment.set(part, forID: id)
                    }
                } else {
                    environment.set(
                        component,
                        forID: binders[position].nameID)
                }
            }
        }
        return try evaluate(
            body, environment: &environment, operators: &operators, depth: depth, variables: variables
        )
}

@inline(never)
private func evaluateExceptAndControl(
    _ expression: borrowing Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value {
    switch expression.kind {
    case .except(let base, let updates):
        var result = try evaluate(
            base, environment: &environment, operators: &operators, depth: depth, variables: variables
        )
        // Updates are read by index and borrowed
        // into `applyingExcept`: iterating copied
        // each update (its path array and value
        // expression) per EXCEPT, and the recursion
        // copied it again per path level (slice 147).
        for index in updates.indices {
            result = try applyingExcept(
                updates[index], to: consume result,
                environment: &environment, operators: &operators, depth: depth, variables: variables
            )
        }
        return result
    case .tlaIndex(let base, let key):
        // Applying a function constructor at a point must not
        // enumerate its domain: [x \in Nat |-> x + 1][41] is 42 in
        // TLC, and the unapplied branches stay unevaluated.
        switch base.kind {
        case .functionConstructor(let binders, let body):
            let keyValue = try evaluate(
                key, environment: &environment, operators: &operators,
                depth: depth, variables: variables
            )
            return try applyFunctionConstructor(
                binders: binders, body: body,
                keyValue: keyValue,
                environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
        case .conditional(let condition, let thenExpr, let elseExpr):
            guard case .bool(let holds) = try evaluate(
                condition, environment: &environment, operators: &operators,
                depth: depth, variables: variables
            ) else {
                throw TLAError.evaluation(message: "IF condition is not Bool")
            }
            return try evaluate(
                Expr(
                    .tlaIndex(base: holds ? thenExpr : elseExpr, key: key),
                    line: expression.line, column: expression.column
                ),
                environment: &environment, operators: &operators, depth: depth, variables: variables
            )
        case .except(let exceptBase, let updates):
            // [f EXCEPT ![k] = v][key]: only updates whose first
            // path component is the indexed key matter, so a lazy
            // base ([x \in Nat |-> ...]) is applied at that key
            // alone instead of enumerated.
            let keyValue = try evaluate(
                key, environment: &environment, operators: &operators,
                depth: depth, variables: variables
            )
            var result = try evaluate(
                Expr(.tlaIndex(base: exceptBase, key: key), line: expression.line, column: expression.column),
                environment: &environment, operators: &operators,
                depth: depth, variables: variables
            )
            for index in updates.indices {
                guard let component = updates[index].path.first else {
                    result = try applyingExcept(
                        updates[index], to: consume result,
                        environment: &environment, operators: &operators,
                        depth: depth, variables: variables)
                    continue
                }
                let componentKey: Value
                switch component {
                case .key(let keyExpression):
                    componentKey = try evaluate(
                        keyExpression, environment: &environment,
                        operators: &operators, depth: depth,
                        variables: variables)
                case .field(let name):
                    componentKey = .string(name)
                }
                guard valuesEqual(componentKey, keyValue) else { continue }
                result = try applyingExcept(
                    updates[index], pathIndex: 1, to: consume result,
                    environment: &environment, operators: &operators,
                    depth: depth, variables: variables)
            }
            return result
        case .letIn(let bindings, let body):
            if case .identifier(let boundName) = body.kind,
               let binding = bindings.first(where: { $0.name == boundName }),
               binding.value.kind.isLazyFunctionForm {
                // LET f == [x \in S |-> ...] IN f[k]: apply the
                // constructor at k without enumerating S.
                let others = bindings.filter { $0.name != boundName }
                let applied = Expr(
                    .tlaIndex(base: binding.value, key: key),
                    line: expression.line, column: expression.column)
                return try evaluate(
                    others.isEmpty
                        ? applied
                        : Expr(
                            .letIn(bindings: others, body: applied),
                            line: expression.line, column: expression.column),
                    environment: &environment, operators: &operators,
                    depth: depth, variables: variables)
            }
            return try evaluate(
                Expr(
                    .letIn(
                        bindings: bindings,
                        body: Expr(
                            .tlaIndex(base: body, key: key),
                            line: expression.line, column: expression.column
                        )
                    ),
                    line: expression.line, column: expression.column
                ),
                environment: &environment, operators: &operators, depth: depth, variables: variables
            )
        case .tlaIndex(let innerBase, let innerKey):
            // [k \in S |-> [y \in T |-> e]][a][b]: the outer
            // application yields the inner constructor with k
            // bound, still lazy. An identifier base is
            // classified from one environment scan first
            // (slice 161): a plain bound function
            // (MCCRDT's counter[n][o] per successor)
            // never reaches the operator-table shape
            // probe, and the entry index the scan found
            // is the one the plain path reads. Only an
            // unbound name or the lazy marker asks the
            // table whether a constructor definition
            // applies. Evaluation order is unchanged:
            // classification (and a deferred error)
            // before the inner key, the inner lookup
            // before the outer key, the outer key
            // before a non-function inner value fails.
            var outerConstructor: Expr?
            if case .functionConstructor = innerBase.kind {
                outerConstructor = innerBase
            } else if case .identifier = innerBase.kind {
                let entryIndex = environment.index(
                    ofID: innerBase.nameID)
                var readsDefinition = entryIndex == nil
                if let entryIndex {
                    switch identifierBinding(
                        of: environment.entries[entryIndex]
                            .value) {
                    case .deferred(let message):
                        throw TLAError.evaluation(
                            message: message)
                    case .plain:
                        // The inner lookup decides an
                        // entry index in the borrowed
                        // bound value, and the outer
                        // key applies to that entry
                        // borrowed in place (slice 150).
                        // The entry is revalidated
                        // after each key evaluates; a
                        // reshaped environment falls
                        // back to the generic inner
                        // read, as the single-index
                        // path does.
                        let innerKeyValue = try evaluate(
                            innerKey,
                            environment: &environment,
                            operators: &operators,
                            depth: depth,
                            variables: variables)
                        if entryIndex
                                < environment.entries.count,
                           environment.entries[entryIndex]
                               .id == innerBase.nameID {
                            let innerIndex =
                                try tlaApplyIndex(
                                    environment
                                        .entries[entryIndex]
                                        .value,
                                    key: innerKeyValue)
                            let keyValue = try evaluate(
                                key,
                                environment: &environment,
                                operators: &operators,
                                depth: depth,
                                variables: variables)
                            if entryIndex
                                    < environment.entries
                                        .count,
                               environment
                                   .entries[entryIndex].id
                                   == innerBase.nameID,
                               let applied =
                                   try tlaApplyNestedEntry(
                                       environment
                                           .entries[
                                               entryIndex]
                                           .value,
                                       innerIndex: innerIndex,
                                       innerKey:
                                           innerKeyValue,
                                       key: keyValue) {
                                return applied
                            }
                            let baseValue = try evaluate(
                                base,
                                environment: &environment,
                                operators: &operators,
                                depth: depth,
                                variables: variables)
                            return try tlaApply(
                                baseValue, key: keyValue)
                        }
                    case .lazyFunction:
                        readsDefinition = true
                    }
                }
                if readsDefinition,
                   let shape = operators.boxShape(
                       id: innerBase.nameID),
                   shape.parameterCount == 0,
                   shape.isFunctionConstructorDefinition,
                   let box = operators.box(
                       id: innerBase.nameID),
                   !box.hasCaptures,
                   case .functionConstructor
                       = box.expression.kind {
                    outerConstructor = box.expression
                }
            }
            if let outerConstructor,
               case .functionConstructor(let binders, let body)
                   = outerConstructor.kind,
               binders.count == 1,
               body.kind.isFunctionConstructorOrConditional {
                let substituted = substituting(body, assignments: [
                    (name: binders[0].name, value: innerKey),
                ])
                return try evaluate(
                    Expr(
                        .tlaIndex(base: substituted, key: key),
                        line: expression.line, column: expression.column),
                    environment: &environment, operators: &operators,
                    depth: depth, variables: variables)
            }
        case .functionCall(_, let arguments):
            if let box = operators.box(id: base.nameID),
               box.parameterCount == arguments.count,
               !box.hasCaptures,
               box.expression.kind.isLazyFunctionForm {
                let substituted = substituting(
                    box.expression,
                    assignments: zip(
                        box.parameters, arguments
                    ).map { parameter, argument in
                (name: parameter.name, value: argument.value)
            })
                return try evaluate(
                    Expr(
                        .tlaIndex(base: substituted, key: key),
                        line: expression.line, column: expression.column),
                    environment: &environment, operators: &operators,
                    depth: depth, variables: variables)
            }
        case .identifier:
            // A plain bound function (the state-variable
            // read MCCRDT repeats per successor) applies
            // borrowed in place: evaluating the base
            // copied the whole function value out of the
            // environment and released it after the
            // lookup (slice 139). The binding is
            // classified before the key evaluates, as
            // the generic path reads the base first: a
            // deferred error rethrows here, and the lazy
            // marker falls through to the constructor
            // application below. The entry index is
            // revalidated after the key evaluates; a
            // reshaped environment falls back to the
            // generic read.
            if let entryIndex = environment.index(
                ofID: base.nameID) {
                switch identifierBinding(
                    of: environment.entries[entryIndex].value) {
                case .deferred(let message):
                    throw TLAError.evaluation(message: message)
                case .plain:
                    let keyValue = try evaluate(
                        key, environment: &environment,
                        operators: &operators, depth: depth,
                        variables: variables)
                    if entryIndex < environment.entries.count,
                       environment.entries[entryIndex].id
                           == base.nameID {
                        return try tlaApply(
                            environment.entries[entryIndex].value,
                            key: keyValue)
                    }
                    // The key already evaluated once; only
                    // the base read repeats generically.
                    let baseValue = try evaluate(
                        base, environment: &environment,
                        operators: &operators, depth: depth,
                        variables: variables)
                    return try tlaApply(baseValue, key: keyValue)
                case .lazyFunction:
                    break
                }
            }
            // LET f == [x \in S |-> ...] IN f[k], or a top-level
            // operator defined as a function constructor: apply
            // at k without enumerating S. The constructor's
            // free names resolve in the scope it was written
            // in (its captured bindings), not the caller's:
            // a lazy constructor argument bound to a
            // parameter named like a LET binding it reads
            // otherwise applies itself forever. The key
            // still reads the caller's scope.
            // Reaching here, the binding above was
            // absent or the lazy marker (plain and
            // deferred returned or threw), so only
            // the operator definition can apply;
            // rescanning the environment for the
            // bound value repeated the index scan
            // per lazy application (slice 149).
            if let box = operators.box(id: base.nameID),
               box.parameterCount == 0,
               box.expression.kind.isLazyFunctionForm {
                guard depth < 10_000 else {
                    throw TLAError.evaluation(
                        message: "operator nesting too deep")
                }
                let keyValue = try evaluate(
                    key, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)
                // A constructor definition applies
                // directly, with its captures installed
                // as-is: building a synthetic index /
                // literal expression and mapping the
                // captures to tuple arrays per
                // application was GameOfLife's
                // `sc[point]` traffic (slice 143).
                // Other lazy forms keep the synthetic
                // expression, whose shape they need.
                if case .functionConstructor(
                    let binders, let body)
                    = box.expression.kind
                {
                    if !box.hasCaptures {
                        return try applyFunctionConstructor(
                            binders: binders, body: body,
                            keyValue: keyValue,
                            environment: &environment,
                            operators: &operators,
                            depth: depth + 1,
                            variables: variables)
                    }
                    let installedEnvironment =
                        environment.install(
                            box.capturedEnvironment)
                    let installedOperators =
                        operators.install(
                            box.capturedOperators)
                    defer {
                        environment.restoreInstalled(
                            installedEnvironment)
                        operators.restoreInstalled(
                            installedOperators)
                    }
                    return try applyFunctionConstructor(
                        binders: binders, body: body,
                        keyValue: keyValue,
                        environment: &environment,
                        operators: &operators,
                        depth: depth + 1,
                        variables: variables)
                }
                let applied = Expr(
                    .tlaIndex(
                        base: box.expression,
                        key: Expr(
                            .literal(keyValue),
                            line: key.line, column: key.column)),
                    line: expression.line,
                    column: expression.column)
                if !box.hasCaptures {
                    return try evaluate(
                        applied, environment: &environment,
                        operators: &operators, depth: depth + 1,
                        variables: variables)
                }
                let installedEnvironment = environment.install(
                    box.capturedEnvironment)
                let installedOperators = operators.install(
                    box.capturedOperators)
                defer {
                    environment.restoreInstalled(
                        installedEnvironment)
                    operators.restoreInstalled(installedOperators)
                }
                return try evaluate(
                    applied, environment: &environment,
                    operators: &operators, depth: depth + 1,
                    variables: variables)
            }
        default:
            break
        }
        let baseValue = try evaluate(
            base, environment: &environment, operators: &operators, depth: depth, variables: variables
        )
        let keyValue = try evaluate(
            key, environment: &environment, operators: &operators, depth: depth, variables: variables
        )
        return try tlaApply(baseValue, key: keyValue)
    case .choose(let binder, let body):
        if binder.tupleNames == nil,
           case .unary(.subset, let subsetInner) = binder.domain.kind {
            // CHOOSE over SUBSET S enumerates subsets lazily in
            // TLC's order (by size, then canonical), so a witness
            // is found without materialising 2^|S| subsets.
            let base = try setElements(
                of: evaluate(
                    subsetInner, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables),
                context: "SUBSET operand")
            try validateComparableElements(base)
            let elements = chooseOrdered(canonicalSetElements(base))
            let saved = environment.savedValues(forIDs: [binder.nameID])
            defer { environment.restore(saved) }
            func test(
                _ subset: [Value],
                environment: inout Environment,
                operators: inout OperatorTable
            ) throws(TLAError) -> Bool {
                environment.set(
                    .set(canonicalSetElements(subset)),
                    forID: binder.nameID)
                guard case .bool(let holds) = try evaluate(
                    body, environment: &environment, operators: &operators,
                    depth: depth, variables: variables
                ) else {
                    throw TLAError.evaluation(
                        message: "CHOOSE body did not evaluate to Bool")
                }
                return holds
            }
            for size in 0...elements.count {
                // Combinations of this size in canonical order,
                // generated one at a time.
                var indices = Array(0..<size)
                while true {
                    let subset = indices.map { elements[$0] }
                    if try test(
                        subset, environment: &environment,
                        operators: &operators
                    ) {
                        return .set(canonicalSetElements(subset))
                    }
                    var pivot = size - 1
                    while pivot >= 0,
                          indices[pivot] == elements.count - size + pivot {
                        pivot -= 1
                    }
                    if pivot < 0 { break }
                    indices[pivot] += 1
                    for position in (pivot + 1)..<size {
                        indices[position] = indices[position - 1] + 1
                    }
                }
            }
            throw TLAError.evaluation(
                message: "CHOOSE has no witness in its domain "
                    + "(undefined in TLA+)")
        }
        if let tupleNames = binder.tupleNames {
            // Destructure lazily in canonical order: a witness
            // before a malformed element stops the search, as in
            // TLC, instead of failing on the whole domain first.
            let domain: [Value]
            if let elements = boundSetDomainElements(
                binder.domain, environment: environment)
            {
                domain = elements
            } else {
                domain = try setElements(
                    of: evaluate(
                        binder.domain,
                        environment: &environment,
                        operators: &operators, depth: depth,
                        variables: variables),
                    context:
                        "domain of binder '\(binder.name)'")
            }
            let saved = environment.savedValues(
                forIDs: binder.boundNameIDs)
            defer { environment.restore(saved) }
            for element in chooseOrdered(canonicalSetElements(domain)) {
                // A function over 1..n equals the tuple, so it
                // destructures too (TLC rejects it; that is a
                // flagged TLC bug).
                guard let components = sequenceElements(of: element),
                      components.count == tupleNames.count else {
                    throw TLAError.evaluation(
                        message: "tuple binder '\(binder.name)' cannot "
                            + "destructure \(element)")
                }
                for (id, component) in zip(
                    binder.boundNameIDs, components
                ) {
                    environment.set(component, forID: id)
                }
                guard case .bool(let holds) = try evaluate(
                    body, environment: &environment, operators: &operators,
                    depth: depth, variables: variables
                ) else {
                    throw TLAError.evaluation(
                        message: "CHOOSE body did not evaluate to Bool")
                }
                if holds { return element }
            }
            throw TLAError.evaluation(
                message: "CHOOSE has no witness in its domain "
                    + "(undefined in TLA+)")
        }
        // A plain binder iterates its domain directly:
        // binderCombinations materialised one binding
        // array per candidate before the first witness
        // test, and GameOfLife's Sum reaches
        // `CHOOSE x \in S : TRUE` once per neighbour
        // point per cell per state, where the first
        // candidate always wins (slice 137; the
        // profile put binderCombinations at about a
        // fifth of that run). Domain evaluation,
        // normalisation failure, CHOOSE order, and the
        // enumeration cap match binderCombinations.
        let domain: [Value]
        if let elements = boundSetDomainElements(
            binder.domain, environment: environment)
        {
            domain = elements
        } else {
            if let name = unboundInfiniteSetName(
                binder.domain, environment: environment,
                operators: operators) {
                throw TLAError.evaluation(
                    message: "cannot enumerate the infinite set \(name) "
                        + "for binder '\(binder.name)'; bound it with a finite set"
                )
            }
            domain = try setElements(
                of: evaluate(
                    binder.domain, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables),
                context: "domain of binder '\(binder.name)'")
        }
        // A canonical int-pair domain (GameOfLife's
        // neighbour points, one CHOOSE per point)
        // compares pairwise and is already in
        // CHOOSE order, so the validation and
        // ordering walks over the same tuples are
        // both decided by the one fused pass; any
        // other domain keeps both walks, in the
        // same order (slice 149).
        let canonicalIntPairs = isCanonicalIntPairSet(domain)
        if !canonicalIntPairs {
            try validateComparableElements(domain)
        }
        guard domain.count <= 1_000_000 else {
            throw TLAError.evaluation(
                message: "binder domains are too large to enumerate")
        }
        // A literal body decides every candidate
        // the same way (GameOfLife's Sum reaches
        // `CHOOSE x \in S : TRUE` once per
        // neighbour point): the first candidate
        // in CHOOSE order is the witness, and
        // binding it to evaluate the literal
        // bought nothing. Domain evaluation,
        // validation, and the cap above keep
        // their order, so an incomparable or
        // over-cap domain still fails first
        // (slice 153).
        if case .literal(.bool(let holds)) = body.kind {
            if holds,
               let first = (canonicalIntPairs
                   ? domain
                   : chooseOrdered(domain)).first {
                return first
            }
            throw TLAError.evaluation(
                message: "CHOOSE has no witness in its domain (undefined in TLA+)"
            )
        }
        let token = environment.binding(forID: binder.nameID)
        defer { environment.restore(token) }
        for element in canonicalIntPairs
            ? domain : chooseOrdered(domain) {
            environment.set(element, for: token)
            let value = try evaluate(
                body, environment: &environment, operators: &operators, depth: depth, variables: variables
            )
            guard case .bool(let holds) = value else {
                throw TLAError.evaluation(message: "CHOOSE body did not evaluate to Bool")
            }
            if holds { return element }
        }
        throw TLAError.evaluation(
            message: "CHOOSE has no witness in its domain (undefined in TLA+)"
        )
    case .letIn(let bindings, let body):
        // The binding ids once, on the node:
        // mapping them per use allocated arrays
        // per LET evaluation (GameOfLife's
        // score LET per cell per state; slices
        // 144, 153).
        let bindingIDs = expression.letBindingIDs
        // A LET binding shadows an environment entry of the
        // same name (a state variable, a parameter, a binder):
        // identifier reads consult the environment first, so
        // without this the variable wins over the LET operator
        // and `LET x == 5 IN x` reads the state variable. The
        // lazy-function marker makes the read evaluate the
        // binding's expression instead, on use, as TLC does.
        // Markers install through tokens and operator boxes
        // through the replace that saves the previous box:
        // the saved-values / saved-operators snapshots and
        // their restore scans ran per LET evaluation, which
        // GameOfLife's `score` LET repeats per cell per
        // state (slice 145).
        var markerTokens: [Environment.Binding] = []
        markerTokens.reserveCapacity(bindings.count)
        for index in bindings.indices {
            let token = environment.binding(
                forID: bindingIDs[index])
            markerTokens.append(token)
            environment.set(lazyFunctionMarker, for: token)
        }
        var installed: [(id: Int, previous: OperatorBox?)] = []
        installed.reserveCapacity(bindings.count)
        defer {
            for entry in installed.reversed() {
                operators.setBox(
                    entry.previous, forID: entry.id)
            }
            environment.restoreBindings(markerTokens)
        }
        for (index, binding) in bindings.enumerated() {
            // The binding's free names resolve where the
            // LET is written, not where it is read: a
            // binder in the body shadowing one of them
            // must not capture the value. Capture the
            // environment and operators in scope here,
            // as a LAMBDA does. The LET names themselves
            // stay dynamic so recursive and mutually
            // recursive bindings read the installed
            // operators.
            let excluded = binding.parameterIDs.isEmpty
                ? bindingIDs
                : binding.parameterIDs + bindingIDs
            let captured = capturedBindingsWithMentions(
                forBody: binding.value, excludingIDs: excluded,
                environment: environment, operators: operators)
            let cacheFirstValue = letValueCacheEligible(
                binding, body: body, operators: operators)
            // Reuse the box a previous evaluation of
            // this LET node built for this binding
            // when nothing it read has changed
            // (slice 145): the captures match, and
            // every sibling it mentions is already
            // installed as the very same box. A
            // self-mention (recursion) or a sibling
            // installed later (its box at read time
            // is not the one in scope now) never
            // reuses, so dynamic sibling resolution
            // is unchanged where it matters.
            var siblings: [CapturedOperator] = []
            var reusable = true
            func considerMention(_ id: Int) {
                guard bindingIDs.contains(id) else { return }
                if id == binding.nameID {
                    reusable = false
                    return
                }
                if siblings.contains(where: { $0.id == id }) {
                    return
                }
                guard let siblingIndex = bindingIDs
                    .firstIndex(of: id),
                    siblingIndex < index,
                    let siblingBox = operators.box(id: id)
                else {
                    reusable = false
                    return
                }
                siblings.append(CapturedOperator(
                    id: id, box: siblingBox))
            }
            for id in captured.calls { considerMention(id) }
            for id in captured.identifiers {
                considerMention(id)
            }
            // A binding capturing environment
            // values keys its reuse on them, and
            // hashing/comparing the captures per
            // evaluation cost more than rebuilding
            // the box and value saved (GameOfLife's
            // `points`, keyed on the cell, measured
            // flat-to-slower with reuse and faster
            // without; slice 145). Re-measured in
            // slice 160 with the capture hash and
            // the multi-entry cache: still slower
            // (GameOfLife N=3 x10 about +1%), so
            // capture-free bindings -- `nbrs`,
            // MCCRDT's `Max` -- reuse
            // unconditionally on the sibling
            // identities above, and capturing
            // bindings do not reuse.
            if !captured.environment.isEmpty {
                reusable = false
            }
            let box: OperatorBox
            if reusable,
               let reused = expression.letBox(
                   bindingIndex: index,
                   capturedEnvironment: captured.environment,
                   capturedOperators: captured.operators,
                   siblings: siblings,
                   cacheFirstValue: cacheFirstValue)
            {
                box = reused
            } else {
                var analyzed = AnalyzedOperator(
                    name: binding.name,
                    kind: .helper,
                    parameters: zip(
                        binding.parameters,
                        binding.parameterIDs
                    ).map {
                        AnalyzedParameter(
                            label: nil, name: $0.0,
                            type: .int,
                            line: expression.line,
                            nameID: $0.1)
                    },
                    returnType: .int,
                    expression: binding.value,
                    line: expression.line,
                    operatorParameters:
                        binding.operatorParameters,
                    nameID: binding.nameID
                )
                analyzed.capturedEnvironment =
                    captured.environment
                analyzed.capturedOperators = captured.operators
                analyzed.cacheFirstValue = cacheFirstValue
                box = OperatorBox(analyzed)
                if reusable {
                    expression.storeLetBox(
                        Expr.LetBoxCacheEntry(
                            bindingIndex: index,
                            capturedEnvironment:
                                captured.environment,
                            capturedOperators:
                                captured.operators,
                            siblings: siblings,
                            cacheFirstValue: cacheFirstValue,
                            box: box))
                }
            }
            installed.append((
                id: binding.nameID,
                previous: operators.replaceBox(
                    box, forID: binding.nameID)))
        }
        return try evaluate(
            body, environment: &environment, operators: &operators, depth: depth, variables: variables
        )
    case .prime(let inner):
        // A primed variable reads the successor value when the
        // environment carries one under "name'" (deferred
        // PickSuccessor guards); otherwise it is outside an
        // action or step predicate.
        if case .identifier(let name) = inner.kind,
           let value = environment[name + "'"] {
            return value
        }
        // TLCGet("level")' is the successor's level.
        if case .functionCall(let name, let arguments) = inner.kind,
           name == "TLCGet", arguments.count == 1,
           case .literal(.string("level")) = arguments[0].value.kind {
            return .int(TLCRuntime.shared.level + 1)
        }
        // A primed expression evaluates in the successor state:
        // plain variables swap to their primed values.
        if (copy variables).contains(where: { environment[$0 + "'"] != nil }) {
            var swapped = copy environment
            for variable in copy variables {
                if let value = environment[variable + "'"] {
                    swapped[variable] = value
                }
            }
            return try evaluate(
                inner, environment: &swapped, operators: &operators,
                depth: depth + 1, variables: variables)
        }
        throw TLAError.evaluation(
            message: "primed expression outside an action or step predicate"
        )
    case .enabled(let action):
        // ENABLED A: some assignment to the primed variables
        // satisfies A in the current state. The predicate solver
        // enumerates the finite domains A's constraints determine.
        var solver = PredicateSolver(
            variables: copy variables, operators: copy operators, primed: true
        )
        solver.solutionLimit = 1
        let solutions = try solver.solve(
            action, environment: environment, bound: [],
            assignment: [:], domains: [:], depth: depth
        )
        return .bool(!solutions.isEmpty)
    case .label(_, let body):
        return try evaluate(
            body, environment: &environment, operators: &operators,
            depth: depth, variables: variables
        )
    case .subexpression(let base, let selector):
        let selected = try selectSubexpression(
            base: base, selector: selector, operators: operators
        )
        return try evaluate(
            selected, environment: &environment, operators: &operators,
            depth: depth, variables: variables
        )
    case .subexpressionApply(let base, let arguments):
        let instantiated = try instantiateSubexpression(
            base: base, arguments: arguments, operators: operators
        )
        return try evaluate(
            instantiated, environment: &environment,
            operators: &operators, depth: depth, variables: variables
        )
    case .actionCompose(let left, let right):
        // A step-predicate reading: some intermediate
        // state satisfies the left action from the
        // current state, and the right action from the
        // intermediate state to the primed values in
        // the environment. The left action must assign
        // every variable the right one reads unprimed;
        // an unassigned intermediate value is
        // existential over all values, which evaluation
        // cannot decide by reading the current state.
        var solver = PredicateSolver(
            variables: copy variables, operators: copy operators,
            primed: true
        )
        let intermediates = try solver.solve(
            left, environment: environment, bound: [],
            assignment: [:], domains: [:], depth: depth
        )
        let readVariables = unprimedVariablesRead(
            in: right, operators: operators, variables: variables)
        for intermediate in intermediates {
            let missing = readVariables.filter {
                intermediate[$0] == nil
            }
            guard missing.isEmpty else {
                throw TLAError.evaluation(
                    message: "action composition: the left action "
                        + "does not assign "
                        + missing.sorted().joined(separator: ", ")
                        + ", which the right action reads")
            }
            var intermediateEnvironment = copy environment
            for (name, value) in intermediate {
                intermediateEnvironment[name] = value
            }
            let value = try evaluate(
                right, environment: &intermediateEnvironment,
                operators: &operators, depth: depth,
                variables: variables)
            guard case .bool(let holds) = value else {
                throw TLAError.evaluation(
                    message: "action composition operand did not "
                        + "evaluate to Bool")
            }
            if holds { return .bool(true) }
        }
        return .bool(false)
    case .unchanged:
        throw TLAError.evaluation(message: "UNCHANGED outside an action")
    case .always, .eventually, .leadsTo, .actionBox, .actionDiamond, .fairness:
        throw TLAError.evaluation(
            message: "temporal formula where a state predicate was expected"
        )
    case .trap(let message):
        throw TLAError.evaluation(message: message)
    case .lambda:
        throw TLAError.evaluation(
            message: "a LAMBDA is not a value; pass it to an operator "
                + "parameter or a higher-order builtin"
        )
    default:
        throw TLAError.evaluation(message: "unreachable")
    }
}

/// Direct child expressions, for label search.
func expressionChildren(of expression: Expr) -> [Expr] {
    switch expression.kind {
    case .unary(_, let inner), .unwrap(let inner), .tail(let inner),
         .prime(let inner), .unchanged(let inner),
         .always(let inner), .eventually(let inner),
         .enabled(let inner), .label(_, let inner),
         .subexpression(let inner, _):
        return [inner]
    case .subexpressionApply(let base, let arguments):
        return [base] + arguments
    case .actionCompose(let left, let right):
        return [left, right]
    case .binary(_, let left, let right), .coalesce(let left, let right),
         .leadsTo(let left, let right):
        return [left, right]
    case .conditional(let condition, let thenExpr, let elseExpr):
        return [condition, thenExpr, elseExpr]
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
    case .member(let base, _):
        return [base]
    case .dictionaryUpdate(let base, let key, let value),
         .arrayUpdate(let base, let key, let value):
        return [base, key, value]
    case .call(let base, _, let arguments):
        return [base] + arguments
    case .allSatisfy(let base, let predicate):
        return [base, predicate]
    case .functionCall(_, let arguments):
        return arguments.map(\.value)
    case .enumCase(_, _, let arguments):
        return arguments.map(\.value)
    case .enumPayload(let base, _, _):
        return [base]
    case .enumCaseMatch(let subject, _, _):
        return [subject]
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
        // The update path keys are expressions too:
        // `[executed EXCEPT ![n] = @ + 1]` mentions n,
        // which capture-avoidance must see.
        return [base] + updates.flatMap { update in
            update.path.compactMap { component -> Expr? in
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
    case .lambda(_, let body):
        return [body]
    case .literal, .identifier, .memberAccess, .nilLiteral, .trap:
        return []
    }
}

/// `expressionChildren` without the array: the name scans
/// walk every node of large expressions per successor,
/// and allocating a child array (retaining every child
/// box) per node was a measurable share of the
/// YoYoAllGraphs and SlidingPuzzles profiles. The body
/// returns false to stop early.
@discardableResult
func forEachExpressionChild(
    of expression: borrowing Expr,
    _ body: (borrowing Expr) -> Bool
) -> Bool {
    switch expression.kind {
    case .unary(_, let inner), .unwrap(let inner),
         .tail(let inner), .prime(let inner),
         .unchanged(let inner), .always(let inner),
         .eventually(let inner), .enabled(let inner),
         .label(_, let inner),
         .subexpression(let inner, _),
         .member(let inner, _),
         .enumPayload(let inner, _, _),
         .enumCaseMatch(let inner, _, _),
         .lambda(_, let inner):
        return body(inner)
    case .subexpressionApply(let base, let arguments):
        guard body(base) else { return false }
        for argument in arguments where !body(argument) {
            return false
        }
        return true
    case .actionCompose(let left, let right),
         .binary(_, let left, let right),
         .coalesce(let left, let right),
         .leadsTo(let left, let right),
         .index(let left, let right),
         .tlaIndex(let left, let right),
         .append(let left, let right),
         .setInsert(let left, let right),
         .setRemove(let left, let right),
         .allSatisfy(let left, let right),
         .functionSet(let left, let right),
         .actionBox(let left, let right, _),
         .actionDiamond(let left, let right),
         .fairness(_, let left, let right):
        return body(left) && body(right)
    case .conditional(
        let condition, let thenExpr, let elseExpr):
        return body(condition) && body(thenExpr)
            && body(elseExpr)
    case .dictionaryLiteral(let entries):
        for entry in entries {
            guard body(entry.key), body(entry.value)
            else { return false }
        }
        return true
    case .arrayLiteral(let elements),
         .setLiteral(let elements):
        for element in elements where !body(element) {
            return false
        }
        return true
    case .tupleLiteral(let elements),
         .functionCall(_, let elements),
         .enumCase(_, _, let elements):
        for element in elements where !body(element.value) {
            return false
        }
        return true
    case .dictionaryUpdate(let base, let key, let value),
         .arrayUpdate(let base, let key, let value):
        return body(base) && body(key) && body(value)
    case .call(let base, _, let arguments):
        guard body(base) else { return false }
        for argument in arguments where !body(argument) {
            return false
        }
        return true
    case .quantified(_, let binders, let bodyExpr),
         .functionConstructor(let binders, let bodyExpr):
        for binder in binders where !body(binder.domain) {
            return false
        }
        return body(bodyExpr)
    case .setBuilder(let element, let binders, let predicate):
        guard body(element) else { return false }
        for binder in binders where !body(binder.domain) {
            return false
        }
        return predicate.map(body) ?? true
    case .recordSet(let fields):
        for field in fields where !body(field.domain) {
            return false
        }
        return true
    case .except(let base, let updates):
        guard body(base) else { return false }
        for update in updates {
            for component in update.path {
                if case .key(let key) = component,
                   !body(key) {
                    return false
                }
            }
            guard body(update.value) else { return false }
        }
        return true
    case .choose(let binder, let bodyExpr):
        return body(binder.domain) && body(bodyExpr)
    case .letIn(let bindings, let bodyExpr):
        for binding in bindings where !body(binding.value) {
            return false
        }
        return body(bodyExpr)
    case .literal, .identifier, .memberAccess,
         .nilLiteral, .trap:
        return true
    }
}

/// The expression a subexpression reference selects from:
/// a definition's body (a call's arguments substituted for
/// its parameters, as in `KnowsSafeAt(ac, b, v)!1`), or a
/// previously selected/instantiated subexpression.
func subexpressionBody(
    of base: Expr, operators: borrowing OperatorTable
) throws(TLAError) -> Expr {
    switch base.kind {
    case .identifier(let name):
        guard let referenced = operators[name],
              referenced.parameters.isEmpty else {
            throw TLAError.evaluation(
                message: "subexpression base '\(name)' is not a definition")
        }
        return referenced.expression
    case .functionCall(let name, let arguments):
        guard let referenced = operators[name],
              referenced.parameters.count == arguments.count else {
            throw TLAError.evaluation(
                message: "subexpression base '\(name)' is not a definition")
        }
        let argumentNames = arguments.reduce(into: Set<String>()) {
            $0.formUnion(freeNamesAppearing(in: $1.value))
        }
        var taken = argumentNames
            .union(namesAppearing(in: referenced.expression))
        var counter = 0
        let renamed = alphaRenamingBinders(
            referenced.expression, avoiding: argumentNames
        ) { binder in
            var candidate: String
            repeat {
                counter += 1
                candidate = "\(binder)__subexpr\(counter)"
            } while taken.contains(candidate)
            taken.insert(candidate)
            return candidate
        }
        return substituting(
            renamed,
            assignments: zip(
                referenced.parameters, arguments
            ).map { (name: $0.name, value: $1.value) })
    case .subexpression(let inner, let selector):
        return try selectSubexpression(
            base: inner, selector: selector, operators: operators)
    case .subexpressionApply(let inner, let arguments):
        return try instantiateSubexpression(
            base: inner, arguments: arguments, operators: operators)
    case .label(_, let inner):
        return inner
    default:
        return base
    }
}

/// The subexpression `A!1` / `A!lab` selects from a
/// definition's body. A numeric selector counts the parts
/// of the body as written: the conjuncts/disjuncts of a
/// conjunction/disjunction spine, the operands of another
/// binary operator (`SafeLemma!2` is an implication's
/// consequent), an IF's condition/then/else
/// (`a!2!2` is the THEN branch), a LET's IN body
/// (`KnowsSafeAt(...)!1` is the disjunction under its
/// LET, with the bindings substituted in), and a
/// quantified formula's body.
func selectSubexpression(
    base: Expr, selector: String,
    operators: borrowing OperatorTable
) throws(TLAError) -> Expr {
    let body = try subexpressionBody(of: base, operators: operators)
    if selector.isEmpty {
        // `Name!:`: the whole definition body.
        return body
    }
    if let index = Int(selector) {
        return try selectNumericSubexpression(
            body, index: index, operators: operators)
    }
    // Label selector: search the body for the labelled
    // part, keeping any LET bindings it sits under.
    func find(_ expr: Expr) -> Expr? {
        if case .label(let name, let inner) = expr.kind,
           name == selector {
            return inner
        }
        if case .letIn(let bindings, let inner) = expr.kind,
           let found = find(inner) {
            return Expr(
                .letIn(bindings: bindings, body: found),
                line: expr.line, column: expr.column)
        }
        for child in expressionChildren(of: expr) {
            if let found = find(child) { return found }
        }
        return nil
    }
    guard let found = find(body) else {
        throw TLAError.evaluation(
            message: "no subexpression labelled '\(selector)'")
    }
    return found
}

private func selectNumericSubexpression(
    _ body: Expr, index: Int,
    operators: borrowing OperatorTable
) throws(TLAError) -> Expr {
    func outOfRange() -> TLAError {
        .evaluation(message: "subexpression !\(index) is out of range")
    }
    switch body.kind {
    case .letIn(let bindings, let inner):
        // `!1` of a LET is its IN body. Parameterless
        // bindings substitute in, so the next selector
        // counts the body's own parts; a parameterized
        // binding stays as a LET around the body, marked
        // by a label the next selection unwraps.
        guard index == 1 else { throw outOfRange() }
        let bindingNames = Set(bindings.map(\.name))
        if bindings.allSatisfy({
            $0.parameters.isEmpty
                && !letBindingIsRecursive($0, among: bindingNames)
        }) {
            return substitutingLetBindings(inner, bindings: bindings)
        }
        return Expr(
            .label(
                name: "__subexprLet",
                body: Expr(
                    .letIn(bindings: bindings, body: inner),
                    line: body.line, column: body.column)),
            line: body.line, column: body.column)
    case .label(let name, let inner) where name == "__subexprLet":
        // The LET layer was already consumed by the
        // previous selector; select from its IN body and
        // keep the bindings around the selection.
        guard case .letIn(let bindings, let letBody) = inner.kind
        else { throw outOfRange() }
        let selected = try selectNumericSubexpression(
            letBody, index: index, operators: operators)
        return Expr(
            .letIn(bindings: bindings, body: selected),
            line: body.line, column: body.column)
    case .label(_, let inner):
        return try selectNumericSubexpression(
            inner, index: index, operators: operators)
    case .binary(let binaryOperator, _, _)
        where binaryOperator == .and || binaryOperator == .or:
        // Flatten the top conjunction/disjunction spine.
        func flatten(_ expr: Expr) -> [Expr] {
            if case .binary(let op, let left, let right) = expr.kind,
               op == binaryOperator {
                return flatten(left) + flatten(right)
            }
            if case .label(_, let inner) = expr.kind {
                return flatten(inner)
            }
            return [expr]
        }
        let items = flatten(body)
        guard items.indices.contains(index - 1) else {
            throw outOfRange()
        }
        return items[index - 1]
    case .binary(_, let left, let right),
         .leadsTo(let left, let right),
         .functionSet(let left, let right),
         .tlaIndex(let left, let right),
         .actionBox(let left, let right, _),
         .actionDiamond(let left, let right):
        let items = [left, right]
        guard items.indices.contains(index - 1) else {
            throw outOfRange()
        }
        return items[index - 1]
    case .conditional(let condition, let thenExpr, let elseExpr):
        let items = [condition, thenExpr, elseExpr]
        guard items.indices.contains(index - 1) else {
            throw outOfRange()
        }
        return items[index - 1]
    case .quantified(_, _, let inner),
         .choose(_, let inner),
         .functionConstructor(_, let inner),
         .lambda(_, let inner),
         .unary(_, let inner),
         .prime(let inner), .unchanged(let inner),
         .enabled(let inner),
         .always(let inner), .eventually(let inner),
         .member(let inner, _):
        guard index == 1 else { throw outOfRange() }
        return inner
    case .fairness(_, _, let action):
        guard index == 1 else { throw outOfRange() }
        return action
    case .arrayLiteral(let elements), .setLiteral(let elements):
        guard elements.indices.contains(index - 1) else {
            throw outOfRange()
        }
        return elements[index - 1]
    default:
        // A body with no counted parts is its own first
        // subexpression only through a LET/definition
        // layer, which the cases above consumed.
        throw outOfRange()
    }
}

/// `A!(args)`: instantiate the quantified formula `A`
/// resolves to, replacing its bound variables with the
/// arguments (`SafeAtProp!(b, v)`, `a!2!2!1!(I)`,
/// `LiveAssumption!(Q, b)`). Membership of the arguments
/// in the binder domains is not checked, as in TLAPS:
/// the surrounding PICK/ASSUME provides it.
func instantiateSubexpression(
    base: Expr, arguments: [Expr],
    operators: borrowing OperatorTable
) throws(TLAError) -> Expr {
    let body = try subexpressionBody(of: base, operators: operators)
    return try instantiateQuantified(
        body, arguments: arguments, operators: operators)
}

private func instantiateQuantified(
    _ body: Expr, arguments: [Expr],
    operators: borrowing OperatorTable
) throws(TLAError) -> Expr {
    switch body.kind {
    case .quantified(_, let binders, let inner),
         .functionConstructor(let binders, let inner):
        return try substitutingBinders(
            binders, in: inner, arguments: arguments, line: body.line)
    case .choose(let binder, let inner):
        return try substitutingBinders(
            [binder], in: inner, arguments: arguments, line: body.line)
    case .lambda(let parameters, let inner):
        guard parameters.count == arguments.count else {
            throw TLAError.evaluation(
                message: "subexpression instantiation takes "
                    + "\(parameters.count) argument(s), found "
                    + "\(arguments.count)")
        }
        return substituting(
            alphaRenamingBinders(
                inner,
                avoiding: arguments.reduce(into: Set<String>()) {
                    $0.formUnion(freeNamesAppearing(in: $1))
                }
            ) { "\($0)__subexpr" },
            assignments: zip(parameters, arguments).map {
                parameter, argument in
                (name: parameter, value: argument)
            })
    case .letIn(let bindings, let inner):
        return Expr(
            .letIn(
                bindings: bindings,
                body: try instantiateQuantified(
                    inner, arguments: arguments,
                    operators: operators)),
            line: body.line, column: body.column)
    case .label(_, let inner):
        return try instantiateQuantified(
            inner, arguments: arguments, operators: operators)
    default:
        throw TLAError.evaluation(
            message: "subexpression instantiation !(...) of a "
                + "formula that is not quantified")
    }
}

private func substitutingBinders(
    _ binders: [TLABinder], in inner: Expr,
    arguments: [Expr], line: Int
) throws(TLAError) -> Expr {
    var assignments: [(name: String, value: Expr)] = []
    if arguments.count == binders.count {
        for (binder, argument) in zip(binders, arguments) {
            if let tupleNames = binder.tupleNames {
                if case .arrayLiteral(let components) = argument.kind,
                   components.count == tupleNames.count {
                    assignments += zip(tupleNames, components).map {
                        name, component in
                        (name: name, value: component)
                    }
                    continue
                }
                guard tupleNames.count == 1 else {
                    throw TLAError.evaluation(
                        message: "subexpression instantiation of a "
                            + "tuple binder takes a tuple argument")
                }
            }
            assignments.append(
                (name: binder.boundNames[0], value: argument))
        }
    } else if arguments.count == binders.flatMap(\.boundNames).count {
        assignments = zip(
            binders.flatMap(\.boundNames), arguments
        ).map { (name: $0.0, value: $0.1) }
    } else {
        throw TLAError.evaluation(
            message: "subexpression instantiation takes "
                + "\(binders.count) argument(s), found "
                + "\(arguments.count)")
    }
    let argumentNames = arguments.reduce(into: Set<String>()) {
        $0.formUnion(freeNamesAppearing(in: $1))
    }
    var taken = argumentNames.union(namesAppearing(in: inner))
    var counter = 0
    let renamed = alphaRenamingBinders(
        inner, avoiding: argumentNames
    ) { binder in
        var candidate: String
        repeat {
            counter += 1
            candidate = "\(binder)__subexpr\(counter)"
        } while taken.contains(candidate)
        taken.insert(candidate)
        return candidate
    }
    return substituting(renamed, assignments: assignments)
}

/// State variables an action reads unprimed, expanding
/// definition references (a definition reading `counter`
/// counts, even when the action only names it). Primed
/// occurrences and ENABLED bodies do not count: the
/// former read the next state, the latter bind their own
/// primes over the state they are evaluated in -- which,
/// inside a composition's right action, is the
/// intermediate state, so ENABLED there does read it.
/// Bound names shadow variables.
func unprimedVariablesRead(
    in expression: Expr, operators: borrowing OperatorTable,
    variables: [String]
) -> Set<String> {
    let variableSet = Set(variables)
    var result: Set<String> = []
    var visited: Set<String> = []
    func walk(_ expr: Expr, bound: Set<String>, depth: Int) {
        guard depth < 100 else { return }
        switch expr.kind {
        case .identifier(let name):
            if variableSet.contains(name), !bound.contains(name) {
                result.insert(name)
                return
            }
            if !bound.contains(name),
               let definition = operators[name],
               definition.parameters.isEmpty,
               visited.insert(name).inserted {
                walk(definition.expression, bound: bound, depth: depth + 1)
            }
        case .functionCall(let name, let arguments):
            for argument in arguments {
                walk(argument.value, bound: bound, depth: depth + 1)
            }
            if !bound.contains(name),
               let definition = operators[name],
               definition.parameters.count == arguments.count,
               visited.insert(name).inserted {
                walk(
                    definition.expression,
                    bound: bound.union(definition.parameters.map(\.name)),
                    depth: depth + 1)
            }
        case .prime:
            // Reads the next state, not the intermediate.
            return
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            for binder in binders {
                walk(binder.domain, bound: bound, depth: depth + 1)
            }
            walk(
                body, bound: bound.union(binders.flatMap(\.boundNames)),
                depth: depth + 1)
        case .setBuilder(let element, let binders, let predicate):
            var inner = bound
            for binder in binders {
                walk(binder.domain, bound: inner, depth: depth + 1)
                inner.formUnion(binder.boundNames)
            }
            walk(element, bound: inner, depth: depth + 1)
            if let predicate {
                walk(predicate, bound: inner, depth: depth + 1)
            }
        case .choose(let binder, let body):
            walk(binder.domain, bound: bound, depth: depth + 1)
            walk(
                body, bound: bound.union(binder.boundNames),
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
                body, bound: bound.union(parameters), depth: depth + 1)
        case .unchanged(let inner):
            // UNCHANGED x reads the intermediate x.
            var calls: Set<String> = []
            var identifiers: Set<String> = []
            collectNames(
                in: inner, calls: &calls, identifiers: &identifiers)
            result.formUnion(
                identifiers.intersection(variableSet).subtracting(bound))
            for name in calls.union(identifiers)
            where !bound.contains(name) {
                if let definition = operators[name],
                   visited.insert(name).inserted {
                    walk(
                        definition.expression, bound: bound,
                        depth: depth + 1)
                }
            }
        case .actionCompose(let left, let right):
            // The left action reads the intermediate
            // state; the right reads the state after it,
            // which the left assigns.
            walk(left, bound: bound, depth: depth + 1)
            _ = right
        default:
            for child in expressionChildren(of: expr) {
                walk(child, bound: bound, depth: depth + 1)
            }
        }
    }
    walk(expression, bound: [], depth: 0)
    return result
}

/// Whether a function-constructor binder domain is reducible in
/// TLC's sense: an interval, possibly through a definition. A
/// product, SUBSET, or infinite domain keeps the constructor
/// lazy under DOMAIN.
private func isReducibleDomain(
    _ domain: Expr, operators: OperatorTable, depth: Int = 0
) -> Bool {
    guard depth < 20 else { return false }
    switch domain.kind {
    case .binary(.range, _, _):
        return true
    case .literal(.set(let elements)):
        // A folded interval or set enumeration. A folded
        // product or SUBSET holds tuples/sets and stays lazy.
        return elements.allSatisfy {
            switch $0 {
            case .array, .set, .dictionary, .infiniteSet:
                return false
            default:
                return true
            }
        }
    case .identifier:
        guard let box = operators.box(id: domain.nameID),
              box.parameterCount == 0 else { return false }
        return isReducibleDomain(
            box.expression, operators: operators,
            depth: depth + 1)
    case .label(_, let body):
        return isReducibleDomain(
            body, operators: operators, depth: depth + 1)
    default:
        return false
    }
}

@inline(never)
private func evaluateUnary(
    _ expression: borrowing Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value {
    switch expression.kind {
    case .unary(.domain, let inner):
        var constructor = inner
        if case .identifier = inner.kind,
           environment.index(ofID: inner.nameID) == nil,
           let box = operators.box(id: inner.nameID),
           box.parameterCount == 0 {
            constructor = box.expression
        }
        if case .functionConstructor(let binders, _) = constructor.kind {
            if binders.count == 1, binders[0].tupleNames == nil {
                let domain = try evaluate(
                    binders[0].domain, environment: &environment,
                    operators: &operators, depth: depth, variables: variables)
                // A constructor over an interval domain is
                // reducible in TLC: DOMAIN builds it, so the body
                // runs (a div-by-zero there fails). A product or
                // SUBSET domain is not reducible, and an infinite
                // domain stays lazy; DOMAIN is the domain either
                // way. Reducibility is the domain's shape, since
                // a small interval evaluates to a plain set here.
                if isReducibleDomain(
                    binders[0].domain, operators: operators) {
                    _ = try evaluate(
                        constructor, environment: &environment,
                        operators: &operators, depth: depth,
                        variables: variables)
                }
                return domain
            }
            var domains: [Value] = []
            for binder in binders {
                domains.append(try evaluate(
                    binder.domain, environment: &environment,
                    operators: &operators, depth: depth, variables: variables))
            }
            if domains.contains(where: {
                if case .infiniteSet = $0 { return true }
                return false
            }) {
                return .infiniteSet(.product(domains))
            }
            // A multi-bound constructor is built eagerly in TLC
            // when every bound is reducible, so DOMAIN still
            // evaluates the body (a div-by-zero there fails).
            if binders.allSatisfy({
                isReducibleDomain($0.domain, operators: operators)
            }) {
                _ = try evaluate(
                    constructor, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)
            }
            var tuples: [[Value]] = [[]]
            for domain in domains {
                let elements = try setElements(
                    of: domain, context: "DOMAIN binder")
                tuples = tuples.flatMap { prefix in
                    elements.map { prefix + [$0] }
                }
            }
            return .set(canonicalSetElements(tuples.map(Value.array)))
        }
        let value = try evaluate(
            inner, environment: &environment, operators: &operators, depth: depth, variables: variables
        )
        switch value {
        case .dictionary(let entries):
            return .set(canonicalSetElements(entries.map(\.key)))
        case .array(let elements):
            return .set(elements.indices.map { .int($0 + 1) })
        default:
            throw TLAError.evaluation(message: "DOMAIN of a non-function value \(value)")
        }
    case .unary(.subset, let inner):
        let innerValue = try evaluate(inner, environment: &environment, operators: &operators, depth: depth, variables: variables)
        if case .infiniteSet = innerValue {
            return .infiniteSet(.subset(innerValue))
        }
        let elements = try setElements(of: innerValue, context: "SUBSET operand")
        guard elements.count <= 17 else {
            throw TLAError.evaluation(
                message: "SUBSET of \(elements.count) elements is too large to enumerate"
            )
        }
        var subsets: [[Value]] = [[]]
        for element in elements {
            subsets += subsets.map { $0 + [element] }
        }
        return .set(canonicalSetElements(subsets.map { .set(canonicalSetElements($0)) }))
    case .unary(.unionSet, let inner):
        let sets = try setElements(
            of: evaluate(inner, environment: &environment, operators: &operators, depth: depth, variables: variables),
            context: "UNION operand"
        )
        // UNION {{1}, Nat}: normalizing the outer set compares
        // an overridden value with a set and fails (unlike the
        // binary \cup, which stays lazy).
        try validateComparableElements(sets)
        if sets.contains(where: {
            if case .infiniteSet = $0 { return true }
            return false
        }) {
            return .infiniteSet(.union(sets))
        }
        var elements: [Value] = []
        for set in sets {
            elements += try setElements(of: set, context: "UNION element")
        }
        return .set(canonicalSetElements(elements))
    case .unary(.not, let inner):
        guard case .bool(let value) = try evaluate(inner, environment: &environment, operators: &operators, depth: depth, variables: variables) else {
            throw TLAError.evaluation(message: "'!' requires Bool")
        }
        return .bool(!value)
    case .unary(.negate, let inner):
        guard case .int(let value) = try evaluate(inner, environment: &environment, operators: &operators, depth: depth, variables: variables) else {
            throw TLAError.evaluation(message: "unary '-' requires Int")
        }
        if value == Int(Int32.min) {
            throw TLAError.evaluation(
                message: "Overflow when computing -\(value)")
        }
        return .int(-value)
    default:
        throw TLAError.evaluation(message: "unreachable")
    }
}

@inline(never)
private func evaluateBinary(
    _ expression: borrowing Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value {
    switch expression.kind {
    case .binary(.and, _, _), .binary(.or, _, _):
        return try evaluateBooleanChain(
            expression, environment: &environment,
            operators: &operators, depth: depth, variables: variables
        )
    case .binary(.implies, let left, let right):
        guard case .bool(let leftValue) = try evaluate(left, environment: &environment, operators: &operators, depth: depth, variables: variables) else {
            throw TLAError.evaluation(message: "'=>' requires Bool operands")
        }
        if !leftValue { return .bool(true) }
        guard case .bool(let rightValue) = try evaluate(right, environment: &environment, operators: &operators, depth: depth, variables: variables) else {
            throw TLAError.evaluation(message: "'=>' requires Bool operands")
        }
        return .bool(rightValue)
    case .binary(let membershipOperator, let left, let right)
        where membershipOperator == .membership
            || membershipOperator == .notMembership:
        let element = try evaluate(left, environment: &environment, operators: &operators, depth: depth, variables: variables)
        // Membership is decided without enumerating infinite or
        // structured sets (Nat, Seq(S), [S -> T], {x \in Nat : P}).
        let member = try isMember(
            element, ofSetExpression: right,
            environment: &environment, operators: &operators, depth: depth, variables: variables
        )
        return .bool(membershipOperator == .membership ? member : !member)
    case .binary(.subsetEq, let left, let right):
        let leftValue = try evaluate(left, environment: &environment, operators: &operators, depth: depth, variables: variables)
        if case .infiniteSet(.subset(let base)) = leftValue,
           case .infiniteSet = base {
            throw TLAError.evaluation(
                message: "Attempted to compute the number of elements "
                    + "in the overridden value \(base)")
        }
        if case .set(let leftElements) = leftValue {
            if leftElements.isEmpty { return .bool(true) }
            // The right side is evaluated once for all elements
            // when its shape allows (messages \\subseteq Messages
            // re-enumerated the record sets per element before).
            let inRight = try setMembershipChecker(
                for: right, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            for element in leftElements {
                if try !inRight(element) {
                    return .bool(false)
                }
            }
            return .bool(true)
        }
        let rightValue = try evaluate(right, environment: &environment, operators: &operators, depth: depth, variables: variables)
        if case .infiniteSet(let infinite) = leftValue {
            // TLC cannot enumerate the left side of \subseteq
            // (Nat \subseteq Int fails), except an interval.
            if case .interval = infinite {
                return .bool(try infiniteSubsetValues(leftValue, rightValue))
            }
            throw TLAError.evaluation(
                message: "Attempted to check if \(leftValue) "
                    + "is a subset of \(rightValue)")
        }
        if case .infiniteSet = rightValue {
            return .bool(try infiniteSubsetValues(leftValue, rightValue))
        }
        let leftElements = try setElements(of: leftValue, context: "'\\subseteq' left operand")
        let rightElements = try setElements(of: rightValue, context: "'\\subseteq' right operand")
        return .bool(leftElements.allSatisfy { element in
            rightElements.contains { valuesEqual($0, element) }
        })
    case .binary(let binaryOperator, let left, let right):
        let leftValue = try evaluate(left, environment: &environment, operators: &operators, depth: depth, variables: variables)
        let rightValue = try evaluate(right, environment: &environment, operators: &operators, depth: depth, variables: variables)
        switch binaryOperator {
        case .add:
            if case .string(let leftString) = leftValue, case .string(let rightString) = rightValue {
                return .string(leftString + rightString)
            }
            if case .array(let leftElements) = leftValue,
               case .array(let rightElements) = rightValue {
                return .array(leftElements + rightElements)
            }
            return .int(try intOperation(leftValue, rightValue, "+") { $0.addingReportingOverflow($1) })
        case .subtract:
            return .int(try intOperation(leftValue, rightValue, "-") { $0.subtractingReportingOverflow($1) })
        case .multiply:
            return .int(try intOperation(leftValue, rightValue, "*") { $0.multipliedReportingOverflow(by: $1) })
        case .divide:
            let pair = try intPair(leftValue, rightValue, "/")
            guard pair.1 != 0 else {
                throw TLAError.evaluation(
                    message: "division by zero computing \(pair.0) / 0 (Swift traps here)"
                )
            }
            guard !(pair.0 == Int(Int32.min) && pair.1 == -1) else {
                throw TLAError.evaluation(
                    message: "integer overflow computing \(pair.0) / -1"
                )
            }
            // Swift truncates toward zero.
            return .int(pair.0 / pair.1)
        case .remainder:
            let pair = try intPair(leftValue, rightValue, "%")
            guard pair.1 != 0 else {
                throw TLAError.evaluation(
                    message: "remainder by zero computing \(pair.0) % 0 (Swift traps here)"
                )
            }
            guard !(pair.0 == Int(Int32.min) && pair.1 == -1) else {
                throw TLAError.evaluation(
                    message: "integer overflow computing \(pair.0) % -1"
                )
            }
            // Swift's remainder takes the dividend's sign.
            return .int(pair.0 % pair.1)
        case .less:
            let pair = try intPair(leftValue, rightValue, "<")
            return .bool(pair.0 < pair.1)
        case .lessOrEqual:
            let pair = try intPair(leftValue, rightValue, "<=")
            return .bool(pair.0 <= pair.1)
        case .greater:
            let pair = try intPair(leftValue, rightValue, ">")
            return .bool(pair.0 > pair.1)
        case .greaterOrEqual:
            let pair = try intPair(leftValue, rightValue, ">=")
            return .bool(pair.0 >= pair.1)
        case .equal, .notEqual:
            // A trivially comparable pair passes all three
            // checks below -- except two model values, whose
            // typed-spelling rule `checkModelValueComparison`
            // still decides -- so the common scalar equality
            // (a phase name, a seat) skips them.
            let bothModelValues: Bool
            if case .modelValue = leftValue,
               case .modelValue = rightValue {
                bothModelValues = true
            } else {
                bothModelValues = false
            }
            if bothModelValues
                || !areTriviallyComparable(leftValue, rightValue) {
                try checkModelValueComparison(leftValue, rightValue)
                try checkInfiniteComparison(leftValue, rightValue)
                try checkComparable(leftValue, rightValue)
            }
            let equal = valuesEqual(leftValue, rightValue)
            return .bool(binaryOperator == .equal ? equal : !equal)
        case .iff:
            guard case .bool(let leftBool) = leftValue,
                  case .bool(let rightBool) = rightValue else {
                throw TLAError.evaluation(message: "'<=>' requires Bool operands")
            }
            return .bool(leftBool == rightBool)
        case .singletonFunction:
            return .dictionary([
                DictionaryEntry(key: leftValue, value: rightValue)
            ])
        case .functionMerge:
            func mergeEntries(
                _ value: Value
            ) throws(TLAError) -> [DictionaryEntry] {
                switch value {
                case .dictionary(let entries):
                    return entries
                case .array(let elements):
                    return elements.enumerated().map {
                        DictionaryEntry(
                            key: .int($0.offset + 1), value: $0.element)
                    }
                default:
                    throw TLAError.evaluation(
                        message: "'@@' requires two functions")
                }
            }
            let leftEntries = try mergeEntries(leftValue)
            let rightEntries = try mergeEntries(rightValue)
            // f @@ g keeps f's entries first (f wins on overlap),
            // then g's remaining entries, as in TLC's domain order.
            var merged = leftEntries
            for entry in rightEntries {
                var found = false
                for existing in merged {
                    try checkComparable(existing.key, entry.key)
                    if valuesEqual(existing.key, entry.key) {
                        found = true
                        break
                    }
                }
                if !found { merged.append(entry) }
            }
            return .dictionary(merged)
        case .subsetEq:
            throw TLAError.evaluation(message: "unreachable")
        case .union:
            if leftValue == .set([]) { return rightValue }
            if rightValue == .set([]) { return leftValue }
            if valuesEqual(leftValue, rightValue) { return leftValue }
            if case .infiniteSet = leftValue {
                return .infiniteSet(.union([leftValue, rightValue]))
            }
            if case .infiniteSet = rightValue {
                return .infiniteSet(.union([leftValue, rightValue]))
            }
            let leftElements = try setElements(of: leftValue, context: "'\\cup' left operand")
            let rightElements = try setElements(of: rightValue, context: "'\\cup' right operand")
            return .set(canonicalSetElements(leftElements + rightElements))
        case .intersect:
            // One finite side enumerates: Nat \\cap {1, 2} is {1, 2}.
            if case .set(let elements) = leftValue {
                return .set(canonicalSetElements(
                    try filterMembers(elements, in: rightValue, keepMembers: true)
                ))
            }
            if case .set(let elements) = rightValue {
                return .set(canonicalSetElements(
                    try filterMembers(elements, in: leftValue, keepMembers: true)
                ))
            }
            // Nat \cap Nat stays an intersection value: forcing
            // it (IsFiniteSet) fails in TLC.
            if valuesEqual(leftValue, rightValue),
               !leftValue.isInfiniteSet { return leftValue }
            if leftValue == .infiniteSet(.nat), rightValue == .infiniteSet(.int) {
                return leftValue
            }
            if leftValue == .infiniteSet(.int), rightValue == .infiniteSet(.nat) {
                return rightValue
            }
            return .infiniteSet(.intersection([leftValue, rightValue]))
        case .setMinus:
            // Removing one int pair from a canonical
            // int-pair set (GameOfLife's Sum
            // recursion) in one fused pass: verify
            // strictly increasing and find the pair
            // together, instead of the canonical
            // walk plus the order scan over the
            // same tuples. Anything else falls
            // through to the paths below unchanged
            // (slice 149).
            if case .set(let elements) = leftValue,
               case .set(let removed) = rightValue,
               removed.count == 1,
               let removedPair = intPair(removed[0]) {
                var previous: (Int, Int)?
                var foundIndex: Int?
                var canonical = true
                for index in elements.indices {
                    guard let current
                        = intPair(elements[index])
                    else {
                        canonical = false
                        break
                    }
                    if let previous,
                       !(previous.0 < current.0
                           || (previous.0 == current.0
                               && previous.1
                                   < current.1)) {
                        canonical = false
                        break
                    }
                    if current.0 == removedPair.0,
                       current.1 == removedPair.1 {
                        foundIndex = index
                    }
                    previous = current
                }
                if canonical {
                    guard let foundIndex else {
                        return leftValue
                    }
                    var remaining = elements
                    remaining.remove(at: foundIndex)
                    return .set(remaining)
                }
            }
            // Removing one scalar tuple from a canonical
            // scalar-tuple set (GameOfLife's Sum recursion,
            // `S \ {x}` per neighbour point) keeps the
            // canonical order, so it needs neither the
            // equality canonicalisation, the per-element
            // membership search, nor re-canonicalising the
            // result; an absent tuple returns the set
            // itself (slice 137). Scalar tuples all
            // compare, so no failure order changes.
            if case .set(let elements) = leftValue,
               case .set(let removed) = rightValue,
               removed.count == 1,
               isScalarTuple(removed[0]),
               elements.count <= 1
                ? elements.indices.allSatisfy({
                    isScalarTuple(elements[$0])
                })
                : isCanonicalScalarTupleSet(elements) {
                for index in elements.indices
                where scalarTupleOrder(
                    elements[index], removed[0]) == 0 {
                    var remaining = elements
                    remaining.remove(at: index)
                    return .set(remaining)
                }
                return leftValue
            }
            // Nat \ Nat stays a difference value for the same
            // reason as \cap above.
            if valuesEqual(leftValue, rightValue),
               !leftValue.isInfiniteSet { return .set([]) }
            if case .set(let elements) = leftValue {
                return .set(canonicalSetElements(
                    try filterMembers(elements, in: rightValue, keepMembers: false)
                ))
            }
            if rightValue == .set([]) { return leftValue }
            return .infiniteSet(.difference(leftValue, rightValue))
        case .range:
            let pair = try intPair(leftValue, rightValue, "..")
            guard pair.0 <= pair.1 else { return .set([]) }
            guard pair.1 - pair.0 <= 1_000_000 else {
                return .infiniteSet(.interval(pair.0, pair.1))
            }
            return .set((pair.0...pair.1).map(Value.int))
        case .product:
            if leftValue == .set([]) || rightValue == .set([]) {
                return .set([])
            }
            if case .infiniteSet = leftValue {
                if case .infiniteSet(.product(let parts)) = leftValue,
                   case .binary(.product, _, _) = left.kind {
                    return .infiniteSet(.product(parts + [rightValue]))
                }
                return .infiniteSet(.product([leftValue, rightValue]))
            }
            if case .infiniteSet = rightValue {
                return .infiniteSet(.product([leftValue, rightValue]))
            }
            let leftElements = try setElements(of: leftValue, context: "'\\X' left operand")
            let rightElements = try setElements(of: rightValue, context: "'\\X' right operand")
            guard leftElements.count * rightElements.count <= 100_000 else {
                throw TLAError.evaluation(message: "Cartesian product is too large to enumerate")
            }
            // Bare A \X B \X C flattens to triples; a
            // parenthesized (A \X B) \X C nests (the parser
            // marks the parentheses with a label).
            let flattenLeft: Bool
            if case .binary(.product, _, _) = left.kind {
                flattenLeft = true
            } else {
                flattenLeft = false
            }
            return .set(canonicalSetElements(leftElements.flatMap { leftElement in
                rightElements.map { rightElement in
                    if flattenLeft, case .array(let components) = leftElement {
                        return .array(components + [rightElement])
                    }
                    return .array([leftElement, rightElement])
                }
            }))
        case .concat:
            switch (leftValue, rightValue) {
            case (.string(let leftString), .string(let rightString)):
                return .string(leftString + rightString)
            case (.array(let leftElements), .array(let rightElements)):
                return .array(leftElements + rightElements)
            default:
                if let leftElements = sequenceElements(of: leftValue),
                   let rightElements = sequenceElements(of: rightValue) {
                    return .array(leftElements + rightElements)
                }
                throw TLAError.evaluation(
                    message: "'\\o' requires two sequences or two strings"
                )
            }
        case .tlaDivide, .tlaRemainder:
            // TLA+ \div and % floor: -7 \div 2 = -4, -7 % 2 = 1.
            let symbol = binaryOperator == .tlaDivide ? "\\div" : "%"
            let pair = try intPair(leftValue, rightValue, symbol)
            guard pair.1 != 0 else {
                // TLC's exact message: AssertError matches on it.
                throw TLAError.evaluation(
                    message: "The second argument of \(symbol) is 0."
                )
            }
            guard !(pair.0 == Int(Int32.min) && pair.1 == -1) else {
                throw TLAError.evaluation(
                    message: "integer overflow computing \(pair.0) \(symbol) -1"
                )
            }
            if pair.1 < 0 {
                // % always rejected a negative divisor;
                // tla2tools fb60cad5 / 52a6ba2d (2026-12-27)
                // made \div reject one too.
                throw TLAError.evaluation(
                    message: "The second argument of \(symbol) "
                        + "should be a positive number, "
                        + "but instead it is:\n\(pair.1)")
            }
            var quotient = pair.0 / pair.1
            var remainder = pair.0 % pair.1
            if remainder != 0, (remainder < 0) != (pair.1 < 0) {
                quotient -= 1
                remainder += pair.1
            }
            return .int(binaryOperator == .tlaDivide ? quotient : remainder)
        case .power:
            let pair = try intPair(leftValue, rightValue, "^")
            guard pair.1 >= 0 else {
                throw TLAError.evaluation(
                    message: "the exponent of ^ is negative: \(pair.1)")
            }
            guard !(pair.0 == 0 && pair.1 == 0) else {
                throw TLAError.evaluation(message: "0^0 is undefined.")
            }
            var result = 1
            for _ in 0..<pair.1 {
                let multiplied = result.multipliedReportingOverflow(by: pair.0)
                guard !multiplied.overflow,
                      multiplied.partialValue >= Int(Int32.min),
                      multiplied.partialValue <= Int(Int32.max) else {
                    throw TLAError.evaluation(
                        message: "Overflow when computing \(pair.0) ^ \(pair.1)")
                }
                result = multiplied.partialValue
            }
            return .int(result)
        case .bagCup:
            return try bagCombine(leftValue, rightValue, sign: 1)
        case .bagDiff:
            return try bagCombine(leftValue, rightValue, sign: -1)
        case .subBag:
            return .bool(try isSubBag(leftValue, of: rightValue))
        case .and, .or, .implies, .membership, .notMembership:
            throw TLAError.evaluation(message: "unreachable")
        }
    default:
        throw TLAError.evaluation(message: "unreachable")
    }
}

/// `a /\ b /\ c ...` and `a \/ b \/ c ...` evaluated
/// iteratively over the left spine, so a long conjunction (a
/// TypeOK invariant, say) uses constant stack instead of one
/// recursive frame per conjunct. Operand order and short-circuit
/// behaviour match the recursive reading.
@inline(never)
private func evaluateBooleanChain(
    _ expression: borrowing Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value {
    guard case .binary(let chainOperator, _, _) = expression.kind else {
        throw TLAError.evaluation(message: "unreachable")
    }
    let symbol = chainOperator == .and ? "&&" : "||"
    // The operand array allocated per chain
    // evaluation (GameOfLife's cell condition,
    // MCCRDT's invariants, per successor): a
    // short spine evaluates left to right by
    // recursion down the left nesting, which is
    // the same order and short-circuit. A long
    // chain keeps the array form, so its stack
    // depth stays bounded (slice 143). The
    // spine length is decided on the node at
    // construction: re-walking it copied every
    // spine node before any operand evaluated
    // (slice 153).
    if expression.booleanSpineLength < 31 {
        // A nested function, kept nested: a
        // top-level form taking the chain operator,
        // depth, and variables as parameters measured
        // slower on both remaining-timeout models in
        // the same session (slice 158).
        func evaluateOperand(
            _ operand: borrowing Expr,
            environment: inout Environment,
            operators: inout OperatorTable
        ) throws(TLAError) -> Bool {
            if case .binary(let spineOperator, let left, _)
                = operand.kind,
               spineOperator == chainOperator
            {
                let leftValue = try evaluateOperand(
                    left, environment: &environment,
                    operators: &operators)
                if chainOperator == .and, !leftValue {
                    return false
                }
                if chainOperator == .or, leftValue {
                    return true
                }
                // The right operand is bound only
                // once the left has not decided:
                // binding both up front retained
                // the right node on every
                // short-circuit (slice 153).
                guard case .binary(_, _, let right)
                    = operand.kind
                else {
                    throw TLAError.evaluation(
                        message: "unreachable")
                }
                return try evaluateOperand(
                    right, environment: &environment,
                    operators: &operators)
            }
            guard case .bool(let value) = try evaluate(
                operand, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables
            ) else {
                throw TLAError.evaluation(
                    message: "'\(symbol)' requires Bool")
            }
            return value
        }
        return .bool(
            try evaluateOperand(
                expression, environment: &environment,
                operators: &operators))
    }
    var operands: [Expr] = []
    var spine = copy expression
    while case .binary(let spineOperator, let left, let right) = spine.kind,
          spineOperator == chainOperator {
        operands.append(right)
        spine = left
    }
    operands.append(spine)
    for operand in operands.reversed() {
        guard case .bool(let value) = try evaluate(
            operand, environment: &environment,
            operators: &operators, depth: depth, variables: variables
        ) else {
            throw TLAError.evaluation(message: "'\(symbol)' requires Bool")
        }
        if chainOperator == .and, !value { return .bool(false) }
        if chainOperator == .or, value { return .bool(true) }
    }
    return .bool(chainOperator == .and)
}

// Membership of many elements in one set expression (a
// function set's codomain, a record field's domain, SUBSET's
// base, the right side of \\subseteq): evaluate the set once
// when its shape has no expression-level membership semantics
// of its own (a set literal's source-order search, an
// operator-defined builder, Seq/product/intersect
// short-circuits keep the per-element isMember path).
// Re-evaluating the set per element dominated TypeOK
// invariant checks in the benchmarks.
func setMembershipChecker(
    for setExpression: Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String] = []
) throws(TLAError) -> (Value) throws(TLAError) -> Bool {
    func containsSubset(_ expression: borrowing Expr) -> Bool {
        if case .unary(.subset, _) = expression.kind { return true }
        var found = false
        forEachExpressionChild(of: expression) { child in
            if containsSubset(child) {
                found = true
                return false
            }
            return true
        }
        return found
    }
    func evaluatesOnce(_ expression: Expr, hops: Int) -> Bool {
        // A SUBSET anywhere inside makes evaluating the set
        // expression enumerate the powerset (`[Nodes ->
        // SUBSET Messages]` with 35 messages), where
        // membership itself is symbolic: a value is in
        // SUBSET S exactly when it is a subset of S. Those
        // shapes take the per-element isMember path below.
        if containsSubset(expression) { return false }
        switch expression.kind {
        case .literal, .binary(.range, _, _), .binary(.union, _, _),
             .functionSet, .recordSet,
             .index, .tlaIndex, .member:
            return true
        case .identifier:
            // Bound in the environment, or a named infinite set.
            // An operator-defined set evaluates once when its
            // body has no expression-level membership semantics
            // of its own (Messages == record sets unioned); a
            // builder body keeps the substitution path.
            if environment.index(ofID: expression.nameID) != nil {
                return true
            }
            guard let box = operators.box(id: expression.nameID)
            else { return true }
            guard box.parameterCount == 0, hops < 8
            else { return false }
            return evaluatesOnce(
                box.expression, hops: hops + 1)
        case .setLiteral(let elementExpressions):
            // All-literal, one kind: canonicalisation cannot
            // reorder a hit past an incomparable element.
            var kind: Int?
            for elementExpression in elementExpressions {
                guard case .literal(let value)
                    = elementExpression.kind
                else { return false }
                let elementKind: Int
                switch value {
                case .int: elementKind = 0
                case .bool: elementKind = 1
                case .string: elementKind = 2
                case .modelValue: elementKind = 3
                default: return false
                }
                if let kind, kind != elementKind {
                    return false
                }
                kind = elementKind
            }
            return kind != nil
        default:
            return false
        }
    }
    // Evaluating once is wrong when the set is too large
    // to materialise (NanoBlockchain's Ledger ==
    // [Hash -> SignedBlock \cup {NoBlock}], 319^3
    // functions, as a function set's codomain), and
    // wasteful when it is merely large (SignedBlock
    // \cup {NoBlock} itself, 319 records rebuilt and
    // canonicalised per ledger entry per state):
    // membership is structural there, so take the
    // per-element isMember path.
    // A literal, a scalar set literal, or a name bound
    // in the environment evaluates to a value already
    // materialised; the size estimate cannot change
    // the decision and only re-walks definitions per
    // TypeOK check (slice 132).
    let alreadyMaterialised: Bool = switch setExpression.kind {
    case .literal, .setLiteral:
        true
    case .identifier:
        environment.index(ofID: setExpression.nameID) != nil
    default:
        false
    }
    let tooLargeToEvaluate = !alreadyMaterialised
        && mayNeedSetStreaming(
        setExpression, operators: operators
    ) && (setSizeEstimate(
        of: setExpression, environment: &environment,
        operators: &operators, depth: depth,
        variables: variables
    ).map { $0.materializationFails || $0.size > 16 }
        ?? false)
    if evaluatesOnce(setExpression, hops: 0),
       !tooLargeToEvaluate {
        let setValue = try evaluate(
            setExpression, environment: &environment,
            operators: &operators, depth: depth, variables: variables
        )
        return { try valueMembership($0, in: setValue) }
    }
    // The per-element path re-evaluates the set expression
    // under the environment as it is now; snapshot it for the
    // escaping closure. Trail mutations inside isMember
    // restore themselves, so sequential calls see the same
    // bindings.
    var snapshotEnvironment = environment
    var snapshotOperators = operators
    let snapshotVariables = copy variables
    return {
        try isMember(
            $0, ofSetExpression: setExpression,
            environment: &snapshotEnvironment,
            operators: &snapshotOperators,
            depth: depth, variables: snapshotVariables
        )
    }
}

/// Membership in a function set `[S -> T]`, a record set
/// `[a : S, b : T]`, or `SUBSET S`, decided without enumerating the
/// set. Returns nil for any other set expression, whose membership
/// the caller decides by enumeration. A function is in `[S -> T]`
/// exactly when its domain is S and every value is in T; a record
/// likewise per field; a set is in `SUBSET S` exactly when every
/// element is in S.
func structuredSetMembership(
    element: Value,
    setExpression: Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String] = []
) throws(TLAError) -> Bool? {
    switch setExpression.kind {
    case .functionSet(let domain, let codomain):
        // A tuple is a function on 1..n, so it can be a member.
        let entries: [DictionaryEntry]
        if case .dictionary(let dictionaryEntries) = element {
            entries = dictionaryEntries
        } else if let sequence = sequenceElements(of: element) {
            entries = sequence.enumerated().map {
                DictionaryEntry(key: .int($0.offset + 1), value: $0.element)
            }
        } else if case .modelValue(let name) = element,
                  !isTypedModelValue(name) {
            return false
        } else {
            throw TLAError.evaluation(
                message: "Attempted to check if non-function "
                    + "\(element) is in a set of functions")
        }
        let domainValue = try evaluate(
            domain, environment: &environment,
            operators: &operators, depth: depth, variables: variables
        )
        if case .infiniteSet(.interval) = domainValue {
            // A finite function cannot have an interval domain
            // unless the interval is the enumerated one, which
            // evaluation already materialises when small.
            return false
        }
        if case .infiniteSet = domainValue { return false }
        let domainValues = try setElements(
            of: domainValue, context: "function-set domain")
        guard entries.count == domainValues.count else { return false }
        if entries.isEmpty { return true }
        // Entries already in domain order (a function
        // built by a constructor over this domain, as
        // GameOfLife's grids are) are members without
        // scanning the domain per entry: the scan
        // compared every key against every earlier
        // domain element per TypeOK check. The shortcut
        // only applies where every key compares with
        // every domain element -- scalar containers
        // with trivially comparable neighbours, or one
        // scalar kind -- so an incomparable domain
        // element still fails in the linear search
        // below, in TLC's order (slice 132).
        var exactDomain = true
        for index in entries.indices {
            guard sameValueBuffer(
                entries[index].key, domainValues[index])
                || entries[index].key == domainValues[index]
            else {
                exactDomain = false
                break
            }
        }
        if exactDomain {
            func scalarKind(_ value: Value) -> Int? {
                switch value {
                case .bool: return 0
                case .int: return 1
                case .string: return 2
                case .enumeration: return 3
                case .modelValue: return 4
                default: return nil
                }
            }
            let firstKind = scalarKind(domainValues[0])
            var oneScalarKind = firstKind != nil
                && domainValues.allSatisfy {
                    scalarKind($0) == firstKind
                }
            if oneScalarKind, firstKind == 4 {
                // Typed model values of two types do not
                // compare, even with an untyped value
                // between them that compares with both.
                var typedType: UInt8?
                for value in domainValues {
                    guard case .modelValue(let name) = value,
                          let typeByte
                              = typedModelValueTypeByte(name)
                    else { continue }
                    if let typedType, typedType != typeByte {
                        oneScalarKind = false
                        break
                    }
                    typedType = typeByte
                }
            }
            let scalarContainers = domainValues.allSatisfy {
                isScalarContainer($0)
            }
            if !oneScalarKind, !scalarContainers {
                exactDomain = false
            } else {
                for index in domainValues.indices.dropFirst()
                where !areTriviallyComparable(
                    domainValues[index - 1],
                    domainValues[index]) {
                    exactDomain = false
                    break
                }
            }
        }
        let inCodomain = try setMembershipChecker(for: codomain, environment: &environment, operators: &operators, depth: depth, variables: variables)
        for entry in entries {
            // The domain is already evaluated above; membership
            // in it is value membership, not a re-evaluation of
            // the domain expression per entry.
            if !exactDomain {
                guard try valueMembership(entry.key, in: domainValue)
                else { return false }
            }
            guard try inCodomain(entry.value) else { return false }
        }
        return true
    case .recordSet(let fields):
        if element == .array([]) { return false }
        guard case .dictionary(let entries) = element else {
            switch element {
            case .modelValue(let name)
                where !isTypedModelValue(name):
                return false
            default:
                break
            }
            throw TLAError.evaluation(
                message: "Attempted to check if non-record "
                    + "\(element) is in a set of records")
        }
        guard entries.count == fields.count else { return false }
        for field in fields {
            guard let entry = entries.first(where: {
                valuesEqual($0.key, .string(field.name))
            }) else { return false }
            guard try setMembershipChecker(for: field.domain, environment: &environment, operators: &operators, depth: depth, variables: variables)(entry.value)
            else { return false }
        }
        return true
    case .unary(.subset, let inner):
        guard case .set(let members) = element else {
            throw TLAError.evaluation(
                message: "Attempted to check if non-set \(element) "
                    + "is an element of SUBSET")
        }
        if members.isEmpty { return true }
        let inBase = try setMembershipChecker(for: inner, environment: &environment, operators: &operators, depth: depth, variables: variables)
        for member in members {
            guard try inBase(member) else { return false }
        }
        return true
    default:
        return nil
    }
}

/// The elements of a set value. Anything else is an evaluation error:
/// in TLA+ the operand would be undefined, and silently treating it
/// as empty could let a buggy spec pass.
func setElements(of value: Value, context: String) throws(TLAError) -> [Value] {
    guard case .set(let elements) = value else {
        throw TLAError.evaluation(message: "\(context) is not a set: \(value)")
    }
    return elements
}

/// Every combination of binder values, in domain order, so traces
/// and CHOOSE witnesses are deterministic. A binder domain must
/// evaluate to a finite set; `Nat` and friends fail here because
/// they are not values the evaluator can enumerate.
/// Owned-environment convenience for non-hot callers.
/// TLC's normalized order with UniqueString intern ranks in
/// place of alphabetical string/model-value order: CHOOSE
/// witnesses are picked in this order, so the string that
/// appears first in the module wins over the alphabetically
/// first, and a runtime-made string sorts after every source
/// string.
func internAwareSortKey(_ value: Value) -> String {
    func paddedRank(_ name: String) -> String {
        let rank = String(TLCRuntime.shared.internRank(name))
        return String(repeating: "0", count: max(0, 12 - rank.count))
            + rank
    }
    switch value {
    case .string(let string):
        return "2" + paddedRank(string)
    case .enumeration(_, let caseName, let payloads):
        return "3" + paddedRank(caseName) + "("
            + payloads.map { internAwareSortKey($0.value) }
                .joined(separator: ",") + ")"
    case .modelValue(let name):
        return "45" + paddedRank(name)
    case .optional(let wrapped):
        return wrapped.map { "4" + internAwareSortKey($0) } ?? "4"
    case .set(let elements):
        let size = String(elements.count)
        let paddedSize = String(
            repeating: "0", count: max(0, 10 - size.count)) + size
        return "5" + paddedSize
            + chooseOrdered(elements).map(internAwareSortKey)
                .joined(separator: ",")
    case .array(let elements):
        let size = String(elements.count)
        let paddedSize = String(
            repeating: "0", count: max(0, 10 - size.count)) + size
        return "6" + paddedSize
            + elements.map(internAwareSortKey).joined(separator: ",")
    case .dictionary(let entries):
        let size = String(entries.count)
        let paddedSize = String(
            repeating: "0", count: max(0, 10 - size.count)) + size
        // Decorate once: the comparator rebuilt both key
        // sort keys per comparison (slice 123).
        let body = entries
            .map {
                (key: internAwareSortKey($0.key),
                 value: internAwareSortKey($0.value))
            }
            .sorted { $0.key < $1.key }
            .map { $0.key + ":" + $0.value }
            .joined(separator: ",")
        return "7" + paddedSize + body
    default:
        return setElementSortKey(value)
    }
}

func chooseOrdered(_ elements: [Value]) -> [Value] {
    // Scalar containers (Bool/Int leaves under sets,
    // arrays, dictionaries, optionals) order the same
    // canonically as by intern-aware key, and callers
    // pass a set value's canonical elements: building
    // sort keys per CHOOSE (GameOfLife's Sum, one per
    // neighbour point; SlidingPuzzles' pieces, sets
    // of tuples) showed in profiles. Already in
    // order is decided by adjacent structural
    // comparisons, with no key strings and no
    // canonicalisation cache hash of the input
    // (slice 132).
    // One element is its own order, whatever
    // its kind: the key path below rebuilt a
    // sort key to discover that (slice 146).
    if elements.count <= 1 {
        return elements
    }
    // An already-ordered scalar-tuple set
    // (GameOfLife's neighbour points, one
    // CHOOSE per point per cell per state) is
    // decided by the fused tuple walk alone:
    // it validates every leaf even past a
    // decided prefix, so the separate
    // scalar-container walk over the same
    // leaves was a second traversal per
    // element (slice 146).
    if isCanonicalScalarTupleSet(elements) {
        return elements
    }
    // One index pass deciding both, borrowed:
    // the adjacent-order loop and the
    // `allSatisfy` scalar-container walk each
    // traversed (and the latter copied) every
    // element per CHOOSE (slice 144).
    var canonical = true
    for index in elements.indices {
        if !isScalarContainer(elements[index]) {
            canonical = false
            break
        }
        if index > elements.startIndex,
           scalarContainerOrder(
               elements[index - 1],
               elements[index]) != -1 {
            canonical = false
            break
        }
    }
    if canonical {
        return elements
    }
    func scalarTuple(_ value: borrowing Value) -> Bool {
        switch value {
        case .int, .bool:
            return true
        case .array(let elements), .set(let elements):
            for index in elements.indices
            where !scalarTuple(elements[index]) {
                return false
            }
            return true
        case .dictionary(let entries):
            for index in entries.indices
            where !scalarTuple(entries[index].key)
                || !scalarTuple(entries[index].value) {
                return false
            }
            return true
        case .optional(let wrapped):
            switch wrapped {
            case nil:
                return true
            case .some(let inner):
                return scalarTuple(inner)
            }
        default:
            return false
        }
    }
    if elements.indices.allSatisfy({
        scalarTuple(elements[$0])
    }) {
        return canonicalSetElements(elements)
    }
    // Strings, payload-free enumerations, and
    // model values order by the key prefix
    // ("2" / "3" / "45") then the padded
    // intern rank: decorating with the rank
    // itself decides the same order without
    // building a padded key string per element
    // per CHOOSE over a node set (slice 146).
    // Ranks are taken in element order, as the
    // key path took them, so first-use rank
    // assignment is unchanged.
    var named: [(kind: Int, rank: Int, index: Int)] = []
    named.reserveCapacity(elements.count)
    var allNamed = true
    for index in elements.indices {
        switch elements[index] {
        case .string(let name):
            named.append((
                0, TLCRuntime.shared.internRank(name),
                index))
        case .enumeration(_, let caseName, let payloads)
            where payloads.isEmpty:
            named.append((
                1, TLCRuntime.shared.internRank(caseName),
                index))
        case .modelValue(let name):
            named.append((
                2, TLCRuntime.shared.internRank(name),
                index))
        default:
            allNamed = false
        }
        if !allNamed { break }
    }
    if allNamed {
        return named
            .sorted {
                ($0.kind, $0.rank, $0.index)
                    < ($1.kind, $1.rank, $1.index)
            }
            .map { elements[$0.index] }
    }
    return elements
        .map { (key: internAwareSortKey($0), value: $0) }
        .sorted { $0.key < $1.key }
        .map(\.value)
}

func binderCombinations(
    _ binders: [TLABinder],
    environment: Environment,
    operators: OperatorTable,
    depth: Int,
    variables: [String] = []
) throws(TLAError) -> [[(id: Int, name: String, value: Value)]] {
    var environment = environment
    var operators = operators
    return try binderCombinations(
        binders, environment: &environment,
        operators: &operators, depth: depth, variables: variables)
}

func binderCombinations(
    _ binders: [TLABinder],
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String] = [],
    chooseOrder: Bool = false
) throws(TLAError) -> [[(id: Int, name: String, value: Value)]] {
    var combinations: [[(id: Int, name: String, value: Value)]] = [[]]
    for binder in binders {
        // Enumerating a binder domain normalizes it, as in TLC:
        // CHOOSE x \in {1, "a"} fails before any witness test.
        let enumerated = try evaluateBinderDomain(
            binder, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables)
        let domain = chooseOrder
            ? chooseOrdered(enumerated) : enumerated
        if let tupleNames = binder.tupleNames {
            var expanded: [[(id: Int, name: String, value: Value)]] = []
            for combination in combinations {
                for element in domain {
                    guard let components = sequenceElements(of: element),
                          components.count == tupleNames.count else {
                        throw TLAError.evaluation(
                            message: "tuple binder '\(binder.name)' cannot "
                                + "destructure \(element)"
                        )
                    }
                    expanded.append(
                        combination + zip(
                            binder.boundNameIDs, zip(tupleNames, components)
                        ).map {
                            (id: $0.0, name: $0.1.0, value: $0.1.1)
                        }
                    )
                }
            }
            combinations = expanded
        } else {
            combinations = combinations.flatMap { combination in
                domain.map {
                    combination + [(id: binder.nameID, name: binder.name, value: $0)]
                }
            }
        }
        guard combinations.count <= 1_000_000 else {
            throw TLAError.evaluation(message: "binder domains are too large to enumerate")
        }
    }
    return combinations
}


/// A streaming plan for a set expression whose
/// materialisation would hit an enumeration cap:
/// MCBinarySearch's `Seq(Values)`, overridden to
/// `UNION {[1..n -> Values] : n \in 1..8}`, where the
/// n = 8 function set alone has 390,625 elements but
/// the sorted survivors of the filter are few.
/// Candidates are generated one at a time and the
/// caller's predicate decides each, so only survivors
/// are ever collected. The plan is used only when
/// materialising would fail (a function/record set or
/// SUBSET over its cap, or more candidates than the
/// binder cap): below that, the materialised path
/// keeps its exact order, deduplication, and error
/// behaviour. In the streaming regime candidates may
/// repeat across union branches and are generated in
/// branch order rather than canonical set order, so a
/// predicate with side effects (PrintT) or one that
/// errors on some candidates can observe a different
/// order than TLC; the resulting set is the same.
indirect enum SetStreamPlan {
    case values([Value])
    case functionSet(domain: [Value], codomain: [Value])
    case recordSet(fields: [(name: String, values: [Value])])
    case subsets([Value])
    case union([(bindings: [(id: Int, value: Value)], plan: SetStreamPlan)])
    case filtered(
        element: Expr, binder: TLABinder,
        domain: SetStreamPlan, predicate: Expr?)
}

struct SetStreamEstimate {
    let plan: SetStreamPlan
    /// Candidate count, capped above every caller cap.
    let size: Int
    /// Materialising this set would hit an enumeration
    /// cap somewhere inside it.
    let materializationFails: Bool
}

private let setStreamSizeCap = 10_000_001

private func cappedProduct(_ factors: [Int]) -> Int {
    var result = 1
    for factor in factors {
        if factor == 0 { return 0 }
        if result > setStreamSizeCap / factor {
            return setStreamSizeCap
        }
        result *= factor
    }
    return result
}

private func cappedSum(_ terms: [Int]) -> Int {
    var result = 0
    for term in terms {
        result += term
        if result >= setStreamSizeCap { return setStreamSizeCap }
    }
    return result
}

/// Whether a binder domain could need streaming at
/// all, by shape: a function/record set, SUBSET, or
/// UNION somewhere in it, possibly through definitions
/// and set-builder filters. The common quantified
/// domains (intervals, constants, plain definitions)
/// skip plan building entirely, so their evaluation is
/// unchanged.
func mayNeedSetStreaming(
    _ expression: Expr, operators: borrowing OperatorTable,
    visitedDefinitions: Set<String> = []
) -> Bool {
    switch expression.kind {
    case .functionSet, .recordSet, .unary(.subset, _),
         .unary(.unionSet, _), .binary(.union, _, _):
        return true
    case .setBuilder(_, let binders, _):
        return binders.contains {
            mayNeedSetStreaming(
                $0.domain, operators: operators,
                visitedDefinitions: visitedDefinitions)
        }
    case .identifier(let name), .functionCall(let name, _):
        guard !visitedDefinitions.contains(name),
              let body = try? subexpressionBody(
                of: expression, operators: operators)
        else { return false }
        return mayNeedSetStreaming(
            body, operators: operators,
            visitedDefinitions: visitedDefinitions.union([name]))
    case .letIn(let bindings, let body)
        where bindings.allSatisfy({ $0.parameters.isEmpty }):
        return mayNeedSetStreaming(
            substitutingLetBindings(body, bindings: bindings),
            operators: operators,
            visitedDefinitions: visitedDefinitions)
    case .label(_, let body):
        return mayNeedSetStreaming(
            body, operators: operators,
            visitedDefinitions: visitedDefinitions)
    default:
        return false
    }
}

/// Builds a streaming plan for a set expression, or nil
/// when the shape is not streamable (the caller then
/// materialises as before, with its usual errors).
/// Building evaluates the small parts (function-set
/// domains and codomains, UNION builder binders and
/// predicates); a failure there also yields nil so the
/// materialised path reports the error.
/// Size of a set expression without materialising it:
/// a function set's codomain and a record set's field
/// domains are estimated recursively, where
/// setStreamEstimate evaluates them to build a
/// streaming plan (NanoBlockchain's Ledger estimate
/// evaluated SignedBlock \cup {NoBlock}, 319 records
/// canonicalised, per ledger entry per state).
/// Nil when the size cannot be decided cheaply.
func setSizeEstimate(
    of expression: Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String],
    visitedDefinitions: Set<String> = []
) -> (size: Int, materializationFails: Bool)? {
    func estimate(
        _ expr: Expr, visited: Set<String> = visitedDefinitions
    ) -> (size: Int, materializationFails: Bool)? {
        setSizeEstimate(
            of: expr, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables, visitedDefinitions: visited)
    }
    switch expression.kind {
    case .functionSet(let domain, let codomain):
        guard let domainSize = estimate(domain),
              let codomainSize = estimate(codomain)
        else { return nil }
        let size = cappedProduct(
            Array(
                repeating: codomainSize.size,
                count: min(domainSize.size, 64)))
        return (
            size,
            size > 100_000 || domainSize.materializationFails
                || codomainSize.materializationFails)
    case .recordSet(let fields):
        var sizes: [Int] = []
        var fails = false
        for field in fields {
            guard let fieldSize = estimate(field.domain)
            else { return nil }
            sizes.append(fieldSize.size)
            fails = fails || fieldSize.materializationFails
        }
        let size = cappedProduct(sizes)
        return (size, size > 100_000 || fails)
    case .unary(.subset, let inner):
        guard let innerSize = estimate(inner) else { return nil }
        return (
            cappedProduct(
                Array(repeating: 2, count: min(innerSize.size, 64))),
            innerSize.size > 17 || innerSize.materializationFails)
    case .binary(.union, let left, let right):
        guard let leftSize = estimate(left),
              let rightSize = estimate(right)
        else { return nil }
        return (
            cappedSum([leftSize.size, rightSize.size]),
            leftSize.materializationFails
                || rightSize.materializationFails)
    case .setBuilder(_, let binders, _):
        var sizes: [Int] = []
        var fails = false
        for binder in binders {
            guard let domainSize = estimate(binder.domain)
            else { return nil }
            sizes.append(domainSize.size)
            fails = fails || domainSize.materializationFails
        }
        return (cappedProduct(sizes), fails)
    case .identifier(let name), .functionCall(let name, _):
        if !visitedDefinitions.contains(name),
           let body = try? subexpressionBody(
               of: expression, operators: operators),
           body != expression {
            return estimate(
                body,
                visited: visitedDefinitions.union([name]))
        }
        guard let value = try? evaluate(
            expression, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables),
              let elements = try? setElements(
                  of: value, context: "set size estimate")
        else { return nil }
        return (elements.count, false)
    case .letIn(let bindings, let body)
        where bindings.allSatisfy({ $0.parameters.isEmpty }):
        return estimate(
            substitutingLetBindings(body, bindings: bindings))
    case .label(_, let body):
        return estimate(body)
    default:
        guard let value = try? evaluate(
            expression, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables),
              let elements = try? setElements(
                  of: value, context: "set size estimate")
        else { return nil }
        return (elements.count, false)
    }
}

func setStreamEstimate(
    of expression: Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String],
    visitedDefinitions: Set<String> = []
) -> SetStreamEstimate? {
    func estimate(
        _ expr: Expr, visited: Set<String> = visitedDefinitions
    ) -> SetStreamEstimate? {
        setStreamEstimate(
            of: expr, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables, visitedDefinitions: visited)
    }
    switch expression.kind {
    case .functionSet(let domain, let codomain):
        guard let domainValue = try? evaluate(
            domain, environment: &environment,
            operators: &operators, depth: depth, variables: variables),
              let codomainValue = try? evaluate(
                codomain, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables),
              let domainValues = try? setElements(
                of: domainValue, context: "function-set domain"),
              let codomainValues = try? setElements(
                of: codomainValue, context: "function-set codomain")
        else { return nil }
        let size = cappedProduct(
            Array(repeating: codomainValues.count,
                  count: domainValues.count))
        return SetStreamEstimate(
            plan: .functionSet(
                domain: domainValues, codomain: codomainValues),
            size: size, materializationFails: size > 100_000)
    case .recordSet(let fields):
        var fieldValues: [(name: String, values: [Value])] = []
        for field in fields {
            guard let value = try? evaluate(
                field.domain, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables),
                  let values = try? setElements(
                    of: value,
                    context: "record-set field '\(field.name)'")
            else { return nil }
            fieldValues.append((field.name, values))
        }
        let size = cappedProduct(fieldValues.map { $0.values.count })
        return SetStreamEstimate(
            plan: .recordSet(fields: fieldValues),
            size: size, materializationFails: size > 100_000)
    case .unary(.subset, let inner):
        guard let value = try? evaluate(
            inner, environment: &environment,
            operators: &operators, depth: depth, variables: variables),
              let elements = try? setElements(
                of: value, context: "SUBSET operand")
        else { return nil }
        return SetStreamEstimate(
            plan: .subsets(elements),
            size: cappedProduct(
                Array(repeating: 2, count: elements.count)),
            materializationFails: elements.count > 17)
    case .unary(.unionSet, let inner):
        switch inner.kind {
        case .setBuilder(let element, let binders, let predicate):
            guard let combinations = try? binderCombinations(
                binders, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            else { return nil }
            let saved = environment.savedValues(
                forIDs: binders.flatMap(\.boundNameIDs))
            defer { environment.restore(saved) }
            var branches: [(
                bindings: [(id: Int, value: Value)],
                plan: SetStreamEstimate
            )] = []
            for combination in combinations {
                for entry in combination {
                    environment.set(entry.value, forID: entry.id)
                }
                if let predicate {
                    guard let value = try? evaluate(
                        predicate, environment: &environment,
                        operators: &operators, depth: depth,
                        variables: variables),
                          case .bool(let holds) = value
                    else { return nil }
                    guard holds else { continue }
                }
                guard let branch = estimate(element) else {
                    return nil
                }
                branches.append((
                    combination.map { (id: $0.id, value: $0.value) },
                    branch))
            }
            return SetStreamEstimate(
                plan: .union(branches.map {
                    (bindings: $0.bindings, plan: $0.plan.plan)
                }),
                size: cappedSum(branches.map { $0.plan.size }),
                materializationFails: branches.contains {
                    $0.plan.materializationFails
                })
        case .setLiteral(let elements):
            var branches: [SetStreamEstimate] = []
            for element in elements {
                guard let branch = estimate(element) else {
                    return nil
                }
                branches.append(branch)
            }
            return SetStreamEstimate(
                plan: .union(branches.map {
                    (bindings: [], plan: $0.plan)
                }),
                size: cappedSum(branches.map(\.size)),
                materializationFails: branches.contains {
                    $0.materializationFails
                })
        default:
            return nil
        }
    case .binary(.union, let left, let right):
        guard let leftEstimate = estimate(left),
              let rightEstimate = estimate(right)
        else { return nil }
        return SetStreamEstimate(
            plan: .union([
                (bindings: [], plan: leftEstimate.plan),
                (bindings: [], plan: rightEstimate.plan),
            ]),
            size: cappedSum([leftEstimate.size, rightEstimate.size]),
            materializationFails: leftEstimate.materializationFails
                || rightEstimate.materializationFails)
    case .setBuilder(let element, let binders, let predicate):
        guard binders.count == 1, binders[0].tupleNames == nil,
              let domain = estimate(binders[0].domain)
        else { return nil }
        return SetStreamEstimate(
            plan: .filtered(
                element: element, binder: binders[0],
                domain: domain.plan, predicate: predicate),
            size: domain.size,
            materializationFails: domain.materializationFails)
    case .identifier(let name), .functionCall(let name, _):
        if case .identifier = expression.kind,
           let value = environment[name],
           let elements = try? setElements(
            of: value, context: "set value") {
            return SetStreamEstimate(
                plan: .values(elements), size: elements.count,
                materializationFails: false)
        }
        guard !visitedDefinitions.contains(name),
              let body = try? subexpressionBody(
                of: expression, operators: operators)
        else { return nil }
        return estimate(
            body, visited: visitedDefinitions.union([name]))
    case .setLiteral(let elements):
        var values: [Value] = []
        for element in elements {
            guard let value = try? evaluate(
                element, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            else { return nil }
            values.append(value)
        }
        let canonical = canonicalSetElements(values)
        return SetStreamEstimate(
            plan: .values(canonical), size: canonical.count,
            materializationFails: false)
    case .binary(.range, _, _):
        guard let value = try? evaluate(
            expression, environment: &environment,
            operators: &operators, depth: depth, variables: variables),
              let elements = try? setElements(
                of: value, context: "interval")
        else { return nil }
        return SetStreamEstimate(
            plan: .values(elements), size: elements.count,
            materializationFails: false)
    case .letIn(let bindings, let body)
        where bindings.allSatisfy({ $0.parameters.isEmpty }):
        return estimate(
            substitutingLetBindings(body, bindings: bindings))
    case .label(_, let body):
        return estimate(body)
    default:
        return nil
    }
}

/// Streams a plan's candidates to `body` one at a time;
/// `body` returns false to stop early.
func streamSetElements(
    _ plan: SetStreamPlan,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String],
    body: (Value, inout Environment, inout OperatorTable) throws(TLAError) -> Bool
) throws(TLAError) {
    switch plan {
    case .values(let values):
        for value in values {
            guard try body(value, &environment, &operators) else { return }
        }
    case .functionSet(let domain, let codomain):
        var entries: [DictionaryEntry] = []
        entries.reserveCapacity(domain.count)
        func generate(_ index: Int) throws(TLAError) -> Bool {
            if index == domain.count {
                return try body(.dictionary(entries), &environment, &operators)
            }
            for value in codomain {
                entries.append(DictionaryEntry(
                    key: domain[index], value: value))
                let keepGoing = try generate(index + 1)
                entries.removeLast()
                guard keepGoing else { return false }
            }
            return true
        }
        _ = try generate(0)
    case .recordSet(let fields):
        var entries: [DictionaryEntry] = []
        entries.reserveCapacity(fields.count)
        func generate(_ index: Int) throws(TLAError) -> Bool {
            if index == fields.count {
                return try body(.dictionary(entries), &environment, &operators)
            }
            for value in fields[index].values {
                entries.append(DictionaryEntry(
                    key: .string(fields[index].name), value: value))
                let keepGoing = try generate(index + 1)
                entries.removeLast()
                guard keepGoing else { return false }
            }
            return true
        }
        _ = try generate(0)
    case .subsets(let elements):
        var subset: [Value] = []
        func generate(_ index: Int) throws(TLAError) -> Bool {
            if index == elements.count {
                return try body(.set(canonicalSetElements(subset)), &environment, &operators)
            }
            guard try generate(index + 1) else { return false }
            subset.append(elements[index])
            let keepGoing = try generate(index + 1)
            subset.removeLast()
            return keepGoing
        }
        _ = try generate(0)
    case .union(let branches):
        for branch in branches {
            let saved = environment.savedValues(
                forIDs: branch.bindings.map(\.id))
            for binding in branch.bindings {
                environment.set(binding.value, forID: binding.id)
            }
            do {
                var stopped = false
                try streamSetElements(
                    branch.plan, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables
                ) { (value: Value, env: inout Environment,
                     ops: inout OperatorTable) throws(TLAError) -> Bool in
                    let keepGoing = try body(value, &env, &ops)
                    if !keepGoing { stopped = true }
                    return keepGoing
                }
                environment.restore(saved)
                if stopped { return }
            } catch {
                environment.restore(saved)
                throw error
            }
        }
    case .filtered(let element, let binder, let domain, let predicate):
        let saved = environment.savedValues(
            forIDs: binder.boundNameIDs)
        defer { environment.restore(saved) }
        try streamSetElements(
            domain, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables
        ) { (candidate: Value, env: inout Environment,
                 ops: inout OperatorTable) throws(TLAError) -> Bool in
            env.set(candidate, forID: binder.nameID)
            if let predicate {
                let value = try evaluate(
                    predicate, environment: &env,
                    operators: &ops, depth: depth,
                    variables: variables)
                guard case .bool(let holds) = value else {
                    throw TLAError.evaluation(
                        message: "set-builder predicate did not "
                            + "evaluate to Bool")
                }
                guard holds else { return true }
            }
            let produced = try evaluate(
                element, environment: &env,
                operators: &ops, depth: depth,
                variables: variables)
            return try body(produced, &env, &ops)
        }
    }
}

/// The index of a scalar key in a dictionary's entries,
/// decided by direct scalar comparison instead of the
/// generic comparability/equality walk per entry
/// (MCCRDT's function lookups over model-value and
/// string domains, per successor; slice 127). The
/// linear-search failure order is preserved: with
/// `checkComparability`, an incomparable scalar key
/// reached before the match throws through
/// `checkComparable`, as the generic search did.
/// `handled` is false when a non-scalar entry key is
/// reached first, leaving the generic search to decide.
private func scalarKeyIndex(
    _ entries: borrowing [DictionaryEntry],
    key: borrowing Value,
    checkComparability: Bool
) throws(TLAError) -> (handled: Bool, index: Int?) {
    // Entries are read through the buffer
    // pointer: the bounds check and entry
    // projection per scanned entry were part
    // of the remaining-timeout profiles
    // (slice 161), as on Environment.index.
    return try entries.withUnsafeBufferPointer {
        (buffer) throws(TLAError) in
        // One loop per probe kind, entry keys read
        // borrowed by index: the nested probe/entry
        // switch through a throwing closure per entry
        // was MCCRDT's EXCEPT/lookup profile (slice 137;
        // slices 127/135 removed the copies). Each loop
        // keeps the linear-search failure order: an
        // incomparable entry reached before the match
        // throws through `checkComparable` when
        // `checkComparability` is set, and a structured
        // entry the scalar reading cannot decide returns
        // unhandled for the generic search.
        switch key {
        case .bool(let probe):
            for index in buffer.indices {
                switch buffer[index].key {
                case .bool(let value):
                    if value == probe { return (true, index) }
                case .int, .string:
                    if checkComparability {
                        try checkComparable(
                            buffer[index].key, copy key)
                    }
                case .modelValue(let name):
                    if checkComparability,
                       isTypedModelValue(name) {
                        try checkComparable(
                            buffer[index].key, copy key)
                    }
                default:
                    return (false, nil)
                }
            }
            return (true, nil)
        case .int(let probe):
            for index in buffer.indices {
                switch buffer[index].key {
                case .int(let value):
                    if value == probe { return (true, index) }
                case .bool, .string:
                    if checkComparability {
                        try checkComparable(
                            buffer[index].key, copy key)
                    }
                case .modelValue(let name):
                    if checkComparability,
                       isTypedModelValue(name) {
                        try checkComparable(
                            buffer[index].key, copy key)
                    }
                default:
                    return (false, nil)
                }
            }
            return (true, nil)
        case .string(let probe):
            for index in buffer.indices {
                switch buffer[index].key {
                case .string(let value):
                    if value == probe { return (true, index) }
                case .enumeration:
                    break  // Comparable, never equal.
                case .bool, .int:
                    if checkComparability {
                        try checkComparable(
                            buffer[index].key, copy key)
                    }
                case .modelValue(let name):
                    if checkComparability,
                       isTypedModelValue(name) {
                        try checkComparable(
                            buffer[index].key, copy key)
                    }
                default:
                    return (false, nil)
                }
            }
            return (true, nil)
        case .modelValue(let probe):
            if !checkComparability {
                // EXCEPT searches by equality alone:
                // no entry can fail, so the typed test
                // on the probe is wasted work per
                // update (MCCRDT's ![n][n]; slice 149).
                for index in buffer.indices {
                    // Switch borrowed: the if-case
                    // match copied each scanned key,
                    // retaining its name (slice 150).
                    switch buffer[index].key {
                    case .modelValue(let name)
                        where name == probe:
                        return (true, index)
                    default:
                        break
                    }
                }
                return (true, nil)
            }
            // A model-value probe decides every entry
            // kind here, as checkComparable does: an
            // untyped probe compares unequal to everything
            // but itself, a typed probe rejects every
            // non-model entry and typed entries of another
            // type, in scan order.
            let probeTypeByte = typedModelValueTypeByte(probe)
            let probeTyped = probeTypeByte != nil
            if !probeTyped {
                // Nothing scanned can fail: the search is
                // the name comparison alone, without
                // asking whether each entry key is typed
                // (MCCRDT's node lookups per successor;
                // slice 147).
                for index in buffer.indices {
                    // Switch borrowed: the if-case
                    // match copied each scanned key,
                    // retaining its name (slice 150).
                    switch buffer[index].key {
                    case .modelValue(let name)
                        where name == probe:
                        return (true, index)
                    default:
                        break
                    }
                }
                return (true, nil)
            }
            for index in buffer.indices {
                switch buffer[index].key {
                case .modelValue(let name):
                    if name == probe { return (true, index) }
                    if checkComparability,
                       let entryTypeByte
                           = typedModelValueTypeByte(name),
                       entryTypeByte != probeTypeByte {
                        try checkComparable(
                            buffer[index].key, copy key)
                    }
                default:
                    if checkComparability, probeTyped {
                        try checkComparable(
                            buffer[index].key, copy key)
                    }
                }
            }
            return (true, nil)
        default:
            return (false, nil)
        }
    }
}

/// The index of a scalar-tuple key in a
/// dictionary's entries, decided by one structural
/// order walk per entry instead of the generic
/// comparability walk plus the equality walk
/// (GameOfLife's `grid[<<x, y>>]` per neighbour
/// point per cell per state; slice 142). An entry
/// that is not a scalar tuple falls back to the
/// generic per-entry decision, so TLC's linear
/// failure order is preserved: an incomparable
/// entry reached before the match still throws
/// when `checkComparability` is set, and a
/// dictionary-representation tuple key still
/// matches by equality. `handled` is false when
/// the probe is not a scalar tuple.
private func scalarTupleKeyIndex(
    _ entries: borrowing [DictionaryEntry],
    key: borrowing Value,
    checkComparability: Bool
) throws(TLAError) -> (handled: Bool, index: Int?) {
    // Entries are read through the buffer
    // pointer: the bounds check and entry
    // projection per scanned entry were part
    // of the remaining-timeout profiles
    // (slice 161), as on Environment.index.
    return try entries.withUnsafeBufferPointer {
        (buffer) throws(TLAError) in
        guard isScalarTuple(key) else {
            return (false, nil)
        }
        // An int-pair probe (GameOfLife's
        // `grid[<<x, y>>]` per neighbour point)
        // scans int-pair entries by equality
        // alone: comparable by construction, and
        // the order walk's leaf extraction and
        // tail validation per entry bought
        // nothing once equality is the question.
        // A non-pair entry keeps the general
        // per-entry decision below, so the
        // linear failure order is unchanged
        // (slice 148).
        if let probe = intPair(key) {
            for index in buffer.indices {
                if let entry = intPair(buffer[index].key) {
                    if entry.0 == probe.0,
                       entry.1 == probe.1
                    {
                        return (true, index)
                    }
                    continue
                }
                if let order = scalarTupleOrder(
                    buffer[index].key, key)
                {
                    if order == 0 { return (true, index) }
                    continue
                }
                if checkComparability,
                   !areTriviallyComparable(
                       buffer[index].key, key) {
                    try checkComparable(
                        buffer[index].key, copy key)
                }
                if valuesEqual(buffer[index].key, key) {
                    return (true, index)
                }
            }
            return (true, nil)
        }
        for index in buffer.indices {
            if let order = scalarTupleOrder(
                buffer[index].key, key)
            {
                if order == 0 { return (true, index) }
                continue
            }
            if checkComparability,
               !areTriviallyComparable(buffer[index].key, key) {
                try checkComparable(
                    buffer[index].key, copy key)
            }
            if valuesEqual(buffer[index].key, key) {
                return (true, index)
            }
        }
        return (true, nil)
    }
}

/// Direct index for the common function-over-an-
/// interval shape (entries in domain order): the
/// candidate entry is checked, and every earlier key
/// must be an integer below the probe (comparable
/// with it, and not the match TLC's linear search
/// would have stopped at) for the jump to preserve
/// the linear-search failure semantics. Earlier keys
/// are read borrowed by index: the slice closure
/// copied each scanned entry, retaining its key and
/// value (slice 140).
private func intervalDirectIndex(
    _ entries: borrowing [DictionaryEntry], key: borrowing Value
) -> Int? {
    return entries.withUnsafeBufferPointer {
        buffer in
        let probe: Int
        switch key {
        case .int(let value): probe = value
        default: return nil
        }
        guard !buffer.isEmpty,
              case .int(let firstKey) = buffer[0].key
        else { return nil }
        let offset = probe - firstKey
        // The candidate key read borrowed: the
        // derived equality copied it (and the probe)
        // per lookup (slice 150).
        guard buffer.indices.contains(offset),
              case .int(let candidate) = buffer[offset].key,
              candidate == probe
        else { return nil }
        for index in 0..<offset {
            guard case .int(let earlier) = buffer[index].key,
                  earlier < probe
            else { return nil }
        }
        return offset
    }
}

/// Where `f[x]` lands in `f`: the entry index of
/// a record/function lookup by key, or the element
/// index of a sequence index (1-based), with
/// `tlaApply`'s failures. Deciding the index
/// without copying the value out lets a nested
/// index apply its outer key to the inner entry
/// borrowed in place (slice 150).
@inline(__always)
func tlaApplyIndex(
    _ base: borrowing Value, key: borrowing Value
) throws(TLAError) -> Int {
    switch base {
    case .array(let elements):
        let position: Int
        switch key {
        case .int(let value): position = value
        default:
            throw TLAError.evaluation(message: "sequence index is not an integer: \(key)")
        }
        guard (1...elements.count).contains(position) else {
            throw TLAError.evaluation(
                message: "sequence index \(position) out of bounds (length \(elements.count))"
            )
        }
        return position - 1
    case .dictionary(let entries):
        if let offset = intervalDirectIndex(entries, key: key) {
            return offset
        }
        // Scalar keys search by direct comparison, with
        // the same failure order (slice 127).
        let scalar = try scalarKeyIndex(
            entries, key: key, checkComparability: true)
        if scalar.handled {
            guard let index = scalar.index else {
                throw TLAError.evaluation(
                    message: "function has no value for key \(key) (outside its domain)"
                )
            }
            return index
        }
        // Scalar-tuple keys search by structural
        // order, with the same failure order
        // (slice 142).
        let tuple = try scalarTupleKeyIndex(
            entries, key: key, checkComparability: true)
        if tuple.handled {
            guard let index = tuple.index else {
                throw TLAError.evaluation(
                    message: "function has no value for key \(key) (outside its domain)"
                )
            }
            return index
        }
        // TLC searches a function's domain linearly, comparing
        // each key: an incomparable key reached before the match
        // is an evaluation failure. Entries are read
        // borrowed by index: iterating copied each
        // scanned entry, retaining its key and value.
        for index in entries.indices {
            if !areTriviallyComparable(
                entries[index].key, key) {
                try checkComparable(
                    entries[index].key, copy key)
            }
            if valuesEqual(entries[index].key, key) {
                return index
            }
        }
        throw TLAError.evaluation(
            message: "function has no value for key \(key) (outside its domain)"
        )
    default:
        throw TLAError.evaluation(message: "applying a non-function value \(base)")
    }
}

/// TLA+ function application `f[x]`: a record/function lookup by
/// key, or a sequence index (1-based).
func tlaApply(
    _ base: borrowing Value, key: borrowing Value
) throws(TLAError) -> Value {
    switch base {
    case .array(let elements):
        return elements[
            try tlaApplyIndex(base, key: key)]
    case .dictionary(let entries):
        return entries[
            try tlaApplyIndex(base, key: key)].value
    default:
        // Throws the non-function failure.
        _ = try tlaApplyIndex(base, key: key)
        throw TLAError.evaluation(
            message: "applying a non-function value \(base)")
    }
}

/// Whether a dictionary entry key is the inner
/// key a nested index searched for, decided for
/// scalar keys by direct payload comparison: the
/// general `valuesEqual` walk (buffer test, then
/// nested switches) per nested read cost more
/// than the copy the borrowed path saves.
/// Non-scalar keys fall back to it (slice 150).
@inline(__always)
private func scalarKeyMatches(
    _ entryKey: borrowing Value,
    _ innerKey: borrowing Value
) -> Bool {
    switch entryKey {
    case .modelValue(let name):
        switch innerKey {
        case .modelValue(let probe): return name == probe
        default: return false
        }
    case .string(let name):
        switch innerKey {
        case .string(let probe): return name == probe
        default: return false
        }
    case .int(let value):
        switch innerKey {
        case .int(let probe): return value == probe
        default: return false
        }
    case .bool(let value):
        switch innerKey {
        case .bool(let probe): return value == probe
        default: return false
        }
    default:
        return valuesEqual(entryKey, innerKey)
    }
}

/// The outer application of a nested index whose
/// inner lookup already decided `innerIndex` in
/// the borrowed `base`: applies `key` to that
/// entry borrowed in place, or nil when the entry
/// no longer matches the inner key (the
/// environment reshaped under the outer key's
/// evaluation, and the caller falls back to the
/// generic inner read). Slice 150.
@inline(__always)
private func tlaApplyNestedEntry(
    _ base: borrowing Value,
    innerIndex: Int,
    innerKey: borrowing Value,
    key: borrowing Value
) throws(TLAError) -> Value? {
    switch base {
    case .dictionary(let entries)
        where innerIndex < entries.count
            && scalarKeyMatches(
                entries[innerIndex].key, innerKey):
        return try tlaApply(
            entries[innerIndex].value, key: key)
    case .array(let elements)
        where innerIndex < elements.count:
        return try tlaApply(
            elements[innerIndex], key: key)
    default:
        return nil
    }
}

/// Whether an EXCEPT leaf produced the value that
/// was already there, decided cheaply: the same
/// buffer, or equal scalars. A structural walk would
/// cost more than the entry-array copy it saves
/// (slice 139).
private func exceptLeafUnchanged(
    _ updated: borrowing Value, _ previous: borrowing Value
) -> Bool {
    if sameValueBuffer(updated, previous) { return true }
    switch updated {
    case .int, .bool, .string, .modelValue:
        return valuesEqual(updated, previous)
    default:
        return false
    }
}

private func applyingExcept(
    _ update: borrowing TLAExceptUpdate,
    pathIndex: Int = 0,
    to base: consuming Value,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String] = []
) throws(TLAError) -> Value {
    // The path is walked by index: rebuilding the remaining
    // path array (and the update carrying it) per level
    // allocated on every EXCEPT, the philosophers profile's
    // common successor shape. The base is consumed: a
    // multi-update EXCEPT feeds each result into the next
    // update, and a consumed result's entry buffer is
    // uniquely referenced, so later updates mutate it in
    // place instead of copy-on-writing the entries (and
    // retaining every key and value) per update. A base
    // still shared with the state copies exactly as
    // before (slice 139).
    guard pathIndex < update.path.count else {
        // `@` reads the old value at this path.
        let token = environment.binding(forID: atNameID)
        defer { environment.restore(token) }
        environment.set(base, for: token)
        return try evaluate(
            update.value, environment: &environment, operators: &operators, depth: depth, variables: variables
        )
    }
    let key: Value
    switch update.path[pathIndex] {
    case .key(let keyExpression):
        key = try evaluate(
            keyExpression, environment: &environment, operators: &operators, depth: depth, variables: variables
        )
    case .field(let name):
        key = .string(name)
    }
    switch consume base {
    case .array(var elements):
        guard case .int(let position) = key,
              (1...elements.count).contains(position) else {
            // TLC warns and leaves the value unchanged.
            return .array(elements)
        }
        let updated = try applyingExcept(
            update, pathIndex: pathIndex + 1,
            to: elements[position - 1],
            environment: &environment, operators: &operators, depth: depth, variables: variables
        )
        // A no-op leaf (or a nested no-op) keeps the
        // original buffer: assigning would copy-on-write
        // the elements for an identical value.
        if exceptLeafUnchanged(updated, elements[position - 1]) {
            return .array(elements)
        }
        elements[position - 1] = updated
        return .array(elements)
    case .dictionary(var entries):
        // Direct index for interval-domain functions, as in
        // tlaApply; the linear search is the fallback.
        let directIndex = intervalDirectIndex(entries, key: key)
        // Scalar keys search by direct comparison; EXCEPT
        // never fails on an incomparable key, it only
        // searches by equality (slice 127). A direct
        // index hit already decided the search, so the
        // linear scan does not run again (slice 128).
        let searchedIndex: Int?
        if let directIndex {
            searchedIndex = directIndex
        } else {
            let scalar = try scalarKeyIndex(
                entries, key: key, checkComparability: false)
            if scalar.handled {
                searchedIndex = scalar.index
            } else {
                // Scalar-tuple keys likewise
                // (slice 142).
                let tuple = try scalarTupleKeyIndex(
                    entries, key: key,
                    checkComparability: false)
                searchedIndex = tuple.handled
                    ? tuple.index
                    : entries.firstIndex(where: {
                        valuesEqual($0.key, key)
                    })
            }
        }
        guard let index = searchedIndex else {
            // TLC warns and leaves the value unchanged.
            return .dictionary(entries)
        }
        let updated = try applyingExcept(
            update, pathIndex: pathIndex + 1,
            to: entries[index].value,
            environment: &environment, operators: &operators, depth: depth, variables: variables
        )
        if exceptLeafUnchanged(updated, entries[index].value) {
            return .dictionary(entries)
        }
        entries[index].value = updated
        return .dictionary(entries)
    case let other:
        throw TLAError.evaluation(message: "EXCEPT on a non-function value \(other)")
    }
}


/// The operator an operator argument denotes: a LAMBDA over its
/// parameters, or an existing operator named bare (`SelectSeq(s,
/// IsEven)`). Anything else is an evaluation error, as in TLC, where
/// an operator argument must be an operator.
/// Applies an operator argument (a LAMBDA or operator name
/// bound by a builtin such as SelectSeq) to argument values:
/// parameters and the operator itself bind by trail and
/// restore on exit, instead of copying the environment and
/// operator table per application.
func applyOperatorArgument(
    _ analyzedOperator: AnalyzedOperator,
    arguments: [Value],
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value {
    // Captured bindings install directly, then
    // parameters and the operator itself override
    // them, as the single combined install did;
    // restoring in the reverse order of the two
    // installs is the combined restore (slice 141).
    let installedCapturedEnvironment = environment.install(
        analyzedOperator.capturedEnvironment)
    var environmentBindings: [(id: Int, value: Value)] = []
    environmentBindings.reserveCapacity(arguments.count)
    for (parameter, value) in zip(
        analyzedOperator.parameters, arguments
    ) {
        environmentBindings.append((parameter.nameID, value))
    }
    let installedEnvironment = environment.install(
        environmentBindings)
    let installedCapturedOperators = operators.install(
        analyzedOperator.capturedOperators)
    let installedOperators = operators.install(
        [(analyzedOperator.nameID,
          OperatorBox(analyzedOperator))])
    defer {
        environment.restoreInstalled(installedEnvironment)
        environment.restoreInstalled(
            installedCapturedEnvironment)
        operators.restoreInstalled(installedOperators)
        operators.restoreInstalled(installedCapturedOperators)
    }
    return try evaluate(
        analyzedOperator.expression, environment: &environment,
        operators: &operators, depth: depth, variables: variables)
}

/// The syntactic call/identifier name ids of a body,
/// cached by expression identity on the operator
/// table's shared cache (slice 137): the walk is a
/// pure function of the tree, while the captured
/// values and boxes are still read fresh at every
/// capture.
private func collectedNameIDs(
    in body: Expr, operators: borrowing OperatorTable
) -> (calls: [Int], identifiers: [Int]) {
    // Cached on the node itself (slice 146):
    // the mentions-cache dictionary hashed the
    // node identity under its lock at every
    // LET / lazy-constructor capture.
    if let cached = body.cachedCollectedNames() {
        return cached
    }
    var calls: [Int] = []
    var identifiers: [Int] = []
    collectNameIDs(
        in: body, calls: &calls, identifiers: &identifiers)
    body.storeCollectedNames(
        calls: calls, identifiers: identifiers)
    return (calls, identifiers)
}

/// The operator bindings in scope at an operator argument,
/// for the names its body references (see
/// `AnalyzedOperator.capturedOperators`). Names the operator
/// binds itself (its parameters, and its own name for a
/// recursive definition) are not captured.
private func capturedOperators(
    forBody body: Expr, excludingIDs excluded: [Int],
    operators: borrowing OperatorTable
) -> [CapturedOperator] {
    let (calls, identifiers) = collectedNameIDs(
        in: body, operators: operators)
    var captured: [CapturedOperator] = []
    // Calls first, then identifiers that are not
    // calls, without building the concatenated and
    // filtered arrays per capture (slice 141).
    for id in calls where !excluded.contains(id) {
        if let box = operators.box(id: id) {
            captured.append(CapturedOperator(id: id, box: box))
        }
    }
    for id in identifiers
    where !calls.contains(id) && !excluded.contains(id) {
        if let box = operators.box(id: id) {
            captured.append(CapturedOperator(id: id, box: box))
        }
    }
    // Sorted by id: capture order is not semantic, and
    // deterministic order keeps operator equality and
    // cache keys stable across captures of the same names.
    if captured.count > 1 {
        captured.sort { $0.id < $1.id }
    }
    return captured
}

/// Both capture sets in one name-collection pass: a LET
/// evaluation or lazy-constructor argument capture used to
/// walk the body twice (once per set) per successor.
func capturedBindings(
    forBody body: Expr, excludingIDs excluded: [Int],
    environment: borrowing Environment,
    operators: borrowing OperatorTable
) -> (environment: [CapturedValue],
      operators: [CapturedOperator]) {
    let captured = capturedBindingsWithMentions(
        forBody: body, excludingIDs: excluded,
        environment: environment, operators: operators)
    return (captured.environment, captured.operators)
}

/// `capturedBindings` plus the body's mentioned
/// call/identifier ids: LET box reuse keys on the
/// sibling boxes a binding mentions, which the
/// captures deliberately exclude (slice 145).
func capturedBindingsWithMentions(
    forBody body: Expr, excludingIDs excluded: [Int],
    environment: borrowing Environment,
    operators: borrowing OperatorTable
) -> (environment: [CapturedValue],
      operators: [CapturedOperator],
      calls: [Int], identifiers: [Int]) {
    let (calls, identifiers) = collectedNameIDs(
        in: body, operators: operators)
    var capturedEnvironment: [CapturedValue] = []
    for id in identifiers where !excluded.contains(id) {
        if let value = environment.value(forID: id) {
            capturedEnvironment.append(
                CapturedValue(id: id, value: value))
        }
    }
    var capturedOperators: [CapturedOperator] = []
    for id in calls where !excluded.contains(id) {
        if let box = operators.box(id: id) {
            capturedOperators.append(
                CapturedOperator(id: id, box: box))
        }
    }
    for id in identifiers
    where !calls.contains(id) && !excluded.contains(id) {
        if let box = operators.box(id: id) {
            capturedOperators.append(
                CapturedOperator(id: id, box: box))
        }
    }
    if capturedEnvironment.count > 1 {
        capturedEnvironment.sort { $0.id < $1.id }
    }
    if capturedOperators.count > 1 {
        capturedOperators.sort { $0.id < $1.id }
    }
    return (
        capturedEnvironment, capturedOperators,
        calls, identifiers)
}

func operatorArgument(
    _ argument: Expr,
    arity: Int,
    environment: borrowing Environment,
    operators: inout OperatorTable,
    line: Int, column: Int = 0
) throws(TLAError) -> AnalyzedOperator {
    switch argument.kind {
    case .lambda(let parameters, let body):
        guard parameters.count == arity else {
            throw TLAError.evaluation(
                message: "LAMBDA takes \(parameters.count) parameter(s), "
                    + "the operator parameter takes \(arity)"
            )
        }
        var lambda = AnalyzedOperator(
            name: "LAMBDA", kind: .helper,
            parameters: parameters.map {
                AnalyzedParameter(label: nil, name: $0, type: .int, line: line)
            },
            returnType: .int, expression: body, line: line
        )
        let captured = capturedBindings(
            forBody: body, excludingIDs: parameters.map { NameInterner.id(for: $0) },
            environment: environment, operators: operators)
        lambda.capturedOperators = captured.operators
        lambda.capturedEnvironment = captured.environment
        return lambda
    case .identifier(let name):
        guard var referenced = operators[name] else {
            throw TLAError.evaluation(
                message: "'\(name)' is not an operator that can be passed"
            )
        }
        guard referenced.parameters.count == arity else {
            throw TLAError.evaluation(
                message: "'\(name)' takes \(referenced.parameters.count) "
                    + "argument(s), the operator parameter takes \(arity)"
            )
        }
        // Merge over any captures the operator already carries
        // (it was itself passed as an argument earlier): the
        // bindings in scope here are the ones its body was
        // written against when it is a LET definition.
        for captured in capturedOperators(
            forBody: referenced.expression,
            excludingIDs: referenced.parameters.map(\.nameID)
                + [argument.nameID],
            operators: operators
        ) {
            if let index = referenced.capturedOperators
                .firstIndex(where: { $0.id == captured.id }) {
                referenced.capturedOperators[index] = captured
            } else {
                referenced.capturedOperators.append(captured)
            }
        }
        return referenced
    default:
        throw TLAError.evaluation(
            message: "an operator argument must be a LAMBDA or an operator name"
        )
    }
}

/// The elements of a sequence value: an array, or a function whose
/// domain is exactly 1..n (a sequence is such a function in TLA+).
func sequenceElements(of value: borrowing Value) -> [Value]? {
    switch value {
    case .array(let elements):
        return elements
    case .dictionary(let entries):
        var elements: [Value] = []
        for position in 1...max(entries.count, 1) {
            guard let entry = entries.first(where: {
                valuesEqual($0.key, .int(position))
            }) else {
                return entries.isEmpty ? [] : nil
            }
            elements.append(entry.value)
        }
        return elements.count == entries.count ? elements : nil
    default:
        return nil
    }
}

/// Whether a set expression denotes a set too large to enumerate:
/// Nat / Int / STRING, Seq(S) for non-empty S, SUBSET S and function
/// or record sets over such. Decided syntactically, as TLC decides
/// membership in them without enumeration.
func isInfiniteSetExpression(
    _ expression: borrowing Expr,
    environment: inout Environment,
    operators: inout OperatorTable
) -> Bool {
    switch expression.kind {
    case .identifier:
        return unboundInfiniteSetName(
            expression, environment: environment,
            operators: operators) != nil
    case .functionCall(let name, let arguments) where name == "Seq":
        guard arguments.count == 1,
              !operators.contains(id: expression.nameID) else { return false }
        if isInfiniteSetExpression(
            arguments[0].value, environment: &environment, operators: &operators
        ) {
            return true
        }
        // Seq({}) is {<<>>}; Seq of anything non-empty is infinite.
        if case .setLiteral(let elements) = arguments[0].value.kind {
            return !elements.isEmpty
        }
        return true
    case .unary(.subset, let inner):
        return isInfiniteSetExpression(
            inner, environment: &environment, operators: &operators
        )
    case .functionSet(let domain, let codomain):
        return isInfiniteSetExpression(
            domain, environment: &environment, operators: &operators
        ) || isInfiniteSetExpression(
            codomain, environment: &environment, operators: &operators
        )
    case .recordSet(let fields):
        return fields.contains {
            isInfiniteSetExpression(
                $0.domain, environment: &environment, operators: &operators
            )
        }
    default:
        return false
    }
}

/// Inclusion between two infinite set expressions, for the simple
/// named cases (Nat \subseteq Int and friends). Anything else is
/// reported as not included rather than guessed; the corpus cases
/// that need more will say so.
func infiniteSubset(_ left: Expr, _ right: Expr) -> Bool {
    guard case .identifier(let leftName) = left.kind,
          case .identifier(let rightName) = right.kind else {
        return false
    }
    if leftName == rightName { return true }
    return leftName == "Nat" && rightName == "Int"
}

/// Whether substituting `arguments` into `body` could let a
/// binder in the body capture a free name of an argument.
/// Conservative: every identifier mentioned in an argument
/// counts as free, and every binder name in the body counts
/// as capturing.
private func substitutionCaptures(
    body: Expr, arguments: [Expr]
) -> Bool {
    var argumentNames: Set<String> = []
    for argument in arguments {
        var calls: Set<String> = []
        var identifiers: Set<String> = []
        collectNames(
            in: argument, calls: &calls, identifiers: &identifiers)
        argumentNames.formUnion(identifiers)
    }
    if argumentNames.isEmpty { return false }
    func binderNames(of expression: Expr) -> Set<String> {
        var names: Set<String> = []
        switch expression.kind {
        case .quantified(_, let binders, _),
             .setBuilder(_, let binders, _),
             .functionConstructor(let binders, _):
            names.formUnion(binders.flatMap(\.boundNames))
        case .choose(let binder, _):
            names.formUnion(binder.boundNames)
        case .letIn(let bindings, _):
            for binding in bindings {
                names.insert(binding.name)
                names.formUnion(binding.parameters)
            }
        case .lambda(let parameters, _):
            names.formUnion(parameters)
        default:
            break
        }
        for child in expressionChildren(of: expression) {
            names.formUnion(binderNames(of: child))
        }
        return names
    }
    return !argumentNames.isDisjoint(with: binderNames(of: body))
}

/// Membership of a value in a set expression, deciding infinite and
/// structured sets without enumerating them.
/// Owned-environment convenience for non-hot callers
/// (predicate solver, lowering): copies into mutable locals
/// and forwards to the trail-based membership test.
func isMember(
    _ element: Value,
    ofSetExpression setExpression: Expr,
    environment: Environment,
    operators: OperatorTable,
    depth: Int,
    variables: [String] = []
) throws(TLAError) -> Bool {
    var environment = environment
    var operators = operators
    return try isMember(
        element, ofSetExpression: setExpression,
        environment: &environment, operators: &operators,
        depth: depth, variables: variables)
}

func isMember(
    _ element: Value,
    ofSetExpression setExpression: Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String] = []
) throws(TLAError) -> Bool {
    if let name = unboundInfiniteSetName(
        setExpression, environment: environment,
        operators: operators) {
        switch element {
        case .int(let value) where name == "Nat":
            return value >= 0
        case .int where name == "Int":
            return true
        case .string where name == "STRING":
            return true
        case .modelValue(let modelName)
            where !isTypedModelValue(modelName):
            return false
        default:
            throw TLAError.evaluation(
                message: "Attempted to check if the value \(element) "
                    + "is an element of \(name)"
            )
        }
    }
    if case .functionCall(let name, let arguments) = setExpression.kind,
       name == "Seq", arguments.count == 1,
       !operators.contains(id: setExpression.nameID) {
        switch element {
        case .string:
            throw TLAError.evaluation(
                message: "a string is not a member of Seq(S) in TLC"
            )
        default:
            break
        }
        guard let sequence = sequenceElements(of: element) else {
            switch element {
            case .modelValue(let name)
                where !isTypedModelValue(name):
                return false
            default:
                break
            }
            throw TLAError.evaluation(
                message: "Attempted to check if non-sequence "
                    + "\(element) is an element of Seq")
        }
        if sequence.isEmpty {
            // <<>> is a member without evaluating the range.
            return true
        }
        // A range bound in the environment (a constant such as
        // Items) is decided once for every element instead of
        // re-deciding `item \in Items` from the expression per
        // element, which was the queue benchmark's TypeOK cost.
        // Other range shapes keep the per-element path, whose
        // source-order search decides failure shapes (a set
        // literal of typed model values, a builder range).
        if case .identifier = arguments[0].value.kind,
           let range = environment.value(
               forID: arguments[0].value.nameID),
           !isRuntimeMarker(range) {
            for item in sequence {
                if try !valueMembership(item, in: range) {
                    return false
                }
            }
            return true
        }
        for item in sequence {
            if try !isMember(
                item, ofSetExpression: arguments[0].value,
                environment: &environment, operators: &operators, depth: depth, variables: variables
            ) {
                return false
            }
        }
        return true
    }
    if case .binary(.range, let lowExpression, let highExpression)
        = setExpression.kind {
        // Membership in a range decides from its
        // bounds: materialising the interval set
        // (GameOfLife's constructor domain
        // `(0..N+1) \X (0..N+1)`, checked per
        // neighbour point) allocated and
        // canonicalised it per probe (slice 142).
        // The failure shapes match the materialised
        // search: an empty range contains nothing
        // and compares nothing, and an incomparable
        // probe fails against the first element.
        let lowValue = try evaluate(
            lowExpression, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables)
        let highValue = try evaluate(
            highExpression, environment: &environment,
            operators: &operators, depth: depth,
            variables: variables)
        guard case .int(let low) = lowValue,
              case .int(let high) = highValue
        else {
            throw TLAError.evaluation(
                message: "'..' requires Int operands")
        }
        guard low <= high else { return false }
        var probe = copy element
        while case .optional(let wrapped) = probe {
            guard let wrapped else { return false }
            probe = wrapped
        }
        if case .int(let value) = probe {
            return value >= low && value <= high
        }
        try checkComparable(.int(low), element)
        return false
    }
    if case .binary(.product, _, _) = setExpression.kind {
        func productParts(_ expression: Expr) -> [Expr] {
            if case .binary(.product, let left, let right) = expression.kind {
                return productParts(left) + [right]
            }
            return [expression]
        }
        let parts = productParts(setExpression)
        let components: [Value]
        switch element {
        case .array(let tuple):
            components = tuple
        case .dictionary(let entries):
            if let sequence = sequenceElements(of: element) {
                components = sequence
            } else if entries.allSatisfy({
                if case .string = $0.key { return true }
                return false
            }) {
                throw TLAError.evaluation(
                    message: "Attempted to check if non-tuple \(element) "
                        + "is in a set of tuples")
            } else {
                return false
            }
        case .modelValue(let name)
            where !isTypedModelValue(name):
            return false
        default:
            throw TLAError.evaluation(
                message: "Attempted to check if non-tuple \(element) "
                    + "is in a set of tuples")
        }
        guard components.count == parts.count else {
            return false
        }
        for (component, part) in zip(components, parts) {
            guard try isMember(
                component, ofSetExpression: part,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables
            ) else {
                return false
            }
        }
        return true
    }
    if case .setLiteral(let elementExpressions) = setExpression.kind {
        // TLC searches an unnormalized enumeration in source
        // order, so "a" \in {"a", 1} succeeds without ever
        // comparing "a" with 1.
        for elementExpression in elementExpressions {
            let candidate = try evaluate(
                elementExpression, environment: &environment,
                operators: &operators, depth: depth, variables: variables)
            try checkComparable(candidate, element)
            if valuesEqual(candidate, element) { return true }
        }
        return false
    }
    if case .unary(.unionSet, let inner) = setExpression.kind,
       case .setBuilder(let builderElement, let binders, let predicate)
           = inner.kind {
        // UNION {[1..n -> S] : n \in Nat} (the MCSeq shape):
        // membership tries each binder value's set
        // structurally instead of enumerating every member
        // set (all the function sets) first.
        let combinations = try binderCombinations(
            binders, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
        let saved = environment.savedValues(
            forIDs: binders.flatMap(\.boundNameIDs))
        defer { environment.restore(saved) }
        for binding in combinations {
            for entry in binding {
                environment.set(entry.value, forID: entry.id)
            }
            if let predicate {
                let value = try evaluate(
                    predicate, environment: &environment,
                    operators: &operators, depth: depth,
                    variables: variables)
                guard case .bool(let holds) = value else {
                    throw TLAError.evaluation(
                        message: "set-builder predicate did not "
                            + "evaluate to Bool")
                }
                guard holds else { continue }
            }
            if try isMember(
                element, ofSetExpression: builderElement,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables) {
                return true
            }
        }
        return false
    }
    if case .unary(.unionSet, let inner) = setExpression.kind {
        // UNION tries smaller member sets first, so a hit there
        // never reaches a larger set that would reject the probe.
        let outer = try evaluate(
            inner, environment: &environment, operators: &operators,
            depth: depth, variables: variables)
        let members = try setElements(of: outer, context: "UNION operand")
        func size(of value: Value) -> Int {
            switch value {
            case .set(let elements): return elements.count
            case .infiniteSet(.interval(let low, let high)):
                return high - low + 1
            case .infiniteSet: return Int.max
            default: return Int.max
            }
        }
        for member in members.sorted(by: { size(of: $0) < size(of: $1) }) {
            if try valueMembership(element, in: member) { return true }
        }
        return false
    }
    // A set defined by an operator (S == {x \in Nat : P}, or
    // H(k) == {y \in Nat : y > k}): membership substitutes into
    // the builder instead of enumerating it.
    var resolvedSet = copy setExpression
    var didResolve = false
    if case .identifier = setExpression.kind,
       environment.index(ofID: setExpression.nameID) == nil,
       let analyzedOperator = operators[setExpression.nameID],
       analyzedOperator.parameters.isEmpty {
        resolvedSet = analyzedOperator.expression
        didResolve = true
    } else if case .functionCall(_, let arguments)
        = setExpression.kind,
       let analyzedOperator = operators[setExpression.nameID],
       analyzedOperator.parameters.count == arguments.count,
       !substitutionCaptures(
           body: analyzedOperator.expression,
           arguments: arguments.map(\.value)) {
        // Substituting the arguments into the body is only
        // sound when no binder in the body captures a free
        // name of an argument: `<<2,3>> \in
        // SubSeqs(SubSeq(t, 1, i))` under a binder `i` would
        // otherwise read the set builder's `i`, not the
        // enclosing one. When it would capture, fall through
        // and evaluate the set expression normally.
        resolvedSet = substituting(
            analyzedOperator.expression,
            assignments: zip(analyzedOperator.parameters, arguments)
                .map { (name: $0.name, value: $1.value) })
        didResolve = true
    }
    if didResolve {
        return try isMember(
            element, ofSetExpression: resolvedSet,
            environment: &environment, operators: &operators,
            depth: depth, variables: variables)
    }
    if case .binary(.union, let left, let right)
        = setExpression.kind,
       mayNeedSetStreaming(setExpression, operators: operators),
       let estimate = setSizeEstimate(
           of: setExpression, environment: &environment,
           operators: &operators, depth: depth,
           variables: variables),
       estimate.materializationFails || estimate.size > 16 {
        // A union too large to materialise (a huge
        // function set unioned with a singleton), or
        // merely large (NanoBlockchain's SignedBlock
        // \cup {NoBlock}), decides membership per side
        // instead of enumerating. Smaller unions keep
        // the evaluate-once path below, whose canonical
        // order decides incomparable-element errors as
        // TLC does.
        // A side that rejects the element's shape
        // (99 against a record set) does not decide the
        // union: TLC's canonical search may hit the
        // other side first. Only if neither side
        // contains it does the rejection surface.
        var leftError: TLAError?
        do throws(TLAError) {
            if try isMember(
                element, ofSetExpression: left,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables) {
                return true
            }
        } catch {
            leftError = error
        }
        do throws(TLAError) {
            if try isMember(
                element, ofSetExpression: right,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables) {
                return true
            }
        } catch {
            if leftError == nil { throw error }
            throw leftError!
        }
        if let leftError { throw leftError }
        return false
    }
    if case .binary(let setOperator, let left, let right)
        = setExpression.kind,
       [.intersect, .setMinus].contains(setOperator) {
        // Membership short-circuits: a miss on the left of /\cap
        // never consults the right, as in TLC.
        let inLeft = try isMember(
            element, ofSetExpression: left, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
        switch setOperator {
        case .intersect:
            guard inLeft else { return false }
            return try isMember(
                element, ofSetExpression: right,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables)
        case .setMinus:
            guard inLeft else { return false }
            return try !isMember(
                element, ofSetExpression: right,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables)
        default:
            if inLeft { return true }
            return try isMember(
                element, ofSetExpression: right,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables)
        }
    }
    if case .setBuilder(let builderElement, let binders, let predicate)
        = setExpression.kind, let predicate {
        // {x \in S : P} and {<<a, b>> \in S : P}: membership binds
        // the element and checks the domain and predicate, without
        // enumerating S (which may be Nat \X Nat).
        let names = binders.flatMap(\.boundNames)
        let saved = environment.savedValues(
            forIDs: binders.flatMap(\.boundNameIDs))
        defer { environment.restore(saved) }
        // A tuple binder checks the domain first: <<1>> is in
        // Seq(Nat) but cannot destructure as <<a, b>>, which TLC
        // reports as an evaluation failure, not FALSE.
        if binders.count == 1, binders[0].tupleNames != nil {
            guard try isMember(
                element, ofSetExpression: binders[0].domain,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables
            ) else {
                return false
            }
            guard let components = sequenceElements(of: element),
                  components.count == names.count else {
                throw TLAError.evaluation(
                    message: "tuple binder cannot destructure "
                        + "\(element)")
            }
            for (id, component) in zip(
                binders.flatMap(\.boundNameIDs), components
            ) {
                environment.set(component, forID: id)
            }
            _ = builderElement
            guard case .bool(let holds) = try evaluate(
                predicate, environment: &environment, operators: &operators,
                depth: depth, variables: variables
            ) else {
                throw TLAError.evaluation(
                    message: "set-builder predicate did not evaluate to Bool"
                )
            }
            return holds
        }
        let components: [Value]
        if binders.count == 1, binders[0].tupleNames == nil {
            components = [copy element]
        } else {
            switch element {
            case .array(let tuple):
                components = tuple
            default:
                return false
            }
        }
        guard components.count == names.count else { return false }
        if binders.count == 1 {
            guard try isMember(
                element, ofSetExpression: binders[0].domain,
                environment: &environment, operators: &operators, depth: depth, variables: variables
            ) else {
                return false
            }
        } else {
            for (binder, component) in zip(binders, components) {
                guard try isMember(
                    component, ofSetExpression: binder.domain,
                    environment: &environment, operators: &operators,
                    depth: depth, variables: variables
                ) else {
                    return false
                }
            }
        }
        for (id, component) in zip(
            binders.flatMap(\.boundNameIDs), components
        ) {
            environment.set(component, forID: id)
        }
        _ = builderElement
        guard case .bool(let holds) = try evaluate(
            predicate, environment: &environment, operators: &operators, depth: depth, variables: variables
        ) else {
            throw TLAError.evaluation(
                message: "set-builder predicate did not evaluate to Bool"
            )
        }
        return holds
    }
    if let member = try structuredSetMembership(
        element: element, setExpression: setExpression,
        environment: &environment, operators: &operators, depth: depth, variables: variables
    ) {
        return member
    }
    // A set expression that evaluates to an infinite set value
    // (a variable holding Nat, a union/difference/product with an
    // infinite side) decides membership symbolically.
    switch setExpression.kind {
    case .identifier, .binary(.range, _, _), .binary(.union, _, _), .binary(.intersect, _, _),
         .binary(.setMinus, _, _), .binary(.product, _, _),
         .unary(.subset, _), .unary(.unionSet, _),
         .functionSet, .recordSet:
        let setValue = try evaluate(
            setExpression, environment: &environment,
            operators: &operators, depth: depth, variables: variables
        )
        if case .infiniteSet = setValue {
            return try valueMembership(element, in: setValue)
        }
    default:
        break
    }
    let setValue = try evaluate(
        setExpression, environment: &environment,
        operators: &operators, depth: depth, variables: variables
    )
    return try valueMembership(element, in: setValue)
}

/// TLC's ToString for the values this checker produces: integers and
/// booleans plainly, strings quoted, sequences as tuples, a function
/// on 1..n as a tuple, a singleton function as `(a :> b)`, a record
/// as `[a |-> 1]`, a set in canonical order. A set whose elements
/// TLC cannot order (mixed types) prints as the empty string, as in
/// TLC. Other functions print in constructor form over their domain.
func tlaToString(_ value: Value) -> String {
    switch value {
    case .int(let int):
        return String(int)
    case .bool(let bool):
        return bool ? "TRUE" : "FALSE"
    case .string(let string):
        var escaped = ""
        for character in string {
            if character == "\\" || character == "\"" {
                escaped.append("\\")
            }
            escaped.append(character)
        }
        return "\"\(escaped)\""
    case .enumeration(_, let caseName, let payloads):
        if payloads.isEmpty { return caseName }
        var fields = ["tag |-> \"\(caseName)\""]
        for (index, payload) in payloads.enumerated() {
            fields.append(
                "\(payload.label ?? "arg\(index + 1)") |-> "
                    + tlaToString(payload.value))
        }
        return "[" + fields.joined(separator: ", ") + "]"
    case .modelValue(let name):
        return name
    case .infiniteSet(let set):
        switch set {
        case .seq(let range):
            return "Seq(\(tlaToString(range)))"
        case .subset(let base):
            return "SUBSET \(tlaToString(base))"
        case .functionSet(let domain, let codomain):
            return "[\(tlaToString(domain)) -> \(tlaToString(codomain))]"
        case .recordSet(let fields):
            let body = fields.map { entry in
                if case .string(let field) = entry.key {
                    return "\(field): \(tlaToString(entry.value))"
                }
                return tlaToString(entry.value)
            }.joined(separator: ", ")
            return "[\(body)]"
        case .product(let parts):
            return parts.map(tlaToString).joined(separator: " \\X ")
        case .union(let parts):
            return parts.map(tlaToString).joined(separator: " \\cup ")
        case .intersection(let parts):
            return parts.map(tlaToString).joined(separator: " \\cap ")
        case .difference(let left, let right):
            return "\(tlaToString(left)) \\ \(tlaToString(right))"
        case .interval(let low, let high):
            return "\(low)..\(high)"
        case .nat, .int, .string, .any:
            return set.description
        }
    case .optional(let wrapped):
        return wrapped.map(tlaToString) ?? "Null"
    case .array(let elements):
        return "<<" + elements.map(tlaToString).joined(separator: ", ") + ">>"
    case .set(let elements):
        let kinds = Set(elements.map { element -> String in
            switch element {
            case .int: return "int"
            case .bool: return "bool"
            case .string: return "string"
            case .array: return "tuple"
            case .dictionary: return "function"
            case .set: return "set"
            case .enumeration: return "enum"
            case .modelValue: return "model"
            case .optional: return "optional"
            case .infiniteSet: return "infinite"
            }
        })
        guard kinds.count <= 1 else { return "" }
        return "{" + elements.map(tlaToString).joined(separator: ", ") + "}"
    case .dictionary(let entries):
        if let sequence = sequenceElements(of: value), !entries.isEmpty {
            return tlaToString(.array(sequence))
        }
        if entries.count == 1, let entry = entries.first,
           !isRecordKey(entry.key) {
            return "(\(tlaToString(entry.key)) :> \(tlaToString(entry.value)))"
        }
        if entries.allSatisfy({ isRecordKey($0.key) }) {
            let body = entries.map { entry in
                if case .string(let field) = entry.key {
                    return "\(field) |-> \(tlaToString(entry.value))"
                }
                return ""
            }.joined(separator: ", ")
            return "[\(body)]"
        }
        let domain = entries.map { tlaToString($0.key) }
            .joined(separator: ", ")
        let body = entries.map { entry in
            "[\(tlaToString(entry.key)) |-> \(tlaToString(entry.value))]"
        }.joined(separator: " @@ ")
        _ = domain
        return body
    }
}

private func isRecordKey(_ value: Value) -> Bool {
    if case .string = value { return true }
    return false
}


/// The cardinality of a structured set expression, computed from
/// its parts: a record set with an empty field is empty even when
/// another field is Nat, and [{1, 2} -> {3, 4, 5}] has 9 elements
/// without enumerating the functions. Nil when the caller should
/// enumerate the set value instead; throws for a set TLC would call
/// infinite or not a set.
/// TLC's IsFiniteSet: a function/record/tuple value is finite;
/// Seq({}) is finite (but not enumerable); an intersection or
/// difference of two infinite sets cannot be decided and fails,
/// as in TLC.
func isFiniteSetValue(_ value: Value) throws(TLAError) -> Bool {
    switch value {
    case .array, .dictionary:
        return true
    case .set(let elements):
        try validateComparableElements(elements)
        return true
    case .infiniteSet(let infinite):
        switch infinite {
        case .interval:
            return true
        case .nat, .int, .string, .any:
            return false
        case .seq(let range):
            return range == .set([])
        case .subset(let base):
            return try isFiniteSetValue(base)
        case .functionSet(let domain, let codomain):
            if domain == .set([]) { return true }
            if codomain == .set([]) { return true }
            // One possible value: exactly one function, however
            // large the domain.
            if case .set(let values) = codomain, values.count == 1 {
                return true
            }
            if try !isFiniteSetValue(domain) { return false }
            return try isFiniteSetValue(codomain)
        case .recordSet(let fields):
            for field in fields {
                if field.value == .set([]) { return true }
            }
            for field in fields {
                if try !isFiniteSetValue(field.value) { return false }
            }
            return true
        case .product(let parts):
            for part in parts where part == .set([]) { return true }
            for part in parts {
                if try !isFiniteSetValue(part) { return false }
            }
            return true
        case .union(let parts):
            for part in parts {
                if try !isFiniteSetValue(part) { return false }
            }
            return true
        case .intersection(let parts):
            for part in parts {
                if try isFiniteSetValue(part) { return true }
            }
            throw TLAError.evaluation(
                message: "IsFiniteSet of an intersection of "
                    + "infinite sets cannot be decided")
        case .difference(let left, let right):
            if try isFiniteSetValue(left) { return true }
            if try isFiniteSetValue(right) { return false }
            throw TLAError.evaluation(
                message: "IsFiniteSet of a difference of "
                    + "infinite sets cannot be decided")
        }
    default:
        throw TLAError.evaluation(
            message: "IsFiniteSet operand is not a set: \(value)")
    }
}

func cardinalityOfSetExpression(
    _ expression: borrowing Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String] = []
) throws(TLAError) -> Int? {
    func count(of inner: Expr) throws(TLAError) -> Int {
        if let structured = try cardinalityOfSetExpression(
            inner, environment: &environment, operators: &operators,
            depth: depth, variables: variables
        ) {
            return structured
        }
        return try setElements(
            of: evaluate(
                inner, environment: &environment, operators: &operators,
                depth: depth, variables: variables
            ),
            context: "Cardinality operand"
        ).count
    }
    switch expression.kind {
    case .binary(.range, let low, let high):
        guard case .int(let lowValue) = try evaluate(
                low, environment: &environment, operators: &operators,
                depth: depth, variables: variables),
              case .int(let highValue) = try evaluate(
                high, environment: &environment, operators: &operators,
                depth: depth, variables: variables) else {
            return nil
        }
        let size = highValue - lowValue + 1
        guard size <= Int(Int32.max) else {
            throw TLAError.evaluation(
                message: "Overflow when computing the number of elements")
        }
        return max(0, size)
    case .binary(.product, let left, let right):
        var product = try count(of: left)
        if product == 0 { return 0 }
        product *= try count(of: right)
        guard product <= Int(Int32.max) else {
            throw TLAError.evaluation(
                message: "Overflow when computing the number of elements")
        }
        return product
    case .recordSet(let fields):
        var product = 1
        for field in fields {
            if isInfiniteSetExpression(
                field.domain, environment: &environment, operators: &operators
            ) {
                // An empty field elsewhere still makes the product
                // zero; check the finite fields first.
                continue
            }
            product *= try count(of: field.domain)
            if product == 0 { return 0 }
            guard product <= Int(Int32.max) else {
                throw TLAError.evaluation(
                    message: "Overflow when computing the number of elements")
            }
        }
        for field in fields where isInfiniteSetExpression(
            field.domain, environment: &environment, operators: &operators
        ) {
            throw TLAError.evaluation(
                message: "Cardinality of an infinite record set"
            )
        }
        return product
    case .functionSet(let domain, let codomain):
        let domainCount = isInfiniteSetExpression(
            domain, environment: &environment, operators: &operators
        ) ? nil : try count(of: domain)
        if domainCount == 0 { return 1 }
        // [Nat -> {}] is empty: an empty codomain decides before
        // the infinite domain is rejected.
        if !isInfiniteSetExpression(
            codomain, environment: &environment, operators: &operators
        ), try count(of: codomain) == 0 {
            return 0
        }
        guard let domainCount else {
            throw TLAError.evaluation(
                message: "Cardinality of an infinite function set"
            )
        }
        if isInfiniteSetExpression(
            codomain, environment: &environment, operators: &operators
        ) {
            throw TLAError.evaluation(
                message: "Cardinality of an infinite function set"
            )
        }
        let codomainCount = try count(of: codomain)
        var result = 1
        for _ in 0..<domainCount {
            let multiplied = result.multipliedReportingOverflow(
                by: codomainCount
            )
            guard !multiplied.overflow,
                  multiplied.partialValue <= Int(Int32.max) else {
                throw TLAError.evaluation(
                    message: "Overflow when computing the number of elements"
                )
            }
            result = multiplied.partialValue
        }
        return result
    case .unary(.subset, let inner):
        if isInfiniteSetExpression(
            inner, environment: &environment, operators: &operators
        ) {
            throw TLAError.evaluation(
                message: "Cardinality of SUBSET of an infinite set"
            )
        }
        let innerCount = try count(of: inner)
        guard innerCount < 31 else {
            throw TLAError.evaluation(
                message: "Overflow when computing the number of elements"
            )
        }
        return 1 << innerCount
    case .identifier(let name)
        where unboundInfiniteSetName(
            expression, environment: environment,
            operators: operators) != nil:
        throw TLAError.evaluation(
            message: "Cardinality of the infinite set \(name)"
        )
    case .functionCall(let name, _) where name == "Seq":
        // Even Seq({}) is not enumerable in TLC.
        throw TLAError.evaluation(
            message: "Cardinality of a Seq set is not enumerable"
        )
    default:
        return nil
    }
}

/// Whether a record-selection base is a lazy function form
/// (constructor, EXCEPT over one, or an operator defined as
/// one), throwing when converting it to a record would have to
/// enumerate an infinite domain, as TLC's toFcnRcd does.
func forcesRecordConversion(
    _ base: Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Bool {
    switch base.kind {
    case .functionConstructor(let binders, _):
        for binder in binders {
            let domain = try evaluate(
                binder.domain, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
            if case .infiniteSet = domain {
                throw TLAError.evaluation(
                    message: "Attempted to convert a function with "
                        + "an infinite domain to a record")
            }
        }
        return true
    case .except(let exceptBase, _):
        return try forcesRecordConversion(
            exceptBase, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
    case .identifier:
        if environment.index(ofID: base.nameID) == nil,
           let box = operators.box(id: base.nameID),
           box.parameterCount == 0 {
            return try forcesRecordConversion(
                box.expression, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
        }
        return false
    default:
        return false
    }
}

/// The canonical first element of a finite set expression,
/// constructed without enumerating the set when its shape
/// allows: RandomElement([1..5 -> 1..100]) picks the constant
/// smallest function in TLC's enumerator without materialising
/// 100^5 functions. Nil means the set is empty.
func firstElement(
    ofSetExpression expression: Expr,
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value? {
    switch expression.kind {
    case .functionSet(let domain, let codomain):
        let domainValue = try evaluate(
            domain, environment: &environment, operators: &operators,
            depth: depth, variables: variables)
        let domainElements = try setElements(
            of: domainValue, context: "function-set domain")
        if domainElements.isEmpty { return .dictionary([]) }
        guard let first = try firstElement(
            ofSetExpression: codomain, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
        else { return nil }
        return .dictionary(domainElements.map {
            DictionaryEntry(key: $0, value: first)
        })
    case .recordSet(let fields):
        var entries: [DictionaryEntry] = []
        for field in fields {
            guard let first = try firstElement(
                ofSetExpression: field.domain,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables)
            else { return nil }
            entries.append(DictionaryEntry(
                key: .string(field.name), value: first))
        }
        return .dictionary(entries)
    case .unary(.subset, _):
        return .set([])
    case .binary(.product, let left, let right):
        guard let firstLeft = try firstElement(
            ofSetExpression: left, environment: &environment,
            operators: &operators, depth: depth, variables: variables),
            let firstRight = try firstElement(
                ofSetExpression: right, environment: &environment,
                operators: &operators, depth: depth,
                variables: variables)
        else { return nil }
        if case .array(let components) = firstLeft {
            return .array(components + [firstRight])
        }
        return .array([firstLeft, firstRight])
    case .binary(.union, let left, let right):
        let firstLeft = try firstElement(
            ofSetExpression: left, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
        let firstRight = try firstElement(
            ofSetExpression: right, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
        switch (firstLeft, firstRight) {
        case (nil, let right): return right
        case (let left, nil): return left
        case (let left?, let right?):
            return setElementSortKey(left) <= setElementSortKey(right)
                ? left : right
        }
    case .binary(.range, let low, let high):
        let lowValue = try evaluate(
            low, environment: &environment, operators: &operators,
            depth: depth, variables: variables)
        let highValue = try evaluate(
            high, environment: &environment, operators: &operators,
            depth: depth, variables: variables)
        guard case .int(let lowInt) = lowValue,
              case .int(let highInt) = highValue else {
            throw TLAError.evaluation(
                message: "interval bounds should be integers")
        }
        return lowInt <= highInt ? .int(lowInt) : nil
    case .identifier:
        if environment.index(ofID: expression.nameID) == nil,
           let analyzedOperator = operators[expression.nameID],
           analyzedOperator.parameters.isEmpty {
            return try firstElement(
                ofSetExpression: analyzedOperator.expression,
                environment: &environment, operators: &operators,
                depth: depth, variables: variables)
        }
        fallthrough
    default:
        if isInfiniteSetExpression(
            expression, environment: &environment,
            operators: &operators) {
            throw TLAError.evaluation(
                message: "Cannot convert value: unsupported value "
                    + "type (an infinite set) in RandomElement")
        }
        let value = try evaluate(
            expression, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
        let elements = try setElements(
            of: value, context: "RandomElement set operand")
        return canonicalSetElements(elements).first
    }
}

/// Interned ids of the sequence builtins, minted once: an
/// `Expr` for `Append(...)` carries the same id from
/// construction, so dispatch is an integer comparison.
private enum SequenceBuiltinID {
    static let len = NameInterner.id(for: "Len")
    static let head = NameInterner.id(for: "Head")
    static let tail = NameInterner.id(for: "Tail")
    static let append = NameInterner.id(for: "Append")
}

/// `Len` / `Head` / `Tail` / `Append` without the general
/// builtin path's name split and argument-array map. Returns
/// nil when the call is not one of these at the right arity,
/// leaving the general path (and its error messages) in
/// charge. Evaluation order and failure messages match
/// `evaluateBuiltin` exactly; `Tail` there evaluates its
/// argument twice (the string check, then the sequence), so
/// the fast path takes it only for a side-effect-free
/// argument (an identifier or a literal, the queue shape).
private func evaluateSequenceBuiltin(
    nameID: Int,
    arguments: [CallArgument],
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String]
) throws(TLAError) -> Value? {
    switch nameID {
    case SequenceBuiltinID.len where arguments.count == 1:
        let argument = try evaluate(
            arguments[0].value, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
        if case .string(let string) = argument {
            return .int(string.count)
        }
        guard let elements = sequenceElements(of: argument) else {
            throw TLAError.evaluation(
                message: "The argument of Len should be a sequence, "
                    + "but instead it is:\n" + tlaToString(argument))
        }
        return .int(elements.count)
    case SequenceBuiltinID.head where arguments.count == 1:
        let argument = try evaluate(
            arguments[0].value, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
        guard let elements = sequenceElements(of: argument) else {
            throw TLAError.evaluation(
                message: "Head of an empty or non-sequence value")
        }
        guard let first = elements.first else {
            throw TLAError.evaluation(
                message: "Attempted to apply Head to the empty sequence.")
        }
        return first
    case SequenceBuiltinID.tail where arguments.count == 1:
        switch arguments[0].value.kind {
        case .identifier, .literal:
            break
        default:
            return nil
        }
        let argument = try evaluate(
            arguments[0].value, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
        if case .string(let string) = argument {
            guard !string.isEmpty else {
                throw TLAError.evaluation(
                    message: "Tail of an empty or non-sequence value")
            }
            return .string(String(string.dropFirst()))
        }
        guard let elements = sequenceElements(of: argument),
              !elements.isEmpty else {
            throw TLAError.evaluation(
                message: "Tail of an empty or non-sequence value")
        }
        return .array(Array(elements.dropFirst()))
    case SequenceBuiltinID.append where arguments.count == 2:
        let base = try evaluate(
            arguments[0].value, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
        guard let elements = sequenceElements(of: base) else {
            throw TLAError.evaluation(
                message: "Append to a non-sequence value")
        }
        let element = try evaluate(
            arguments[1].value, environment: &environment,
            operators: &operators, depth: depth, variables: variables)
        return .array(elements + [element])
    default:
        return nil
    }
}

/// Standard-module operators the TLA+ frontend recognises:
/// Sequences (`Len`, `Head`, `Tail`, `Append`, `SubSeq`, `SelectSeq`
/// is higher-order and unsupported), FiniteSets (`Cardinality`,
/// `IsFiniteSet`), TLC (`PrintT` is a no-op returning TRUE, as in
/// TLC; `Assert` fails the check when its condition is false).
/// One-entry memo for CausalOrder: a trace model's
/// TraceLog is re-evaluated for every VIEW and Next
/// reference, over the same log and clock each time.
/// Keyed by the log value and the clock operator's
/// captured environment, so a clock that reads changing
/// state cannot hit a stale entry.
private enum CausalOrderCache {
    private final class Table: @unchecked Sendable {
        let lock = CoreLock()
        var log: [Value]?
        var captured: [CapturedValue] = []
        var body: Expr?
        var result: Value?
    }

    private static let table = Table()

    static func result(
        log: [Value], clock: AnalyzedOperator
    ) -> Value? {
        table.lock.lock()
        defer { table.lock.unlock() }
        guard table.log == log, table.body == clock.expression,
              table.captured == clock.capturedEnvironment else {
            return nil
        }
        return table.result
    }

    static func store(
        _ result: Value, log: [Value], clock: AnalyzedOperator
    ) {
        table.lock.lock()
        defer { table.lock.unlock() }
        table.log = log
        table.captured = clock.capturedEnvironment
        table.body = clock.expression
        table.result = result
    }
}

/// The IOEnv record, built once per process.
private enum IOEnvCache {
    private final class Table: @unchecked Sendable {
        let lock = CoreLock()
        var record: Value?
    }

    private static let table = Table()

    static func record() -> Value {
        table.lock.lock()
        defer { table.lock.unlock() }
        if let record = table.record { return record }
        let record = Value.dictionary(
            processEnvironment()
                .sorted { $0.key < $1.key }
                .map {
                    DictionaryEntry(
                        key: .string($0.key),
                        value: .string($0.value))
                })
        table.record = record
        return record
    }
}

func ioEnvRecord() -> Value {
    IOEnvCache.record()
}

/// Memo for JsonDeserialize / ndJsonDeserialize: a trace
/// model's TraceLog definition re-reads and re-parses the
/// whole trace file on every action-constraint evaluation
/// (EWD998ChanTrace: 654 lines, once per generated
/// successor). Keyed by path, validated by the file's
/// size+mtime stamp when stat works (so the common case
/// does not even re-read the file) and by its exact text
/// otherwise, so an edited file is re-parsed; bounded to
/// a few files.
private enum DeserializeCache {
    private final class Table: @unchecked Sendable {
        let lock = CoreLock()
        var entries: [
            String: (stamp: FileStamp?, text: String, value: Value)
        ] = [:]
    }

    private static let table = Table()

    static func value(path: String, stamp: FileStamp?) -> Value? {
        guard let stamp else { return nil }
        table.lock.lock()
        defer { table.lock.unlock() }
        guard let entry = table.entries[path],
              entry.stamp == stamp else { return nil }
        return entry.value
    }

    static func value(path: String, text: String) -> Value? {
        table.lock.lock()
        defer { table.lock.unlock() }
        guard let entry = table.entries[path],
              entry.text == text else { return nil }
        return entry.value
    }

    static func store(
        path: String, stamp: FileStamp?, text: String, value: Value
    ) {
        table.lock.lock()
        defer { table.lock.unlock() }
        if table.entries.count >= 8, table.entries[path] == nil {
            table.entries.removeAll()
        }
        table.entries[path] = (stamp, text, value)
    }
}

private func evaluateBuiltin(
    name: String,
    arguments: [Expr],
    environment: inout Environment,
    operators: inout OperatorTable,
    depth: Int,
    variables: borrowing [String] = []
) throws(TLAError) -> Value {
    func argument(_ index: Int) throws(TLAError) -> Value {
        guard arguments.indices.contains(index) else {
            throw TLAError.evaluation(
                message: "'\(name)' takes \(arguments.count) argument(s) here"
            )
        }
        return try evaluate(
            arguments[index], environment: &environment,
            operators: &operators, depth: depth, variables: variables
        )
    }
    /// An argument that must not denote an infinite set (Nat, Seq(S),
    /// ...): Json conversion and Randomization fail on those in TLC
    /// rather than enumerating them.
    func finiteArgument(_ index: Int, name: String) throws(TLAError) -> Value {
        guard arguments.indices.contains(index) else {
            throw TLAError.evaluation(
                message: "'\(name)' takes \(arguments.count) argument(s) here"
            )
        }
        if isInfiniteSetExpression(
            arguments[index], environment: &environment, operators: &operators
        ) {
            throw TLAError.evaluation(
                message: "Cannot convert value: unsupported value type "
                    + "(an infinite set) in \(name)"
            )
        }
        return try argument(index)
    }
    func finiteSetArgument(_ index: Int, name: String) throws(TLAError) -> [Value] {
        try setElements(
            of: finiteArgument(index, name: name),
            context: "\(name) set operand"
        )
    }
    switch name {
    case "+", "-", "*", "\\div", "%", "^", "..":
        // A named INSTANCE's arithmetic operator applied as a
        // function: N!+(1, 2).
        let binaryOperator: BinaryOperator = switch name {
        case "+": .add
        case "-": .subtract
        case "*": .multiply
        case "\\div": .tlaDivide
        case "%": .tlaRemainder
        case "^": .power
        default: .range
        }
        guard arguments.count == 2 else {
            throw TLAError.evaluation(
                message: "'\(name)' takes 2 arguments")
        }
        return try evaluate(
            Expr(.binary(binaryOperator, arguments[0], arguments[1]),
                 line: 0),
            environment: &environment, operators: &operators,
            depth: depth, variables: variables)
    case "Seq":
        guard arguments.count == 1 else {
            throw TLAError.evaluation(message: "'Seq' takes 1 argument")
        }
        let range = try argument(0)
        if range == .set([]) {
            // Seq({}) is {<<>>} but TLC cannot enumerate it
            // (Cardinality fails); keep it symbolic.
            return .infiniteSet(.seq(range))
        }
        guard case .set = range else {
            if case .infiniteSet = range {
                return .infiniteSet(.seq(range))
            }
            throw TLAError.evaluation(
                message: "Seq of a non-set value \(range)"
            )
        }
        return .infiniteSet(.seq(range))
    case "Len":
        let lenArgument = try argument(0)
        if case .string(let string) = lenArgument {
            return .int(string.count)
        }
        guard let elements = sequenceElements(of: lenArgument) else {
            throw TLAError.evaluation(
                message: "The argument of Len should be a sequence, "
                    + "but instead it is:\n" + tlaToString(lenArgument))
        }
        return .int(elements.count)
    case "Head":
        // TLC has no Head for strings (unlike Len/Tail/SubSeq).
        let headArgument = try argument(0)
        guard let elements = sequenceElements(of: headArgument) else {
            throw TLAError.evaluation(
                message: "Head of an empty or non-sequence value")
        }
        guard let first = elements.first else {
            throw TLAError.evaluation(
                message: "Attempted to apply Head to the empty sequence.")
        }
        return first
    case "Tail":
        if case .string(let string) = try argument(0) {
            guard !string.isEmpty else {
                throw TLAError.evaluation(
                    message: "Tail of an empty or non-sequence value")
            }
            return .string(String(string.dropFirst()))
        }
        guard let elements = sequenceElements(of: try argument(0)),
              !elements.isEmpty else {
            throw TLAError.evaluation(message: "Tail of an empty or non-sequence value")
        }
        return .array(Array(elements.dropFirst()))
    case "Append":
        guard let elements = sequenceElements(of: try argument(0)) else {
            throw TLAError.evaluation(message: "Append to a non-sequence value")
        }
        return .array(elements + [try argument(1)])
    case "SubSeq":
        let sequence = try argument(0)
        guard case .int(let from) = try argument(1),
              case .int(let to) = try argument(2) else {
            throw TLAError.evaluation(message: "SubSeq requires a sequence and two integers")
        }
        // TLC's SubSeq: an empty range (from > to) is the empty
        // sequence wherever it sits; a non-empty range must lie
        // inside the sequence (no clamping).
        if case .string(let string) = sequence {
            let characters = Array(string)
            if from > to { return .string("") }
            guard from >= 1, to <= characters.count else {
                throw TLAError.evaluation(
                    message: "SubSeq(\"\(string)\", \(from), \(to)) "
                        + "is out of range")
            }
            return .string(String(characters[(from - 1)..<to]))
        }
        guard let elements = sequenceElements(of: sequence) else {
            throw TLAError.evaluation(message: "SubSeq requires a sequence and two integers")
        }
        if from > to { return .array([]) }
        guard from >= 1, to <= elements.count else {
            throw TLAError.evaluation(
                message: "SubSeq start \(from) is past the end of a "
                    + "sequence of length \(elements.count)")
        }
        return .array(Array(elements[(from - 1)..<to]))
    case "Cardinality":
        guard arguments.count == 1 else {
            throw TLAError.evaluation(message: "'Cardinality' takes 1 argument")
        }
        if let count = try cardinalityOfSetExpression(
            arguments[0], environment: &environment,
            operators: &operators, depth: depth, variables: variables
        ) {
            return .int(count)
        }
        let cardinalityValue = try argument(0)
        if case .infiniteSet(.interval(let low, let high)) = cardinalityValue {
            let size = high - low + 1
            guard size <= Int(Int32.max) else {
                throw TLAError.evaluation(
                    message: "Overflow when computing the number of elements")
            }
            return .int(size)
        }
        if case .infiniteSet = cardinalityValue {
            throw TLAError.evaluation(
                message: "Attempted to compute cardinality of the value "
                    + "\(cardinalityValue)"
            )
        }
        let elements = try setElements(
            of: cardinalityValue, context: "Cardinality operand")
        try validateComparableElements(elements)
        return .int(elements.count)
    case "TLCEval":
        // TLCEval forces TLC's lazy value into an enumerated one.
        // Our evaluator already materialises finite values, and
        // infinite ones (Nat) stay symbolic, so this is the
        // identity on values; evaluating the argument is the
        // observable part.
        return try argument(0)
    case "SubBag":
        return subBags(of: try argument(0))
    case "IsFiniteSet":
        guard arguments.count == 1 else {
            throw TLAError.evaluation(message: "'IsFiniteSet' takes 1 argument")
        }
        let value = try argument(0)
        return .bool(try isFiniteSetValue(value))
    case "SelectSeq":
        guard arguments.count == 2,
              let sequence = sequenceElements(of: try argument(0)) else {
            throw TLAError.evaluation(
                message: "SelectSeq requires a sequence and a predicate"
            )
        }
        let predicate = try operatorArgument(
            arguments[1], arity: 1, environment: environment,
            operators: &operators, line: 0
        )
        var selected: [Value] = []
        for element in sequence {
            guard case .bool(let holds) = try applyOperatorArgument(
                predicate, arguments: [element],
                environment: &environment, operators: &operators,
                depth: depth + 1, variables: variables
            ) else {
                throw TLAError.evaluation(
                    message: "SelectSeq predicate did not evaluate to Bool"
                )
            }
            if holds { selected.append(element) }
        }
        return .array(selected)
    case "SortSeq":
        guard arguments.count == 2,
              let sequence = sequenceElements(of: try argument(0)) else {
            throw TLAError.evaluation(
                message: "SortSeq requires a sequence and a comparison"
            )
        }
        let comparison = try operatorArgument(
            arguments[1], arity: 2, environment: environment,
            operators: &operators, line: 0
        )
        func precedes(
            _ left: Value, _ right: Value,
            environment: inout Environment,
            operators: inout OperatorTable
        ) throws(TLAError) -> Bool {
            guard case .bool(let holds) = try applyOperatorArgument(
                comparison, arguments: [left, right],
                environment: &environment, operators: &operators,
                depth: depth + 1, variables: variables
            ) else {
                throw TLAError.evaluation(
                    message: "SortSeq comparison did not evaluate to Bool"
                )
            }
            return holds
        }
        // Insertion sort: the comparison may throw, which Swift's
        // sorted(by:) cannot propagate.
        var sorted: [Value] = []
        for element in sequence {
            var index = sorted.count
            while index > 0, try precedes(
                element, sorted[index - 1],
                environment: &environment, operators: &operators
            ) {
                index -= 1
            }
            sorted.insert(element, at: index)
        }
        return .array(sorted)
    case "CausalOrder":
        // VectorClocks' CausalOrder, natively: upstream
        // chooses a permutation out of the whole function
        // set [1..Len(log) -> Range(log)], which this
        // checker caps enumeration of (EWD998ChanTrace
        // crashed in its postcondition), and the bundled
        // topological formulation in TLA+ was quadratic
        // interpreter work per TraceLog reference. A causal
        // order is a topological order of the
        // happened-before relation, so build one directly:
        // repeatedly take the smallest remaining entry
        // (in TLC's value order, as CHOOSE's enumeration
        // of the function set would encounter it first)
        // that no remaining entry happened before.
        // The result is a permutation satisfying
        // IsCausalOrder whenever one exists; it need not
        // be the permutation CHOOSE would have picked. If
        // none exists (equal or cyclic clocks), remaining
        // entries append in index order, where upstream's
        // CHOOSE over the empty set is arbitrary. The
        // node/domain operator arguments are unused
        // upstream and stay unevaluated here. A user
        // definition of CausalOrder still wins: operator
        // table lookup precedes builtin dispatch.
        guard arguments.count == 4,
              let log = sequenceElements(of: try argument(0)) else {
            throw TLAError.evaluation(
                message: "CausalOrder requires a log sequence "
                    + "and three operator arguments")
        }
        let clock = try operatorArgument(
            arguments[1], arity: 1, environment: environment,
            operators: &operators, line: 0
        )
        if let cached = CausalOrderCache.result(
            log: log, clock: clock) {
            return cached
        }
        var clocks: [[Value: Int]] = []
        for entry in log {
            let value = try applyOperatorArgument(
                clock, arguments: [entry],
                environment: &environment, operators: &operators,
                depth: depth + 1, variables: variables
            )
            // A clock is a function; a sequence clock
            // (<<1, 0>>) is that function on 1..Len.
            let entries: [DictionaryEntry]
            switch value {
            case .dictionary(let pairs):
                entries = pairs
            case .array(let elements):
                entries = elements.enumerated().map {
                    DictionaryEntry(
                        key: .int($0.offset + 1), value: $0.element)
                }
            default:
                throw TLAError.evaluation(
                    message: "CausalOrder clock is not a function")
            }
            var clockValues: [Value: Int] = [:]
            for pair in entries {
                guard case .int(let count) = pair.value else {
                    throw TLAError.evaluation(
                        message: "CausalOrder clock value "
                            + "is not an integer")
                }
                clockValues[pair.key] = count
            }
            clocks.append(clockValues)
        }
        func happenedBefore(_ i: Int, _ j: Int) -> Bool {
            var strict = false
            for (node, count) in clocks[i] {
                let other = clocks[j][node] ?? 0
                if count > other { return false }
                if count < other { strict = true }
            }
            for (node, other) in clocks[j]
            where clocks[i][node] == nil {
                if other < 0 { return false }
                if other > 0 { strict = true }
            }
            return strict
        }
        let predecessors: [Set<Int>] = clocks.indices.map { i in
            Set(clocks.indices.filter {
                $0 != i && happenedBefore($0, i)
            })
        }
        var remaining = Set(clocks.indices)
        var ordered: [Value] = []
        while !remaining.isEmpty {
            let ready = remaining.filter {
                predecessors[$0].isDisjoint(with: remaining)
            }
            let candidates = ready.isEmpty ? remaining : ready
            let pick = candidates.min {
                setElementSortKey(log[$0])
                    < setElementSortKey(log[$1])
            }!
            ordered.append(log[pick])
            remaining.remove(pick)
        }
        let result = Value.array(ordered)
        CausalOrderCache.store(result, log: log, clock: clock)
        return result
    case "atoi":
        // IOUtils' atoi: the integer a string denotes, as
        // TLC's override parses it (TestGraphs reads its
        // worker count from IOEnv). A non-numeric string
        // is an evaluation failure.
        guard case .string(let text) = try argument(0),
              let value = Int(trimmingWhitespace(text)) else {
            throw TLAError.evaluation(
                message: "atoi expects a string denoting an integer")
        }
        return .int(value)
    case "ToString":
        // An interval keeps its .. form, but only when written
        // as one: ToString(1..3) is "1..3".
        if case .binary(.range, let low, let high) = arguments[0].kind,
           case .int(let lowValue) = try evaluate(
               low, environment: &environment, operators: &operators,
               depth: depth, variables: variables),
           case .int(let highValue) = try evaluate(
               high, environment: &environment, operators: &operators,
               depth: depth, variables: variables) {
            return .string("\(lowValue)..\(highValue)")
        }
        let value = try argument(0)
        if case .set(let elements) = value {
            try validateComparableElements(elements)
        }
        return .string(tlaToString(value))
    case "Permutations":
        let elements = try setElements(
            of: argument(0), context: "Permutations operand"
        )
        try validateComparableElements(elements)
        guard elements.count <= 8 else {
            throw TLAError.evaluation(
                message: "Permutations of \(elements.count) elements "
                    + "is too large to enumerate"
            )
        }
        func permutations(_ rest: [Value]) -> [[Value]] {
            guard let first = rest.first else { return [[]] }
            return permutations(Array(rest.dropFirst())).flatMap { tail in
                (0...tail.count).map { index in
                    var result = tail
                    result.insert(first, at: index)
                    return result
                }
            }
        }
        // TLC's Permutations(S) is the set of permutation
        // functions on S, not the set of sequences.
        return .set(canonicalSetElements(
            permutations(elements).map { permuted in
                Value.dictionary(zip(elements, permuted).map {
                    DictionaryEntry(key: $0, value: $1)
                })
            }
        ))
    case "-.":
        // Integers' Neg, reached qualified (M!-.) or by name.
        guard case .int(let value) = try argument(0) else {
            throw TLAError.evaluation(
                message: "the argument of -. should be an integer")
        }
        if value == Int(Int32.min) {
            throw TLAError.evaluation(
                message: "Overflow when computing -\(value)")
        }
        return .int(-value)
    case "PrintT":
        // PrintT deep-normalizes a copy: a set of incomparable
        // values, or a union with Nat, fails instead of printing.
        try deepNormalize(try argument(0))
        return .bool(true)
    case "Print":
        _ = try argument(0)
        return try argument(1)
    case "TLCGet":
        return try tlcGet(try argument(0))
    case "TLCSet":
        return try tlcSet(try argument(0), try argument(1))
    case "TLCGetOrDefault":
        // Only registers are consulted (a nonnegative integer or
        // an "s:" name); statistic keys and plain strings yield
        // the default, which TLC evaluates eagerly.
        let key = try argument(0)
        let fallback = try argument(1)
        if let value = plainRegisterValue(for: key) {
            return value
        }
        return fallback
    case "TLCGetAndSet":
        // TLCGetAndSet(key, Op, val, default): stores
        // Op(old, val) (default when unset) and returns old.
        guard arguments.count == 4 else {
            throw TLAError.evaluation(
                message: "'TLCGetAndSet' takes 4 arguments")
        }
        let key = try argument(0)
        let update = try operatorArgument(
            arguments[1], arity: 2, environment: environment,
            operators: &operators, line: 0)
        let old: Value
        if let existing = plainRegisterValue(for: key) {
            old = existing
        } else {
            old = try argument(3)
        }
        let stored = try applyOperatorArgument(
            update, arguments: [old, try argument(2)],
            environment: &environment, operators: &operators,
            depth: depth + 1, variables: variables)
        _ = try tlcSet(key, stored)
        return old
    case "TestRandomSetOfSubsets":
        // Five cardinalities of RandomSetOfSubsets(k, n, S), as a
        // sequence (the Randomization module's own definition).
        guard arguments.count == 3 else {
            throw TLAError.evaluation(
                message: "'TestRandomSetOfSubsets' takes 3 arguments")
        }
        let drawn = try evaluateBuiltin(
            name: "RandomSetOfSubsets", arguments: arguments,
            environment: &environment, operators: &operators,
            depth: depth, variables: variables)
        guard case .set(let subsets) = drawn else {
            throw TLAError.evaluation(
                message: "RandomSetOfSubsets did not return a set")
        }
        return .array(Array(repeating: .int(subsets.count), count: 5))
    case "AssertEq":
        let left = try argument(0)
        let right = try argument(1)
        try checkModelValueComparison(left, right)
        try checkComparable(left, right)
        return .bool(valuesEqual(left, right))
    case "AssertError":
        guard arguments.count == 2 else {
            throw TLAError.evaluation(message: "'AssertError' takes 2 arguments")
        }
        // TLC requires a literal string node syntactically: a
        // definition or LET name, or a concatenation, fails even
        // though it evaluates to a string.
        guard case .literal(.string(let expected)) = arguments[0].kind else {
            throw TLAError.evaluation(
                message: "the first argument of AssertError should be "
                    + "a literal string"
            )
        }
        do throws(TLAError) {
            _ = try evaluate(
                arguments[1], environment: &environment,
                operators: &operators, depth: depth, variables: variables
            )
            return .bool(false)
        } catch {
            // Under -tool the message carries tool markup and
            // never equals the plain expected string.
            if TLCRuntime.shared.toolMode { return .bool(false) }
            return .bool(crashMessage(error) == expected)
        }
    case "TLCCache":
        guard arguments.count == 2 else {
            throw TLAError.evaluation(message: "'TLCCache' takes 2 arguments")
        }
        // The closure is evaluated (and can fail) even on a hit, as
        // in TLC; the cached value is keyed by it.
        let closure = try argument(1)
        // A state-level expression caches per state (TLC caches
        // constant-level per closure, action-level not at all;
        // keying on the state values also covers the latter
        // outcome-wise). Bound names are not state variables, so
        // their stale values stay cached, as in TLC.
        let stateKey = variables.map { name in
            environment[name].map(fingerprintKey) ?? "-"
        }.joined(separator: ",")
        let key = "\(arguments[0].kind)|\(fingerprintKey(closure))|\(stateKey)"
        if let cached = TLCRuntime.shared.cached(key: key) {
            return cached
        }
        let value = try argument(0)
        TLCRuntime.shared.storeCache(key: key, value: value)
        return value
    case "TLCFP":
        let value = try argument(0)
        if let infiniteName = infiniteSetName(in: value) {
            throw TLAError.evaluation(
                message: "TLCFP has no fingerprint for \(infiniteName)")
        }
        return .int(tlcFingerprint(value))
    case "TLCModelValue":
        guard case .string(let name) = try argument(0) else {
            throw TLAError.evaluation(
                message: "the argument of TLCModelValue should be a string"
            )
        }
        return .modelValue(name)
    case "TLCEvalDefinition":
        guard case .string(let name) = try argument(0) else {
            throw TLAError.evaluation(
                message: "the argument of TLCEvalDefinition should be a string"
            )
        }
        guard let definition = operators[name] else {
            throw TLAError.evaluation(
                message: "the argument of TLCEvalDefinition should be a "
                    + "name of a definition reachable from the root module, "
                    + "but instead it is: \"\(name)\""
            )
        }
        guard definition.parameters.isEmpty else {
            throw TLAError.evaluation(
                message: "the argument of TLCEvalDefinition should be a "
                    + "zero-arity definition, but instead it is: \(name)(...)"
            )
        }
        return try evaluate(
            definition.expression, environment: &environment,
            operators: &operators, depth: depth + 1, variables: variables
        )
    case "ToTrace":
        let value = try argument(0)
        guard TLCRuntime.shared.counterExampleKeys
            .contains(fingerprintKey(value)),
              case .dictionary(let entries) = value,
              let stateEntry = entries.first(where: {
                  $0.key == .string("state")
              }),
              case .set(let pairs) = stateEntry.value else {
            throw TLAError.evaluation(
                message: "the argument of ToTrace should be a "
                    + "CounterExample, but instead it is: \(value)"
            )
        }
        let ordered = pairs.compactMap { pair -> (Int, Value)? in
            guard case .array(let elements) = pair, elements.count == 2,
                  case .int(let index) = elements[0] else {
                return nil
            }
            return (index, elements[1])
        }.sorted { $0.0 < $1.0 }
        return .array(ordered.map(\.1))
    case "PickSuccessor":
        // A successor that was already seen skips the guard, as in
        // TLC. Otherwise the guard decides: TRUE picks it, FALSE
        // would prompt on stdin, which a checker run does not have.
        if TLCRuntime.shared.successorSeen
            || TLCRuntime.shared.deferPickSuccessor
            || TLCRuntime.shared.trace.isEmpty {
            // In an ASSUME there is no behavior yet, so the guard
            // is not consulted and the result is TRUE, as TLCExt
            // promises for a constant-level formula.
            return .bool(true)
        }
        guard case .bool(let picked) = try argument(0) else {
            throw TLAError.evaluation(
                message: "PickSuccessor condition is not Bool"
            )
        }
        guard picked else {
            throw TLAError.evaluation(
                message: "PickSuccessor asked whether to extend the "
                    + "behavior, but there is no interactive input"
            )
        }
        return .bool(true)
    case "TLCNoOp":
        return try argument(0)
    case "TLCDefer":
        return .bool(true)
    case "ToJson":
        return .string(try jsonText(of: try finiteArgument(0, name: name)))
    case "ToJsonArray":
        // A record literal is no array, though the equal
        // singleton function "a" :> 1 converts as an object.
        if case .dictionaryLiteral(let entries) = arguments[0].kind,
           entries.allSatisfy({
               if case .literal(.string) = $0.key.kind { return true }
               return false
           }) {
            throw TLAError.evaluation(
                message: "Cannot convert value: a record is not an array")
        }
        return .string(try jsonArrayText(of: try finiteArgument(0, name: name)))
    case "ToJsonObject":
        return .string(try jsonObjectText(of: try finiteArgument(0, name: name)))
    case "JsonSerialize":
        let path = try jsonPath(of: argument(0), operatorName: name)
        let value = try argument(1)
        // A function on integers not starting at 1 is neither a
        // sequence nor a record.
        if case .dictionary(let entries) = value,
           sequenceElements(of: value) == nil,
           !entries.allSatisfy({
               if case .string = $0.key { return true }
               return false
           }) {
            throw TLAError.evaluation(
                message: "the second argument of JsonSerialize should be "
                    + "a sequence or record, but instead it is: \(value)")
        }
        guard sequenceElements(of: value) != nil || value.isDictionary else {
            throw TLAError.evaluation(
                message: "the second argument of JsonSerialize should be "
                    + "a sequence or record, but instead it is: \(value)"
            )
        }
        try writeJSONFile(path: path, text: jsonText(of: value))
        return .bool(true)
    case "ndJsonSerialize":
        let path = try jsonPath(of: argument(0), operatorName: name)
        let value = try argument(1)
        guard let elements = sequenceElements(of: value) else {
            throw TLAError.evaluation(
                message: "the second argument of ndJsonSerialize should "
                    + "be a sequence, but instead it is: \(value)"
            )
        }
        var text = ""
        for element in elements { text += try jsonText(of: element) + "\n" }
        try writeJSONFile(path: path, text: text)
        return .bool(true)
    case "JsonDeserialize":
        let path = try jsonPath(of: argument(0), operatorName: name)
        let stamp = fileStamp(atPath: path)
        if let cached = DeserializeCache.value(
            path: "json:" + path, stamp: stamp) {
            return cached
        }
        let text = try readJSONFile(path: path)
        if let cached = DeserializeCache.value(
            path: "json:" + path, text: text) {
            DeserializeCache.store(
                path: "json:" + path, stamp: stamp,
                text: text, value: cached)
            return cached
        }
        var reader = JSONReader(text)
        let value = try reader.read()
        DeserializeCache.store(
            path: "json:" + path, stamp: stamp,
            text: text, value: value)
        return value
    case "ndJsonDeserialize":
        let path = try jsonPath(of: argument(0), operatorName: name)
        let stamp = fileStamp(atPath: path)
        if let cached = DeserializeCache.value(
            path: "ndjson:" + path, stamp: stamp) {
            return cached
        }
        let text = try readJSONFile(path: path)
        if let cached = DeserializeCache.value(
            path: "ndjson:" + path, text: text) {
            DeserializeCache.store(
                path: "ndjson:" + path, stamp: stamp,
                text: text, value: cached)
            return cached
        }
        var elements: [Value] = []
        for line in text.split(whereSeparator: { $0 == "\n" || $0 == "\r" }) {
            let trimmed = trimmingWhitespace(line)
            guard !trimmed.isEmpty else { continue }
            var reader = JSONReader(trimmed)
            elements.append(try reader.read())
        }
        let value = Value.array(elements)
        DeserializeCache.store(
            path: "ndjson:" + path, stamp: stamp,
            text: text, value: value)
        return value
    case "IsABag":
        return .bool(isABag(try argument(0)))
    case "BagToSet":
        let entries = try bagEntries(of: argument(0), operatorName: name)
        return .set(canonicalSetElements(entries.map(\.key)))
    case "SetToBag":
        let elements = try setElements(
            of: argument(0), context: "SetToBag operand"
        )
        return .dictionary(canonicalSetElements(elements).map {
            DictionaryEntry(key: $0, value: .int(1))
        })
    case "BagUnion":
        let bags = try setElements(of: argument(0), context: "BagUnion operand")
        // TLC returns a singleton's element as-is, unchecked.
        if bags.count == 1 { return bags[0] }
        var totals: [(key: Value, value: Value)] = []
        for bag in bags {
            for entry in try bagEntries(of: bag, operatorName: name) {
                if let index = totals.firstIndex(where: {
                    valuesEqual($0.key, entry.key)
                }) {
                    // Unchecked merge: non-integer counts pass
                    // through; integer counts add with 32-bit
                    // overflow as an evaluation failure.
                    guard case .int(let left) = totals[index].value,
                          case .int(let right) = entry.value else {
                        throw TLAError.evaluation(
                            message: "BagUnion counts for "
                                + "\(entry.key) are not both integers")
                    }
                    let sum = left + right
                    guard sum <= Int(Int32.max),
                          sum >= Int(Int32.min) else {
                        throw TLAError.evaluation(
                            message: "Overflow when computing "
                                + "BagUnion counts")
                    }
                    totals[index].value = .int(sum)
                } else {
                    totals.append((entry.key, entry.value))
                }
            }
        }
        return .dictionary(totals.map {
            DictionaryEntry(key: $0.key, value: $0.value)
        })
    case "BagCardinality":
        let entries = try bagEntries(of: argument(0), operatorName: name)
        var total = 0
        for entry in entries {
            guard case .int(let count) = entry.value, count > 0 else {
                throw TLAError.evaluation(
                    message: "BagCardinality of a bag with a negative "
                        + "or non-integer count for \(entry.key)"
                )
            }
            total += count
            guard total <= Int(Int32.max) else {
                throw TLAError.evaluation(
                    message: "Overflow when computing BagCardinality")
            }
        }
        return .int(total)
    case "CopiesIn":
        let element = try argument(0)
        let entries = try bagEntries(of: argument(1), operatorName: name)
        return entries.first(where: { valuesEqual($0.key, element) })?.value
            ?? .int(0)
    case "BagIn":
        // Bags defines BagIn(e, B) == e \in DOMAIN B, so a
        // zero or negative count still counts as in the bag.
        // (tla2tools a121004b, 2026-12-24, fixed the Java
        // override, which required count > 0.)
        let element = try argument(0)
        let entries = try bagEntries(of: argument(1), operatorName: name)
        for entry in entries {
            try checkComparable(entry.key, element)
            if valuesEqual(entry.key, element) {
                return .bool(true)
            }
        }
        return .bool(false)
    case "BagOfAll":
        guard arguments.count == 2 else {
            throw TLAError.evaluation(message: "'BagOfAll' takes 2 arguments")
        }
        let mapping = try operatorArgument(
            arguments[0], arity: 1, environment: environment,
            operators: &operators, line: 0
        )
        let entries = try bagEntries(of: argument(1), operatorName: name)
        var totals: [(key: Value, count: Value)] = []
        var imageKind: String?
        for entry in entries {
            let image = try applyOperatorArgument(
                mapping, arguments: [entry.key],
                environment: &environment, operators: &operators,
                depth: depth + 1, variables: variables
            )
            let kind = valueKind(image)
            if let imageKind, imageKind != kind {
                throw TLAError.evaluation(
                    message: "BagOfAll images have different types "
                        + "(\(imageKind) and \(kind)), which TLC cannot compare"
                )
            }
            imageKind = kind
            // A non-integer count passes through unchecked, as
            // in TLC's override.
            if let index = totals.firstIndex(where: {
                valuesEqual($0.key, image)
            }) {
                guard case .int(let left) = totals[index].count,
                      case .int(let right) = entry.value else {
                    throw TLAError.evaluation(
                        message: "BagOfAll counts for \(image) "
                            + "are not both integers")
                }
                let sum = left + right
                guard sum <= Int(Int32.max) else {
                    throw TLAError.evaluation(
                        message: "Overflow when computing BagOfAll")
                }
                totals[index].count = .int(sum)
            } else {
                totals.append((image, entry.value))
            }
        }
        return .dictionary(totals.map {
            DictionaryEntry(key: $0.key, value: $0.count)
        })
    case "RandomSubset":
        guard case .int(let count) = try argument(0) else {
            throw TLAError.evaluation(
                message: "the first argument of RandomSubset should be "
                    + "a nonnegative integer"
            )
        }
        let elements = try finiteSetArgument(1, name: name)
        guard count >= 0 else {
            throw TLAError.evaluation(
                message: "RandomSubset(\(count), S) where S has "
                    + "\(elements.count) element(s)"
            )
        }
        if count > elements.count {
            // TLC's subset enumerator stops at |S|, so an oversize
            // request returns S itself ({} when S is empty).
            return .set(canonicalSetElements(elements))
        }
        let picked = combinations(
            canonicalSetElements(elements), choose: count
        ).first ?? []
        return .set(canonicalSetElements(picked))
    case "RandomSetOfSubsets":
        guard case .int(let number) = try argument(0),
              case .int(let count) = try argument(1) else {
            throw TLAError.evaluation(
                message: "the first two arguments of RandomSetOfSubsets "
                    + "should be nonnegative integers"
            )
        }
        let elements = try finiteSetArgument(2, name: name)
        // TLC's bounds: k <= 2^|S| (checked first) and n <= |S|.
        let maxPicks = elements.count >= 31
            ? Int.max : 1 << elements.count
        guard number >= 0, number <= maxPicks,
              count >= 0, count <= elements.count else {
            throw TLAError.evaluation(
                message: "RandomSetOfSubsets(\(number), \(count), S) "
                    + "where S has \(elements.count) element(s)"
            )
        }
        // Each draw keeps each element with probability
        // count/|S|: count 0 collapses every draw to {}, count
        // >= |S| to S, and duplicates collapse in the result set,
        // so asking for more subsets than exist is harmless.
        if number == 0 { return .set([]) }
        if count == 0 { return .set([.set([])]) }
        if count >= elements.count {
            return .set([.set(canonicalSetElements(elements))])
        }
        // Generate only the first `number` combinations, lazily:
        // C(32, 16) must not materialise.
        let sorted = canonicalSetElements(elements)
        var subsets: [[Value]] = []
        var indices = Array(0..<count)
        while subsets.count < number {
            subsets.append(indices.map { sorted[$0] })
            var pivot = count - 1
            while pivot >= 0,
                  indices[pivot] == sorted.count - count + pivot {
                pivot -= 1
            }
            if pivot < 0 { break }
            indices[pivot] += 1
            for position in (pivot + 1)..<count {
                indices[position] = indices[position - 1] + 1
            }
        }
        return .set(canonicalSetElements(
            subsets.map { Value.set(canonicalSetElements($0)) }
        ))
    case "RandomElement":
        guard arguments.count == 1 else {
            throw TLAError.evaluation(
                message: "'RandomElement' takes 1 argument")
        }
        guard let first = try firstElement(
            ofSetExpression: arguments[0], environment: &environment,
            operators: &operators, depth: depth, variables: variables)
        else {
            throw TLAError.evaluation(
                message: "RandomElement of the empty set"
            )
        }
        return first
    case "RandomSubsetSet":
        // RandomSubsetSet(k, p, S): k random subsets of S, each
        // element kept with probability p (a string, as TLC takes
        // it). Deterministic here, as RandomSubset is: probability
        // 0 keeps nothing, 1 keeps everything, anything between
        // (NaN included, which passes TLC's range check) keeps
        // the canonical first element.
        guard case .int(let count) = try argument(0), count >= 0 else {
            throw TLAError.evaluation(
                message: "the first argument of "
                    + "RandomSubsetSetProbability should be a "
                    + "nonnegative integer"
            )
        }
        guard case .string(let probabilityText) = try argument(1),
              let probability = Double(
                  probabilityText.hasSuffix("d")
                      || probabilityText.hasSuffix("f")
                      ? String(probabilityText.dropLast())
                      : probabilityText),
              probability.isNaN || (0...1).contains(probability) else {
            throw TLAError.evaluation(
                message: "the second argument of RandomSubsetSet "
                    + "should be a probability string in [0, 1]"
            )
        }
        let elements = canonicalSetElements(
            try finiteSetArgument(2, name: name))
        let maxPicks = elements.count >= 31
            ? Int.max : 1 << elements.count
        guard count <= maxPicks else {
            throw TLAError.evaluation(
                message: "RandomSubsetSet(\(count), p, S) where S "
                    + "has \(elements.count) element(s)")
        }
        guard count > 0 else { return .set([]) }
        let picked: [Value]
        if probability == 0 {
            picked = []
        } else if probability == 1 {
            picked = elements
        } else {
            picked = Array(elements.prefix(1))
        }
        return .set([.set(picked)])
    case "Warshall":
        // TransitiveClosure override: the transitive closure of a
        // relation (a set of pairs). An element that is not a
        // pair, or source/target nodes TLC cannot compare, is an
        // evaluation failure.
        let relation = try finiteSetArgument(0, name: name)
        var edges: [(from: Value, to: Value)] = []
        for element in relation {
            guard let pair = sequenceElements(of: element),
                  pair.count == 2 else {
                throw TLAError.evaluation(
                    message: "Warshall element \(element) is not a pair"
                )
            }
            edges.append((pair[0], pair[1]))
        }
        func kindTag(_ value: Value) -> String {
            switch value {
            case .int: return "int"
            case .bool: return "bool"
            case .string: return "string"
            case .modelValue, .enumeration: return "model"
            case .array: return "tuple"
            case .set: return "set"
            case .dictionary: return "function"
            case .optional: return "optional"
            case .infiniteSet: return "infinite"
            }
        }
        for nodes in [edges.map(\.from), edges.map(\.to)] {
            let kinds = Set(nodes.map(kindTag))
            guard kinds.count <= 1 else {
                throw TLAError.evaluation(
                    message: "Warshall nodes of different types "
                        + "cannot be compared"
                )
            }
        }
        var closure = edges
        var changed = true
        while changed {
            changed = false
            for left in closure {
                for right in closure where valuesEqual(left.to, right.from) {
                    let edge = (from: left.from, to: right.to)
                    if !closure.contains(where: {
                        valuesEqual($0.from, edge.from)
                            && valuesEqual($0.to, edge.to)
                    }) {
                        closure.append(edge)
                        changed = true
                    }
                }
            }
        }
        return .set(canonicalSetElements(
            closure.map { Value.array([$0.from, $0.to]) }))
    case "Serialize", "Deserialize":
        // IOUtils override (Json.textSerialize): only the NDJSON
        // format is overridden; any other format falls back to
        // the module definition's <<"fallback">>. A non-record
        // options argument, a missing format, or an unknown open
        // option is an evaluation failure.
        let options = try argument(name == "Serialize" ? 2 : 1)
        guard case .dictionary(let fields) = options,
              fields.allSatisfy({
                  if case .string = $0.key { return true }
                  return false
              }) else {
            throw TLAError.evaluation(
                message: "the options argument of \(name) should "
                    + "be a record"
            )
        }
        func field(_ fieldName: String) -> Value? {
            fields.first { $0.key == .string(fieldName) }?.value
        }
        guard case .string(let format) = field("format") else {
            throw TLAError.evaluation(
                message: "\(name) options record has no format field"
            )
        }
        guard format == "NDJSON" else {
            return .array([.string("fallback")])
        }
        guard case .string(let charset) = field("charset"),
              let openOptions = field("openOptions"),
              let optionElements = sequenceElements(of: openOptions)
        else {
            throw TLAError.evaluation(
                message: "\(name) NDJSON options need charset and "
                    + "openOptions fields"
            )
        }
        let knownOptions: Set<String> = [
            "READ", "WRITE", "APPEND", "TRUNCATE_EXISTING",
            "CREATE", "CREATE_NEW", "DELETE_ON_CLOSE", "SPARSE",
            "SYNC", "DSYNC",
        ]
        var optionNames: Set<String> = []
        for option in optionElements {
            guard case .string(let optionName) = option,
                  knownOptions.contains(optionName) else {
                throw TLAError.evaluation(
                    message: "unknown open option \(option)"
                )
            }
            optionNames.insert(optionName)
        }
        guard ["UTF-8", "US-ASCII", "ISO-8859-1", "UTF-16"]
            .contains(charset) else {
            throw TLAError.evaluation(
                message: "java.nio.charset.UnsupportedCharsetException: "
                    + charset)
        }
        if name == "Serialize" {
            let value = try argument(0)
            guard let elements = sequenceElements(of: value) else {
                throw TLAError.evaluation(
                    message: "the first argument of Serialize "
                        + "should be a sequence"
                )
            }
            let path = try jsonPath(of: argument(1), operatorName: name)
            var text = ""
            for element in elements {
                text += try jsonText(of: element) + "\n"
            }
            let exists = fileExists(atPath: path)
            if optionNames.contains("APPEND"), exists {
                let old = try readJSONFile(path: path)
                try writeJSONFile(path: path, text: old + text)
            } else {
                if !exists, !optionNames.contains("CREATE"),
                   !optionNames.contains("CREATE_NEW"),
                   !optionNames.contains("APPEND") {
                    throw TLAError.evaluation(
                        message: "java.nio.file.NoSuchFileException: "
                            + path)
                }
                try writeJSONFile(path: path, text: text)
            }
            return .bool(true)
        }
        let path = try jsonPath(of: argument(0), operatorName: name)
        let text = try readJSONFile(path: path)
        var elements: [Value] = []
        for line in text.split(whereSeparator: { $0 == "\n" || $0 == "\r" }) {
            let trimmed = trimmingWhitespace(line)
            guard !trimmed.isEmpty else { continue }
            var reader = JSONReader(trimmed)
            elements.append(try reader.read())
        }
        return .array(elements)
    case "_Track":
        let holds = try argument(0) == .bool(true)
        guard case .string(let trackName) = try argument(1) else {
            throw TLAError.evaluation(message: "_Track name is not a string")
        }
        TLCRuntime.shared.track(name: trackName, holds: holds)
        return .bool(true)
    case "_CheckName":
        guard case .string(let trackName) = try argument(0) else {
            throw TLAError.evaluation(message: "_CheckName name is not a string")
        }
        return .bool(TLCRuntime.shared.checkName(trackName))
    case "_JsonTrace":
        // The _JsonTrace POSTCONDITION: write the counterexample
        // (or the empty one) as JSON to the configured file.
        let path: String
        if case .string(let configured) = environment["_JsonTraceFile"] {
            path = configured
        } else {
            path = "trace.json"
        }
        let counterExample = TLCRuntime.shared.counterExample
            ?? emptyCounterExample()
        try writeJSONFile(path: path, text: jsonText(of: counterExample))
        return .bool(true)
    case "Assert":
        guard case .bool(let holds) = try argument(0) else {
            throw TLAError.evaluation(message: "Assert condition is not Bool")
        }
        // TLC evaluates the message argument even when the
        // condition holds, so an error there still fires.
        let message = try argument(1)
        guard holds else {
            throw TLAError.evaluation(
                message: "The first argument of Assert evaluated to "
                    + "FALSE; the second argument was:\n"
                    + tlaToString(message))
        }
        return .bool(true)
    default:
        throw TLAError.evaluation(message: "unknown function '\(name)'")
    }
}

/// The plain register a key names, if set: a nonnegative integer
/// register or a named ("s:") register. Statistic keys are not
/// registers for TLCGetOrDefault / TLCGetAndSet.
func plainRegisterValue(for key: Value) -> Value? {
    switch key {
    case .int(let index) where index >= 0:
        return TLCRuntime.shared.register(index)
    case .string(let name) where name.hasPrefix("s:"):
        return TLCRuntime.shared.namedRegister(name)
    default:
        return nil
    }
}

/// The register a TLCGet/TLCGetOrDefault key names, if set: a
/// nonnegative integer register, a named register ("s:..." ), or one
/// of TLC's statistic keys.
func registerValue(for key: Value) -> Value? {
    let runtime = TLCRuntime.shared
    switch key {
    case .int(let index) where index >= 0:
        return runtime.register(index)
    case .string(let name) where name.hasPrefix("s:"):
        return runtime.namedRegister(name)
    case .string("level"):
        return .int(runtime.level)
    case .string("config"):
        return runtime.configRecord
    case .string("distinct") where !runtime.simulating:
        return .int(runtime.distinctStates)
    case .string("generated") where !runtime.simulating:
        return .int(runtime.generatedStates)
    case .string("initial") where !runtime.simulating:
        return .int(runtime.initialStates)
    case .string("diameter"):
        // In simulation, the worker's trace count so far.
        return .int(runtime.diameter)
    case .string("revision"):
        return .dictionary([
            DictionaryEntry(
                key: .string("count"), value: .int(0)),
            DictionaryEntry(
                key: .string("timestamp"), value: .int(0)),
            DictionaryEntry(
                key: .string("date"), value: .string("")),
            DictionaryEntry(
                key: .string("tag"), value: .string("tla-swift")),
            DictionaryEntry(
                key: .string("calver"), value: .string("")),
        ])
    case .string("queue") where !runtime.simulating:
        return .int(runtime.queueStates)
    case .string("worker"):
        return .int(runtime.workerID)
    case .string("stats"):
        return runtime.stats()
    case .string("all:named"):
        return runtime.allNamedRegisters()
    case .string("all"):
        return runtime.allRegisters()
    case .string("spec"):
        func nameSet(_ names: [String]) -> Value {
            .set(canonicalSetElements(names.map { name in
                .dictionary([DictionaryEntry(
                    key: .string("name"), value: .string(name))])
            }))
        }
        return .dictionary([
            DictionaryEntry(
                key: .string("variables"),
                value: nameSet(runtime.specVariables)),
            DictionaryEntry(
                key: .string("actions"),
                value: .set(canonicalSetElements(
                    runtime.specActions.map { name in
                        var fields = [DictionaryEntry(
                            key: .string("name"), value: .string(name))]
                        if runtime.coverage {
                            fields.append(DictionaryEntry(
                                key: .string("coverage"),
                                value: .int(
                                    runtime.actionCounts[name] ?? 0)))
                        }
                        return .dictionary(fields)
                    }))),
            DictionaryEntry(
                key: .string("inits"), value: nameSet(runtime.specInits)),
            DictionaryEntry(
                key: .string("invariants"),
                value: nameSet(runtime.specInvariants)),
            DictionaryEntry(
                key: .string("constraints"),
                value: nameSet(runtime.specConstraints)),
            DictionaryEntry(
                key: .string("properties"),
                value: nameSet(runtime.specProperties)),
        ])
    case .string("action"):
        return .dictionary([
            DictionaryEntry(
                key: .string("name"),
                value: .string(runtime.currentAction ?? "UnnamedAction")),
            DictionaryEntry(
                key: .string("location"),
                value: .dictionary([
                    DictionaryEntry(
                        key: .string("beginLine"),
                        value: .int(runtime.currentActionLine)),
                    DictionaryEntry(
                        key: .string("beginColumn"), value: .int(0)),
                    DictionaryEntry(
                        key: .string("endLine"),
                        value: .int(runtime.currentActionLine)),
                    DictionaryEntry(
                        key: .string("endColumn"), value: .int(0)),
                    DictionaryEntry(
                        key: .string("module"),
                        value: .string("--TLA+ BUILTINS--")),
                ])),
        ])
    case .string(let name) where name.hasPrefix("-D"):
        // An unset -D system property reads as its own
        // text, except the action-composition feature
        // flag FiniteMonotonic's ASSUME checks: `\cdot`
        // is implemented here, so it reads "true" as it
        // does under TLC's -Dtlc2.tool.impl.Tool.cdot=true.
        if name == "-Dtlc2.tool.impl.Tool.cdot",
           runtime.defines["tlc2.tool.impl.Tool.cdot"] == nil {
            return .string("true")
        }
        return .string(runtime.defines[String(name.dropFirst(2))] ?? name)
    default:
        return nil
    }
}

func tlcGet(_ key: Value) throws(TLAError) -> Value {
    if let value = registerValue(for: key) {
        return value
    }
    // The wrapped form: AssertError with the bare message does not
    // match, as in TLC.
    throw TLAError.evaluation(
        message: "Attempted to apply the operator overridden by the "
            + "Java method TLCGet: TLCGet(\(tlaToString(key))) was undefined."
    )
}

func tlcSet(_ key: Value, _ value: Value) throws(TLAError) -> Value {
    let runtime = TLCRuntime.shared
    switch key {
    case .int(let index) where index >= 0:
        runtime.setRegister(index, value)
    case .string(let name) where name.hasPrefix("s:"):
        runtime.setNamedRegister(name, value)
    case .string("exit"):
        // TLCSet("exit", TRUE) stops the run with success.
        if value == .bool(true) { runtime.exitRequested = true }
    case .string("pause"):
        break
    case .string(let name) where name.hasPrefix("-D"):
        // A system property: the value's toString is stored, so a
        // string keeps its quotes.
        runtime.defines[String(name.dropFirst(2))] = tlaToString(value)
    default:
        throw TLAError.evaluation(
            message: "the first argument of TLCSet should be a "
                + "nonnegative integer or a named register (\"s:...\"), "
                + "but instead it is: \(key)"
        )
    }
    return .bool(true)
}

func valueKind(_ value: Value) -> String {
    switch value {
    case .int: return "Int"
    case .bool: return "Bool"
    case .string, .enumeration: return "String"
    case .modelValue: return "ModelValue"
    case .optional(let wrapped):
        return wrapped.map(valueKind) ?? "Null"
    case .array: return "Tuple"
    case .set: return "Set"
    case .dictionary: return "Function"
    case .infiniteSet: return "Set"
    }
}

private func intPair(
    _ left: borrowing Value, _ right: borrowing Value,
    _ symbol: String
) throws(TLAError) -> (Int, Int) {
    // Nested switches: a guard-case over both
    // borrowed values consumes the second
    // (slice 158).
    switch left {
    case .int(let leftInt):
        switch right {
        case .int(let rightInt):
            return (leftInt, rightInt)
        default:
            break
        }
    default:
        break
    }
    throw TLAError.evaluation(
        message: "'\(symbol)' requires Int operands")
}

private func intOperation(
    _ left: borrowing Value,
    _ right: borrowing Value,
    _ symbol: String,
    _ operation: (Int, Int) -> (partialValue: Int, overflow: Bool)
) throws(TLAError) -> Int {
    let pair = try intPair(left, right, symbol)
    let result = operation(pair.0, pair.1)
    // TLC's integers are signed 32-bit: a result outside that
    // range is an overflow evaluation failure, as in tla-ts.
    if result.overflow || result.partialValue > Int(Int32.max)
        || result.partialValue < Int(Int32.min) {
        throw TLAError.evaluation(
            message: "Overflow when computing \(pair.0)\(symbol)\(pair.1)")
    }
    return result.partialValue
}


/// TLC's typed model values (`T_a`, `U_a`: the type is the part
/// before the first `_`) cannot be compared across types; the
/// comparison itself is an evaluation failure.
func checkModelValueComparison(
    _ left: borrowing Value, _ right: borrowing Value
) throws(TLAError) {
    // Nested switches, not a guard-case over both:
    // the guard copied both names before deciding
    // either was a model value, and equality of
    // scalars is the common case (slice 158). The
    // underscore byte test still comes first, so
    // splitting only runs for names that have one.
    switch left {
    case .modelValue(let leftName):
        switch right {
        case .modelValue(let rightName):
            guard leftName.utf8.contains(UInt8(ascii: "_")),
                  rightName.utf8.contains(UInt8(ascii: "_")),
                  let leftType = leftName.split(separator: "_").first,
                  let rightType = rightName.split(separator: "_").first,
                  leftType != rightType else {
                return
            }
            throw TLAError.evaluation(
                message: "Attempted to compare model values \(leftName) and "
                    + "\(rightName) of different types"
            )
        default:
            return
        }
    default:
        return
    }
}

/// TLC compares values with `compareTo` when it normalizes a set,
/// searches a normalized set, or decides equality of some kinds,
/// and comparing incomparable kinds is an evaluation failure, not
/// FALSE: `TRUE # 1`, `"a" \in {1, 2}`, and `Cardinality({1, "a"})`
/// all fail in TLC. This checks the pairs TLC would compare; the
/// internal state-equality path (`valuesEqual`) stays total.
/// A model value is typed when its name is `x_rest` with the
/// underscore at position 1 and length above 2 (`t_1` is typed,
/// `t_` and `ab_1` are not), matching TLC's ModelValue.
func isTypedModelValue(_ name: borrowing String) -> Bool {
    typedModelValueTypeByte(name) != nil
}

/// The type byte of a typed model value (`a` for
/// `a_x`), nil when untyped: the second byte being
/// "_" means the first grapheme is one ASCII
/// character, so its byte is the type character
/// TLC compares. Deciding pairs by this byte
/// instead of `name.first` avoids building a
/// grapheme per comparison (slice 149). The
/// grapheme reading still decides the non-ASCII
/// tail, where byte and grapheme counts differ.
@inline(__always)
func typedModelValueTypeByte(
    _ name: borrowing String
) -> UInt8? {
    // Borrowed since slice 158; a `withUTF8`
    // variant measured slower on MCCRDT in the
    // same session and was reverted.
    let utf8 = name.utf8
    guard utf8.count > 2 else { return nil }
    guard utf8[utf8.index(
        utf8.startIndex, offsetBy: 1)]
        == UInt8(ascii: "_")
    else { return nil }
    if utf8.allSatisfy({ $0 < 128 }) {
        return utf8[utf8.startIndex]
    }
    guard name.count > 2,
          name[name.index(name.startIndex, offsetBy: 1)]
              == "_"
    else { return nil }
    return utf8[utf8.startIndex]
}

/// The evaluator's internal markers (a deferred operator-argument
/// error, a lazy function constructor) ride in the environment
/// as model values with a control-character prefix; reading the
/// identifier rethrows or applies them, so a fast path that
/// reads the binding directly must not treat one as a value.
func isRuntimeMarker(_ value: borrowing Value) -> Bool {
    switch value {
    case .modelValue(let name):
        return name.hasPrefix("\u{1}")
    default:
        return false
    }
}

/// Deep normalization, as PrintT performs on its copy: every
/// nested set's elements must be comparable, and an infinite set
/// nested in a union cannot be enumerated.
func deepNormalize(_ value: Value) throws(TLAError) {
    switch value {
    case .set(let elements):
        try validateComparableElements(elements)
        for element in elements { try deepNormalize(element) }
    case .array(let elements):
        for element in elements { try deepNormalize(element) }
    case .dictionary(let entries):
        for entry in entries {
            try deepNormalize(entry.key)
            try deepNormalize(entry.value)
        }
    case .optional(let wrapped):
        if let wrapped { try deepNormalize(wrapped) }
    case .infiniteSet(.union(let parts)):
        for part in parts {
            if case .infiniteSet = part {
                throw TLAError.evaluation(
                    message: "Attempted to enumerate \(part)")
            }
            try deepNormalize(part)
        }
    default:
        break
    }
}

/// Scalar pairs checkComparable always accepts; the linear
/// searches (function application, set membership) test this
/// inline instead of paying the full comparison walk per entry.
func areTriviallyComparable(
    _ left: borrowing Value, _ right: borrowing Value
) -> Bool {
    // Nested switches and index loops, not a tuple
    // switch and zip: both copied (retained) the
    // values and every element per candidate in
    // the linear searches (slice 132). The right
    // side switches too: if-case matching a
    // borrowed value consumes it, so the copy it
    // forced retained the right buffer per
    // candidate (slice 149).
    switch left {
    case .bool:
        switch right {
        case .bool: return true
        default: break
        }
    case .int:
        switch right {
        case .int: return true
        default: break
        }
    case .string:
        switch right {
        case .string, .enumeration: return true
        default: break
        }
    case .enumeration:
        switch right {
        case .string, .enumeration: return true
        default: break
        }
    case .modelValue(let leftName):
        switch right {
        case .modelValue(let rightName):
            // checkComparable rejects only typed model
            // values of different types; every other
            // model-value pair compares (unequal unless
            // identical). The queue benchmark's TypeOK
            // searches Items = {a, b, c} per sequence
            // element, so paying the full comparison
            // walk per candidate was measurable there.
            // The type byte decides, not the
            // first grapheme: building a
            // Character per pair showed in
            // MCCRDT's profile (slice 149).
            let leftType = typedModelValueTypeByte(leftName)
            let rightType
                = typedModelValueTypeByte(rightName)
            return leftType == nil || rightType == nil
                || leftType == rightType
        default:
            // An untyped model value compares
            // unequal to any other value; a typed
            // one rejects non-model values, which
            // the full walk still decides.
            return !isTypedModelValue(leftName)
        }
    case .optional(let wrapped):
        // checkComparable unwraps; nil compares with
        // anything.
        switch wrapped {
        case .some(let value):
            return areTriviallyComparable(value, right)
        case .none:
            return true
        }
    case .array(let leftElements):
        switch right {
        case .array(let rightElements):
            // Differing lengths decide without
            // reaching the elements; equal lengths
            // compare pairwise until a difference,
            // so pairwise trivial comparability is
            // sufficient.
            if leftElements.count
                != rightElements.count {
                return true
            }
            for index in leftElements.indices
            where !areTriviallyComparable(
                leftElements[index],
                rightElements[index]) {
                return false
            }
            return true
        default:
            break
        }
    case .dictionary(let leftEntries):
        switch right {
        case .dictionary(let rightEntries):
            if leftEntries.count != rightEntries.count {
                return true
            }
            // Same keys in the same order (records
            // built the same way): values decide.
            // Otherwise the sorted walk in
            // checkComparable still decides.
            for index in leftEntries.indices {
                guard sameValueBuffer(
                    leftEntries[index].key,
                    rightEntries[index].key)
                    || leftEntries[index].key
                        == rightEntries[index].key,
                    areTriviallyComparable(
                        leftEntries[index].value,
                        rightEntries[index].value)
                else { return false }
            }
            return true
        default:
            break
        }
    case .set(let leftElements):
        switch right {
        case .set(let rightElements):
            // checkComparable validates each side's
            // adjacent pairs, then compares the
            // canonical forms pairwise. Adjacent
            // and pairwise trivial comparability
            // (the edge sets and message sets of
            // the timeout models) is sufficient;
            // anything else falls back.
            func adjacentTrivial(
                _ elements: [Value]
            ) -> Bool {
                for index in elements.indices.dropFirst()
                where !areTriviallyComparable(
                    elements[index - 1],
                    elements[index]) {
                    return false
                }
                return true
            }
            guard adjacentTrivial(leftElements),
                  adjacentTrivial(rightElements)
            else { return false }
            for index in 0..<min(
                leftElements.count, rightElements.count)
            where !areTriviallyComparable(
                leftElements[index],
                rightElements[index]) {
                return false
            }
            return true
        default:
            break
        }
    case .infiniteSet:
        break
    }
    switch right {
    case .modelValue(let name):
        return !isTypedModelValue(name)
    case .optional(.some(let wrapped)):
        return areTriviallyComparable(left, wrapped)
    case .optional(.none):
        return true
    default:
        return false
    }
}

func checkComparable(_ left: Value, _ right: Value) throws(TLAError) {
    func fail() throws(TLAError) -> Never {
        throw TLAError.evaluation(
            message: "Attempted to compare \(left) with non-comparable "
                + "value: \(right)")
    }
    if case .optional(let wrapped) = left {
        if let wrapped { try checkComparable(wrapped, right) }
        return
    }
    if case .optional(let wrapped) = right {
        if let wrapped { try checkComparable(left, wrapped) }
        return
    }
    // Any does not compare even with itself.
    if left == .infiniteSet(.any), right == .infiniteSet(.any) {
        try fail()
    }
    if case .infiniteSet = left { return }
    if case .infiniteSet = right { return }
    switch (left, right) {
    case (.bool, .bool), (.int, .int),
         (.string, .string), (.string, .enumeration),
         (.enumeration, .string), (.enumeration, .enumeration):
        return
    case (.modelValue(let name), .int), (.int, .modelValue(let name)):
        // A typed model value cannot be compared with an integer;
        // an untyped one simply compares unequal.
        if isTypedModelValue(name) { try fail() }
    case (.modelValue(let leftName), .modelValue(let rightName)):
        // Typed model values of different types do not compare.
        if let leftType = typedModelValueTypeByte(leftName),
           let rightType = typedModelValueTypeByte(rightName),
           leftType != rightType {
            try fail()
        }
        return
    case (.modelValue(let name), _), (_, .modelValue(let name)):
        // A typed model value rejects comparison with a
        // non-model value (a record, a set, ...); an untyped
        // one simply compares unequal.
        if isTypedModelValue(name) { try fail() }
        return
    case (.dictionary(let leftEntries), .dictionary(let rightEntries)):
        guard leftEntries.count == rightEntries.count else { return }
        let leftSorted = sortedDictionaryEntries(leftEntries)
        let rightSorted = sortedDictionaryEntries(rightEntries)
        // Domains are compared before values: differing keys
        // decide the comparison without reaching the values.
        for (leftEntry, rightEntry) in zip(leftSorted, rightSorted) {
            try checkComparable(leftEntry.key, rightEntry.key)
            if !valuesEqual(leftEntry.key, rightEntry.key) { return }
        }
        for (leftEntry, rightEntry) in zip(leftSorted, rightSorted) {
            try checkComparable(leftEntry.value, rightEntry.value)
            if !valuesEqual(leftEntry.value, rightEntry.value) { return }
        }
    case (.array(let leftElements), .array(let rightElements)):
        guard leftElements.count == rightElements.count else { return }
        // Comparison stops at the first differing component.
        for (leftElement, rightElement) in zip(leftElements, rightElements) {
            try checkComparable(leftElement, rightElement)
            if !valuesEqual(leftElement, rightElement) { return }
        }
    case (.array(let elements), .dictionary(let entries)):
        if let rightElements = sequenceElements(of: right) {
            guard elements.count == rightElements.count else { return }
            for (leftElement, rightElement) in zip(elements, rightElements) {
                try checkComparable(leftElement, rightElement)
                if !valuesEqual(leftElement, rightElement) { return }
            }
        } else if elements.count == entries.count,
                  entries.allSatisfy({
                      if case .string = $0.key { return true }
                      return false
                  }) {
            // A tuple against a same-size record is the
            // comparison TLC rejects; a function on shifted
            // integer keys is simply unequal.
            try fail()
        }
    case (.dictionary(let entries), .array(let elements)):
        if let leftElements = sequenceElements(of: left) {
            guard leftElements.count == elements.count else { return }
            for (leftElement, rightElement) in zip(leftElements, elements) {
                try checkComparable(leftElement, rightElement)
                if !valuesEqual(leftElement, rightElement) { return }
            }
        } else if entries.allSatisfy({
            if case .string = $0.key { return true }
            return false
        }), !elements.isEmpty {
            // A record on the left rejects a non-empty tuple;
            // the empty tuple converts to the empty record.
            try fail()
        }
        // A function whose domain is not 1..n is simply not a tuple.
    case (.set(let leftElements), .set(let rightElements)):
        try validateComparableElements(leftElements)
        try validateComparableElements(rightElements)
        guard leftElements.count == rightElements.count else { return }
        for (leftElement, rightElement) in zip(
            canonicalSetElements(leftElements),
            canonicalSetElements(rightElements)
        ) {
            try checkComparable(leftElement, rightElement)
            if !valuesEqual(leftElement, rightElement) { return }
        }
    default:
        try fail()
    }
}

/// Element lists already validated, memoised: binder
/// domains and set comparisons revalidate the same domain
/// per successor (YoYoAllGraphs' message and edge sets),
/// and validation walks adjacent pairs recursively.
/// Only successes are kept, so a failure throws the same
/// error on every call. Bounded by clearing, as the
/// sort-key cache is.
private enum ValidatedElementsCache {
    private final class Table: @unchecked Sendable {
        let lock = CoreLock()
        var validated: Set<[Value]> = []
        /// Validated lists by element-buffer
        /// address (slice 154): the same domain
        /// buffer (GameOfLife's `Pos` tuples)
        /// revalidates at every binder per
        /// state, and the one-kind / scalar-tuple
        /// walk over it bought nothing after the
        /// first success. The stored copy
        /// retains the buffer, so its address
        /// cannot be recycled by another list
        /// while the entry lives, and a
        /// copy-on-write mutation of a caller's
        /// copy lands in a fresh buffer that
        /// validates from scratch.
        var byBuffer: [UInt: [Value]] = [:]
    }

    private static let table = Table()

    static func contains(_ elements: [Value]) -> Bool {
        table.lock.lock()
        defer { table.lock.unlock() }
        return table.validated.contains(elements)
    }

    static func store(_ elements: [Value]) {
        table.lock.lock()
        defer { table.lock.unlock() }
        if table.validated.count >= 100_000 {
            table.validated.removeAll(keepingCapacity: true)
        }
        table.validated.insert(elements)
    }

    private static func bufferKey(
        _ elements: borrowing [Value]
    ) -> UInt {
        elements.withUnsafeBufferPointer {
            UInt(bitPattern: Int(bitPattern: $0.baseAddress))
        }
    }

    static func containsBuffer(
        _ elements: borrowing [Value]
    ) -> Bool {
        let key = bufferKey(elements)
        table.lock.lock()
        defer { table.lock.unlock() }
        guard let stored = table.byBuffer[key]
        else { return false }
        return stored.count == elements.count
            && bufferKey(stored) == key
    }

    static func storeBuffer(
        _ elements: borrowing [Value]
    ) {
        let key = bufferKey(elements)
        table.lock.lock()
        defer { table.lock.unlock() }
        if table.byBuffer.count >= 4096 {
            table.byBuffer.removeAll(keepingCapacity: true)
        }
        table.byBuffer[key] = copy elements
    }
}

/// Normalizing a set (Cardinality, Permutations, ToString, set
/// equality) compares its elements pairwise in TLC, so a set of
/// incomparable values fails there even though constructing it
/// did not.
func validateComparableElements(_ elements: borrowing [Value]) throws(TLAError) {
    // A domain buffer already validated (slice
    // 154): small lists walk cheaper than the
    // lock, so only larger ones consult it.
    if elements.count >= 8,
       ValidatedElementsCache.containsBuffer(elements) {
        return
    }
    // One-kind scalar domains (MCCRDT's Node model
    // values, revalidated at every binder per
    // successor) and scalar-tuple domains
    // (GameOfLife's positions) compare pairwise by
    // construction, so they need neither the generic
    // comparability walk nor hashing the list into
    // the cache below (slice 137). Model values
    // still fail across typed spellings, so a typed
    // type change falls through to the generic walk
    // and its exact failure.
    if elements.count > 1 {
        var kind: Int?
        var typedType: UInt8?
        var oneKind = true
        var scalarTuples = true
        for index in elements.indices {
            if !oneKind, !scalarTuples { break }
            if scalarTuples,
               !isScalarTuple(elements[index]) {
                scalarTuples = false
            }
            if !oneKind { continue }
            let elementKind: Int
            switch elements[index] {
            case .bool: elementKind = 0
            case .int: elementKind = 1
            case .string: elementKind = 2
            case .enumeration: elementKind = 3
            case .modelValue(let name):
                elementKind = 4
                if let typeByte
                    = typedModelValueTypeByte(name) {
                    if let typedType,
                       typedType != typeByte {
                        oneKind = false
                    }
                    typedType = typeByte
                }
            default:
                oneKind = false
                continue
            }
            if let kind, kind != elementKind {
                oneKind = false
            }
            kind = elementKind
        }
        if oneKind || scalarTuples {
            if elements.count >= 8 {
                ValidatedElementsCache.storeBuffer(elements)
            }
            return
        }
    }
    // Scalar domains validate in one adjacent pass already;
    // the cache is for structured elements, where the walk
    // recurses. The copy is the cache key. A domain-sized
    // list (GameOfLife's 65,536 functions) is validated
    // once and never recurs, so hashing every element
    // into the cache only to miss -- twice, lookup and
    // store -- is pure cost, as with canonicalisation
    // (slice 132).
    let cacheable = elements.count > 1
        && elements.count <= 4096 && elements.contains {
        switch $0 {
        case .dictionary, .array, .set, .optional, .enumeration:
            return true
        default:
            return false
        }
    }
    if cacheable, ValidatedElementsCache.contains(copy elements) {
        if elements.count >= 8 {
            ValidatedElementsCache.storeBuffer(elements)
        }
        return
    }
    // An overridden value (Nat, Any, Seq(S)) does not order
    // against other set elements: {Nat, {1}} cannot normalize.
    if elements.count > 1,
       elements.contains(where: { $0.isInfiniteSet }) {
        // Nat and Int order among themselves ({Int, Nat}
        // normalizes, Nat first); STRING does not order against
        // either, and any other overridden value, or mixing with
        // ordinary elements, does not normalize.
        let allNamed = elements.allSatisfy { element in
            element == .infiniteSet(.nat)
                || element == .infiniteSet(.int)
        }
        if !allNamed {
            throw TLAError.evaluation(
                message: "Attempted to compare an overridden value "
                    + "with another set element")
        }
    }
    // Callers pass a set value's elements, already in
    // canonical order, so adjacent pairs are the pairs
    // canonicalisation would compare; re-sorting the
    // domain on every binder evaluation showed in
    // profiles (MCCRDT's Node binders per successor).
    for index in elements.indices.dropFirst() {
        try checkComparable(elements[index - 1], elements[index])
    }
    if cacheable {
        ValidatedElementsCache.store(copy elements)
    }
    if elements.count >= 8 {
        ValidatedElementsCache.storeBuffer(elements)
    }
}

/// Equality with optional promotion: `pending == 3` and `pending == nil`
/// compare against the wrapped value / nil. Dictionaries compare as
/// functions, independent of entry order.
func valuesEqual(
    _ left: borrowing Value, _ right: borrowing Value
) -> Bool {
    // The same buffer is the same value, without the
    // derived-equality walk over every entry (slice 128).
    if sameValueBuffer(left, right) { return true }
    // Nested switches and index loops, not derived
    // equality plus a tuple switch plus zip: the
    // search paths compare a probe against every
    // candidate, and each of those copied (retained)
    // both values and their elements, then walked
    // them again (slice 132; the right side
    // switches for the same reason, slice 149).
    switch left {
    case .bool(let a):
        switch right {
        case .bool(let b): return a == b
        default: break
        }
    case .int(let a):
        switch right {
        case .int(let b): return a == b
        default: break
        }
    case .string(let a):
        switch right {
        case .string(let b): return a == b
        default: break
        }
    case .modelValue(let a):
        switch right {
        case .modelValue(let b): return a == b
        default: break
        }
    case .enumeration(let typeName, let caseName, let payloads):
        switch right {
        case .enumeration(
            let otherType, let otherCase, let otherPayloads
        ):
            guard typeName == otherType, caseName == otherCase,
                  payloads.count == otherPayloads.count
            else { return false }
            for index in payloads.indices
            where payloads[index].label
                != otherPayloads[index].label
                || payloads[index].value
                    != otherPayloads[index].value {
                return false
            }
            return true
        default:
            break
        }
    case .optional(let wrapped):
        // Optional promotion: compare against the
        // wrapped value; nil equals only nil.
        switch wrapped {
        case .some(let value):
            return valuesEqual(value, right)
        case .none:
            switch right {
            case .optional(.none): return true
            default: return false
            }
        }
    case .dictionary(let leftEntries):
        switch right {
        case .dictionary(let rightEntries):
            guard leftEntries.count == rightEntries.count
            else { return false }
            // Records built the same way carry their
            // entries in the same order; the pairwise
            // pass decides those without a search per
            // entry. Duplicate keys are rejected at
            // construction, so a pairwise match is the
            // match the search below would find.
            var pairwise = true
            for index in leftEntries.indices {
                guard sameValueBuffer(
                    leftEntries[index].key,
                    rightEntries[index].key)
                    || leftEntries[index].key
                        == rightEntries[index].key,
                    valuesEqual(
                        leftEntries[index].value,
                        rightEntries[index].value)
                else {
                    pairwise = false
                    break
                }
            }
            if pairwise { return true }
            for leftIndex in leftEntries.indices {
                var matched = false
                for rightIndex in rightEntries.indices
                where leftEntries[leftIndex].key
                    == rightEntries[rightIndex].key {
                    matched = valuesEqual(
                        leftEntries[leftIndex].value,
                        rightEntries[rightIndex].value)
                    break
                }
                    if !matched { return false }
            }
            return true
        default:
            break
        }
    case .array(let leftElements):
        switch right {
        case .array(let rightElements):
            guard leftElements.count == rightElements.count
            else { return false }
            for index in leftElements.indices
            where !valuesEqual(
                leftElements[index],
                rightElements[index]) {
                return false
            }
            return true
        default:
            break
        }
    case .set(let leftElements):
        switch right {
        case .set(let rightElements):
            // Sets compare as sets, canonicalised.
            let canonicalLeft = canonicalSetElements(leftElements)
            let canonicalRight =
                canonicalSetElements(rightElements)
            guard canonicalLeft.count == canonicalRight.count
            else { return false }
            for index in canonicalLeft.indices
            where !valuesEqual(
                canonicalLeft[index],
                canonicalRight[index]) {
                return false
            }
            return true
        default:
            break
        }
    case .infiniteSet(let set):
        switch right {
        case .infiniteSet(let other):
            return set == other
        default:
            break
        }
    }
    switch right {
    case .optional(.some(let wrapped)):
        return valuesEqual(left, wrapped)
    case .optional(.none):
        return false
    default:
        break
    }
    // A tuple is a function on 1..n, so it equals the
    // dictionary (function) with that domain and the
    // same values: SetToBag's result equals
    // <<1, 1, 1>>, and a record equals the equal
    // string-keyed function (handled above).
    if let leftElements = sequenceElements(of: left),
       let rightElements = sequenceElements(of: right),
       (left.isDictionary != right.isDictionary) {
        guard leftElements.count == rightElements.count
        else { return false }
        for index in leftElements.indices
        where !valuesEqual(
            leftElements[index], rightElements[index]) {
            return false
        }
        return true
    }
    return false
}


/// Wraps a value to its declared type: `pending = 3` stores
/// `.optional(.int(3))`, and dictionary entries wrap to the value type,
/// so state equality and traces do not depend on how a value was written.
func normalized(_ value: Value, as type: ValueType) -> Value {
    switch type {
    case .optional(let wrapped):
        if case .optional(let inner) = value {
            return .optional(inner.map { normalized($0, as: wrapped) })
        }
        return .optional(normalized(value, as: wrapped))
    case .dictionary(_, let valueType, _):
        if case .dictionary(let entries) = value {
            return .dictionary(entries.map {
                DictionaryEntry(key: $0.key, value: normalized($0.value, as: valueType))
            })
        }
        return value
    case .array(let element):
        if case .array(let elements) = value {
            return .array(elements.map { normalized($0, as: element) })
        }
        return value
    case .set(let element):
        switch value {
        case .set(let elements), .array(let elements):
            return .set(canonicalSetElements(elements.map { normalized($0, as: element) }))
        default:
            return value
        }
    case .record(let fields):
        if case .dictionary(let entries) = value {
            return .dictionary(entries.map { entry in
                guard case .string(let name) = entry.key,
                      let field = fields.first(where: { $0.name == name }),
                      let fieldType = field.type
                else { return entry }
                return DictionaryEntry(
                    key: entry.key,
                    value: normalized(entry.value, as: fieldType))
            })
        }
        return value
    case .int, .bool, .string, .enumeration:
        return value
    }
}

/// A ranking expression as the user wrote it, for proof
/// reporting: the DSL and macros frontends carry the term,
/// not its text, so the common shapes are rendered back.
/// Anything else renders as a placeholder; the name is
/// display only and never feeds the proof.
func renderVariantExpression(_ expression: Expr) -> String {
    switch expression.kind {
    case .literal(let value):
        return "\(value)"
    case .identifier(let name):
        return name
    case .memberAccess(let typeName, let caseName):
        return typeName.map { "\($0).\(caseName)" } ?? ".\(caseName)"
    case .unary(let op, let inner):
        let symbol: String
        switch op {
        case .negate: symbol = "-"
        case .not: symbol = "!"
        default: symbol = ""
        }
        return symbol + renderVariantExpression(inner)
    case .binary(let op, let left, let right):
        let symbol: String
        switch op {
        case .add: symbol = "+"
        case .subtract: symbol = "-"
        case .multiply: symbol = "*"
        case .divide, .tlaDivide: symbol = "/"
        case .remainder, .tlaRemainder: symbol = "%"
        default: symbol = "?"
        }
        return "\(renderVariantExpression(left)) \(symbol) "
            + renderVariantExpression(right)
    case .member(let base, let name):
        return "\(renderVariantExpression(base)).\(name)"
    case .index(let base, let key):
        return "\(renderVariantExpression(base))"
            + "[\(renderVariantExpression(key))]"
    case .conditional(let condition, let then, let otherwise):
        return "\(renderVariantExpression(condition)) ? "
            + "\(renderVariantExpression(then)) : "
            + renderVariantExpression(otherwise)
    case .functionCall(let name, let arguments):
        let rendered = arguments.map {
            renderVariantExpression($0.value)
        }.joined(separator: ", ")
        return "\(name)(\(rendered))"
    case .coalesce(let left, let right):
        return "\(renderVariantExpression(left)) ?? "
            + renderVariantExpression(right)
    default:
        return "variant"
    }
}
