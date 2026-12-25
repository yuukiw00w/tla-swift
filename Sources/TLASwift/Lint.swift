/// One `tla lint` diagnostic: a model smell that is decidable
/// from the analysed model alone, without exploring the state
/// space. Every rule is a warning; lint never changes a verdict.
public struct LintDiagnostic: Equatable, Sendable {
    /// The rule identifier, e.g. `unused-variable`.
    public let rule: String
    public let message: String
    /// 1-based source line, when the declaration carries one.
    public let line: Int?
    /// The file the line is in, for a multi-file model.
    public let file: String?

    public init(
        rule: String, message: String, line: Int?,
        file: String? = nil
    ) {
        self.rule = rule
        self.message = message
        self.line = line
        self.file = file
    }
}

/// Statically lints a Swift model: unused variables, constants,
/// helpers, and parameters; actions that only stutter or can
/// never be enabled; a model with nothing checked; liveness
/// without fairness; very wide parameter bounds; duplicate
/// action paths; a trivially true invariant.
///
/// The tla-ts lint-plugin is a code-style plugin for that
/// repository's own TypeScript, not a model linter; this is the
/// model-file analogue. Rules are deliberately conservative:
/// each fires only on a shape that is a mistake or dead weight
/// in essentially every model that contains it, so a clean
/// result needs no suppressions. Parse and semantic errors
/// throw, exactly as `check` throws them.
public func lint(
    source: String,
    moduleName: String,
    files: [String: String] = [:]
) throws(TLAError) -> [LintDiagnostic] {
    try runWithLargeStack { () throws(TLAError) -> [LintDiagnostic] in
        let model = try parseAndAnalyze(
            source: source, moduleName: moduleName, files: files,
            checkAbstract: false, maxStates: 100_000)
        return lintModel(model, frontend: .swift)
    }
}

/// Statically lints a model split over several Swift
/// files, merged as `compile(sources:moduleName:files:)`
/// merges them; each diagnostic names its file.
public func lint(
    sources: [SourceFile],
    moduleName: String,
    files: [String: String] = [:]
) throws(TLAError) -> [LintDiagnostic] {
    try runWithLargeStack { () throws(TLAError) -> [LintDiagnostic] in
        let (model, layout) = try parseAndAnalyze(
            sources: sources, moduleName: moduleName, files: files,
            checkAbstract: false, maxStates: 100_000)
        return lintModel(model, frontend: .swift).map { diagnostic in
            guard let line = diagnostic.line,
                  let place = layout.locate(line) else {
                return diagnostic
            }
            return LintDiagnostic(
                rule: diagnostic.rule, message: diagnostic.message,
                line: place.line, file: place.name)
        }
    }
}

/// Statically lints a TLA+ module (with its `.cfg` text, when
/// given). A subset of the Swift rules applies: TLA+ definitions
/// all lower to helper operators, so `unused-helper`,
/// `unused-constant`, `unused-parameter`,
/// `wide-parameter-bounds`, and `duplicate-action-path` — whose
/// shapes the lowering does not preserve — are not reported for
/// `.tla` input rather than reported wrongly.
public func lintTLA(
    source: String,
    config: String? = nil,
    modules: [String: String] = [:]
) throws(TLAError) -> [LintDiagnostic] {
    try runWithLargeStack { () throws(TLAError) -> [LintDiagnostic] in
        let parsedConfig: TLAConfig?
        if let config {
            parsedConfig = try parseTLAConfig(source: config)
        } else {
            parsedConfig = nil
        }
        let (_, model) = try lowerTLAModule(
            source: source, config: parsedConfig, modules: modules)
        return lintModel(model, frontend: .tla)
    }
}

enum LintFrontend {
    case swift
    case tla
}

func lintModel(
    _ model: AnalyzedModel, frontend: LintFrontend
) -> [LintDiagnostic] {
    var diagnostics: [LintDiagnostic] = []
    func warn(_ rule: String, _ message: String, line: Int? = nil) {
        diagnostics.append(LintDiagnostic(
            rule: rule, message: message,
            line: (line ?? 0) > 0 ? line : nil))
    }

    // Everything the model reads, and every operator it calls.
    var reads: Set<String> = []
    var calls: Set<String> = []
    func collect(_ expression: Expr) {
        collectReads(expression, into: &reads, calls: &calls)
    }
    for variable in model.variables { collect(variable.initial) }
    for constant in model.constants { collect(constant.value) }
    for action in model.actions {
        for path in action.paths {
            for guardExpression in path.guards { collect(guardExpression) }
            for assignment in path.assignments { collect(assignment.value) }
            for binding in path.bindings { collect(binding.value) }
            for constraint in path.primeConstraints { collect(constraint) }
        }
    }
    for invariant in model.invariants { collect(invariant.expression) }
    for analyzedOperator in model.allOperators {
        // The TLA+ frontend keeps Init as an operator; its
        // `spare = 0` conjuncts assign initial values rather
        // than read them, so they must not mark a variable used.
        if frontend == .tla
            && (analyzedOperator.name == "Init"
                || analyzedOperator.name == model.specInitName) {
            continue
        }
        collect(analyzedOperator.expression)
    }
    for refinement in model.refinements {
        for field in refinement.fields { collect(field.expression) }
    }
    if let alias = model.aliasExpression { collect(alias) }

    let checksSomething = !model.invariants.isEmpty
        || !model.temporalProperties.isEmpty
        || !model.actionProperties.isEmpty
        || !model.refinements.isEmpty
        || !model.postconditions.isEmpty
    if !checksSomething && !model.assumeOnly {
        warn(
            "no-invariant",
            "the model checks nothing: no invariant, temporal "
                + "property, action property, or refinement")
    }

    if !model.temporalProperties.isEmpty
        && model.actions.allSatisfy({ $0.fairness == nil })
        && model.formulaFairness.isEmpty
        && model.refinements.isEmpty {
        warn(
            "liveness-without-fairness",
            "a temporal property is checked but no action is "
                + "@fair or @strongFair, so stuttering forever "
                + "is a legal run")
    }

    if model.actions.isEmpty && model.hasNextRelation
        && !model.assumeOnly && !model.variables.isEmpty {
        warn(
            "no-actions",
            "the model has state but no actions, so nothing moves")
    }

    // Variables an action can change (or explicitly keeps, in
    // the TLA+ frontend's UNCHANGED): the rest are constants in
    // effect.
    var assigned: Set<String> = []
    for action in model.actions {
        for path in action.paths {
            for assignment in path.assignments {
                assigned.insert(assignment.name)
            }
            assigned.formUnion(path.unchangedNames)
            for constraint in path.primeConstraints {
                collectPrimed(constraint, into: &assigned)
            }
        }
    }
    for variable in model.variables {
        if !reads.contains(variable.name) {
            warn(
                "unused-variable",
                "state variable '\(variable.name)' is never read",
                line: variable.line)
        }
        // Only for a variable that is read: an unread, unassigned
        // variable is already reported as unused, and one
        // diagnostic per dead declaration is enough.
        if model.hasNextRelation && !assigned.contains(variable.name)
            && reads.contains(variable.name) {
            warn(
                "never-assigned-variable",
                "state variable '\(variable.name)' is never "
                    + "assigned by any action; declare it as a "
                    + "constant if it does not change",
                line: variable.line)
        }
    }

    if frontend == .swift {
        for constant in model.constants
        where !reads.contains(constant.name) {
            warn(
                "unused-constant",
                "constant '\(constant.name)' is never read",
                line: constant.line)
        }

        let entryPoints = Set(model.constraints)
            .union(model.actionProperties)
            .union(model.actionConstraints)
            .union(model.postconditions)
            .union(model.possiblePredicates)
            .union(model.temporalProperties.map(\.name))
            .union(model.temporalProperties.compactMap(\.targetName))
            .union([model.viewName, model.rewardName].compactMap { $0 })
        for analyzedOperator in model.allOperators
        where analyzedOperator.kind == .helper
            || analyzedOperator.kind == .computed {
            if !calls.contains(analyzedOperator.name)
                && !reads.contains(analyzedOperator.name)
                && !entryPoints.contains(analyzedOperator.name) {
                warn(
                    "unused-helper",
                    "'\(analyzedOperator.name)' is never used",
                    line: analyzedOperator.line)
            }
        }
    }

    for action in model.actions {
        if action.paths.allSatisfy({
            $0.assignments.isEmpty && $0.primeConstraints.isEmpty
        }) {
            warn(
                "stuttering-action",
                "action '\(action.name)' assigns nothing on any "
                    + "path, so it only stutters",
                line: action.line)
        } else if action.paths.allSatisfy({ path in
            path.guards.contains { constantBool($0) == false }
        }) {
            warn(
                "never-enabled-action",
                "action '\(action.name)' has a literally false "
                    + "guard on every path, so it can never run",
                line: action.line)
        }

        if frontend == .swift {
            var actionReads: Set<String> = []
            var actionCalls: Set<String> = []
            for path in action.paths {
                for guardExpression in path.guards {
                    collectReads(
                        guardExpression,
                        into: &actionReads, calls: &actionCalls)
                }
                for assignment in path.assignments {
                    collectReads(
                        assignment.value,
                        into: &actionReads, calls: &actionCalls)
                }
                for binding in path.bindings {
                    collectReads(
                        binding.value,
                        into: &actionReads, calls: &actionCalls)
                }
                for constraint in path.primeConstraints {
                    collectReads(
                        constraint,
                        into: &actionReads, calls: &actionCalls)
                }
            }
            for parameter in action.parameters
            where !actionReads.contains(parameter.name) {
                warn(
                    "unused-parameter",
                    "parameter '\(parameter.name)' of action "
                        + "'\(action.name)' is never read",
                    line: parameter.line)
            }

            var combinations = 1
            for parameter in action.parameters {
                let count = parameter.domainOverride?.count
                    ?? parameter.type.domainCount
                combinations = combinations > 10_000
                    ? combinations
                    : combinations * max(count, 1)
            }
            if combinations > 10_000 {
                warn(
                    "wide-parameter-bounds",
                    "action '\(action.name)' enumerates more than "
                        + "10,000 argument combinations per step; "
                        + "narrow a parameter type",
                    line: action.line)
            }

            // Two paths that assign identically: one of the
            // branches is dead weight, or the branch condition
            // was meant to change the outcome.
            // A trapping path (a `while` that hit its
            // unroll cap) assigns like the deepest exit by
            // construction; its crash is not dead weight.
            let outcomes = action.paths
                .filter { path in
                    !path.assignments.isEmpty
                        && !path.guards.contains { guardExpr in
                            if case .trap = guardExpr.kind {
                                return true
                            }
                            return false
                        }
                }
                .map { path in
                    var hasher = Hasher()
                    for assignment in path.assignments {
                        hasher.combine(assignment.name)
                        structuralHash(assignment.value, into: &hasher)
                    }
                    return hasher.finalize()
                }
            if Set(outcomes).count < outcomes.count {
                warn(
                    "duplicate-action-path",
                    "action '\(action.name)' has paths that "
                        + "assign identically",
                    line: action.line)
            }
        }
    }

    for invariant in model.invariants
    where constantBool(invariant.expression) == true {
        warn(
            "trivial-invariant",
            "invariant '\(invariant.name)' is literally true",
            line: invariant.line)
    }

    return diagnostics.sorted {
        (($0.line ?? 0), $0.rule) < (($1.line ?? 0), $1.rule)
    }
}

/// The constant value of a Bool-literal expression, folding
/// `!`, `&&`, and `||` over literals only.
private func constantBool(_ expression: Expr) -> Bool? {
    switch expression.kind {
    case .literal(.bool(let value)):
        return value
    case .unary(.not, let inner):
        return constantBool(inner).map { !$0 }
    case .binary(.and, let left, let right):
        if constantBool(left) == false || constantBool(right) == false {
            return false
        }
        if constantBool(left) == true && constantBool(right) == true {
            return true
        }
        return nil
    case .binary(.or, let left, let right):
        if constantBool(left) == true || constantBool(right) == true {
            return true
        }
        if constantBool(left) == false && constantBool(right) == false {
            return false
        }
        return nil
    default:
        return nil
    }
}

/// Names read by an expression. A primed identifier is a write,
/// not a read; `UNCHANGED x` mentions without reading; a
/// `before.<variable>` step-predicate read counts for the
/// variable. Binder names are collected too — a binder that
/// shadows a state variable can only suppress a warning, which
/// is the safe direction for a linter.
private func collectReads(
    _ expression: Expr,
    into reads: inout Set<String>,
    calls: inout Set<String>
) {
    switch expression.kind {
    case .literal, .memberAccess, .nilLiteral, .trap:
        break
    case .identifier(let name):
        reads.insert(name)
        if let dot = name.firstIndex(of: ".") {
            reads.insert(String(name[name.index(after: dot)...]))
        }
    case .unary(_, let inner), .unwrap(let inner),
         .tail(let inner), .always(let inner),
         .eventually(let inner), .enabled(let inner):
        collectReads(inner, into: &reads, calls: &calls)
    case .binary(_, let left, let right),
         .coalesce(let left, let right),
         .leadsTo(let left, let right),
         .index(let left, let right),
         .tlaIndex(let left, let right),
         .append(let left, let right),
         .setInsert(let left, let right),
         .setRemove(let left, let right),
         .functionSet(let left, let right):
        collectReads(left, into: &reads, calls: &calls)
        collectReads(right, into: &reads, calls: &calls)
    case .dictionaryLiteral(let entries):
        for entry in entries {
            collectReads(entry.key, into: &reads, calls: &calls)
            collectReads(entry.value, into: &reads, calls: &calls)
        }
    case .dictionaryUpdate(let base, let key, let value),
         .arrayUpdate(let base, let key, let value):
        collectReads(base, into: &reads, calls: &calls)
        collectReads(key, into: &reads, calls: &calls)
        collectReads(value, into: &reads, calls: &calls)
    case .arrayLiteral(let elements), .setLiteral(let elements):
        for element in elements {
            collectReads(element, into: &reads, calls: &calls)
        }
    case .tupleLiteral(let elements):
        for element in elements {
            collectReads(element.value, into: &reads, calls: &calls)
        }
    case .member(let base, _):
        collectReads(base, into: &reads, calls: &calls)
    case .allSatisfy(let base, let predicate):
        collectReads(base, into: &reads, calls: &calls)
        collectReads(predicate, into: &reads, calls: &calls)
    case .call(let base, _, let arguments):
        collectReads(base, into: &reads, calls: &calls)
        for argument in arguments {
            collectReads(argument, into: &reads, calls: &calls)
        }
    case .conditional(let condition, let then, let otherwise):
        collectReads(condition, into: &reads, calls: &calls)
        collectReads(then, into: &reads, calls: &calls)
        collectReads(otherwise, into: &reads, calls: &calls)
    case .functionCall(let name, let arguments):
        calls.insert(name)
        for argument in arguments {
            collectReads(argument.value, into: &reads, calls: &calls)
        }
    case .quantified(_, let binders, let body):
        for binder in binders {
            collectReads(binder.domain, into: &reads, calls: &calls)
        }
        collectReads(body, into: &reads, calls: &calls)
    case .setBuilder(let element, let binders, let predicate):
        collectReads(element, into: &reads, calls: &calls)
        for binder in binders {
            collectReads(binder.domain, into: &reads, calls: &calls)
        }
        if let predicate {
            collectReads(predicate, into: &reads, calls: &calls)
        }
    case .functionConstructor(let binders, let body):
        for binder in binders {
            collectReads(binder.domain, into: &reads, calls: &calls)
        }
        collectReads(body, into: &reads, calls: &calls)
    case .recordSet(let fields):
        for field in fields {
            collectReads(field.domain, into: &reads, calls: &calls)
        }
    case .except(let base, let updates):
        collectReads(base, into: &reads, calls: &calls)
        for update in updates {
            for component in update.path {
                if case .key(let key) = component {
                    collectReads(key, into: &reads, calls: &calls)
                }
            }
            collectReads(update.value, into: &reads, calls: &calls)
        }
    case .choose(let binder, let body):
        collectReads(binder.domain, into: &reads, calls: &calls)
        collectReads(body, into: &reads, calls: &calls)
    case .letIn(let bindings, let body):
        for binding in bindings {
            collectReads(binding.value, into: &reads, calls: &calls)
        }
        collectReads(body, into: &reads, calls: &calls)
    case .prime, .unchanged:
        break
    case .actionBox(let body, _, _),
         .actionDiamond(let body, _),
         .fairness(_, _, let body):
        // The subscript names the vars tuple; it mentions the
        // variables without reading them.
        collectReads(body, into: &reads, calls: &calls)
    case .lambda(_, let body), .label(_, let body):
        collectReads(body, into: &reads, calls: &calls)
    case .subexpression(let base, _):
        collectReads(base, into: &reads, calls: &calls)
    case .subexpressionApply(let base, let arguments):
        collectReads(base, into: &reads, calls: &calls)
        for argument in arguments {
            collectReads(argument, into: &reads, calls: &calls)
        }
    case .actionCompose(let left, let right):
        collectReads(left, into: &reads, calls: &calls)
        collectReads(right, into: &reads, calls: &calls)
    case .enumCase(_, _, let arguments):
        for argument in arguments {
            collectReads(argument.value, into: &reads, calls: &calls)
        }
    case .enumPayload(let base, _, _),
         .enumCaseMatch(let base, _, _):
        collectReads(base, into: &reads, calls: &calls)
    }
}

/// Variables written through a prime in a relational conjunct.
private func collectPrimed(
    _ expression: Expr, into assigned: inout Set<String>
) {
    switch expression.kind {
    case .prime(let inner):
        if case .identifier(let name) = inner.kind {
            assigned.insert(name)
        }
    case .unary(_, let inner), .unwrap(let inner),
         .tail(let inner), .always(let inner),
         .eventually(let inner), .enabled(let inner),
         .unchanged(let inner):
        collectPrimed(inner, into: &assigned)
    case .binary(_, let left, let right),
         .coalesce(let left, let right),
         .leadsTo(let left, let right),
         .index(let left, let right),
         .tlaIndex(let left, let right),
         .append(let left, let right),
         .setInsert(let left, let right),
         .setRemove(let left, let right),
         .functionSet(let left, let right):
        collectPrimed(left, into: &assigned)
        collectPrimed(right, into: &assigned)
    case .conditional(let condition, let then, let otherwise):
        collectPrimed(condition, into: &assigned)
        collectPrimed(then, into: &assigned)
        collectPrimed(otherwise, into: &assigned)
    case .functionCall(_, let arguments):
        for argument in arguments {
            collectPrimed(argument.value, into: &assigned)
        }
    case .quantified(_, _, let body),
         .functionConstructor(_, let body),
         .choose(_, let body), .letIn(_, let body),
         .lambda(_, let body), .label(_, let body):
        collectPrimed(body, into: &assigned)
    case .setBuilder(let element, _, let predicate):
        collectPrimed(element, into: &assigned)
        if let predicate { collectPrimed(predicate, into: &assigned) }
    case .dictionaryLiteral(let entries):
        for entry in entries {
            collectPrimed(entry.key, into: &assigned)
            collectPrimed(entry.value, into: &assigned)
        }
    case .dictionaryUpdate(let base, let key, let value),
         .arrayUpdate(let base, let key, let value):
        collectPrimed(base, into: &assigned)
        collectPrimed(key, into: &assigned)
        collectPrimed(value, into: &assigned)
    case .arrayLiteral(let elements), .setLiteral(let elements):
        for element in elements { collectPrimed(element, into: &assigned) }
    case .tupleLiteral(let elements):
        for element in elements { collectPrimed(element.value, into: &assigned) }
    case .member(let base, _), .subexpression(let base, _):
        collectPrimed(base, into: &assigned)
    case .subexpressionApply(let base, let arguments):
        collectPrimed(base, into: &assigned)
        for argument in arguments {
            collectPrimed(argument, into: &assigned)
        }
    case .actionCompose(let left, let right):
        collectPrimed(left, into: &assigned)
        collectPrimed(right, into: &assigned)
    case .allSatisfy(let base, let predicate):
        collectPrimed(base, into: &assigned)
        collectPrimed(predicate, into: &assigned)
    case .call(let base, _, let arguments):
        collectPrimed(base, into: &assigned)
        for argument in arguments { collectPrimed(argument, into: &assigned) }
    case .recordSet(let fields):
        for field in fields { collectPrimed(field.domain, into: &assigned) }
    case .except(let base, let updates):
        collectPrimed(base, into: &assigned)
        for update in updates {
            collectPrimed(update.value, into: &assigned)
        }
    case .actionBox(let body, _, _), .actionDiamond(let body, _),
         .fairness(_, _, let body):
        collectPrimed(body, into: &assigned)
    case .enumCase(_, _, let arguments):
        for argument in arguments {
            collectPrimed(argument.value, into: &assigned)
        }
    case .enumPayload(let base, _, _),
         .enumCaseMatch(let base, _, _):
        collectPrimed(base, into: &assigned)
    case .literal, .identifier, .memberAccess, .nilLiteral, .trap:
        break
    }
}

/// A structural hash of an expression, ignoring source
/// lines: two assignment right-hand sides written on
/// different lines are the same outcome. A `while` loop's
/// unrolled assignment expressions grow with the exit
/// depth, so this is a plain recursive walk: reflection
/// over every node (the previous implementation) cost
/// seconds on a draining loop's hundred paths.
private func structuralHash(_ expression: Expr, into hasher: inout Hasher) {
    func hash(_ expr: Expr) { structuralHash(expr, into: &hasher) }
    func hashAll(_ exprs: [Expr]) {
        hasher.combine(exprs.count)
        for expr in exprs { hash(expr) }
    }
    func hashBinders(_ binders: [TLABinder]) {
        hasher.combine(binders.count)
        for binder in binders {
            hasher.combine(binder.name)
            hasher.combine(binder.tupleNames)
            hash(binder.domain)
        }
    }
    switch expression.kind {
    case .literal(let value):
        hasher.combine(0)
        hasher.combine(value)
    case .identifier(let name):
        hasher.combine(1)
        hasher.combine(name)
    case .memberAccess(let typeName, let caseName):
        hasher.combine(2)
        hasher.combine(typeName)
        hasher.combine(caseName)
    case .unary(let op, let inner):
        hasher.combine(3)
        hasher.combine(op)
        hash(inner)
    case .binary(let op, let left, let right):
        hasher.combine(4)
        hasher.combine(op)
        hash(left)
        hash(right)
    case .dictionaryLiteral(let entries):
        hasher.combine(5)
        hasher.combine(entries.count)
        for entry in entries {
            hash(entry.key)
            hash(entry.value)
        }
    case .index(let base, let key):
        hasher.combine(6)
        hash(base)
        hash(key)
    case .dictionaryUpdate(let base, let key, let value):
        hasher.combine(7)
        hash(base)
        hash(key)
        hash(value)
    case .nilLiteral:
        hasher.combine(8)
    case .coalesce(let left, let right):
        hasher.combine(9)
        hash(left)
        hash(right)
    case .unwrap(let inner):
        hasher.combine(10)
        hash(inner)
    case .arrayLiteral(let elements):
        hasher.combine(11)
        hashAll(elements)
    case .setLiteral(let elements):
        hasher.combine(12)
        hashAll(elements)
    case .tupleLiteral(let elements):
        hasher.combine(43)
        hasher.combine(elements.count)
        for element in elements {
            hasher.combine(element.label)
            hash(element.value)
        }
    case .member(let base, let name):
        hasher.combine(13)
        hash(base)
        hasher.combine(name)
    case .call(let base, let method, let arguments):
        hasher.combine(14)
        hash(base)
        hasher.combine(method)
        hashAll(arguments)
    case .allSatisfy(let base, let predicate):
        hasher.combine(15)
        hash(base)
        hash(predicate)
    case .append(let base, let element):
        hasher.combine(16)
        hash(base)
        hash(element)
    case .tail(let base):
        hasher.combine(17)
        hash(base)
    case .arrayUpdate(let base, let index, let value):
        hasher.combine(18)
        hash(base)
        hash(index)
        hash(value)
    case .setInsert(let base, let element):
        hasher.combine(19)
        hash(base)
        hash(element)
    case .setRemove(let base, let element):
        hasher.combine(20)
        hash(base)
        hash(element)
    case .conditional(let condition, let then, let otherwise):
        hasher.combine(21)
        hash(condition)
        hash(then)
        hash(otherwise)
    case .functionCall(let name, let arguments):
        hasher.combine(22)
        hasher.combine(name)
        hasher.combine(arguments.count)
        for argument in arguments {
            hasher.combine(argument.label)
            hash(argument.value)
        }
    case .quantified(let isUniversal, let binders, let body):
        hasher.combine(23)
        hasher.combine(isUniversal)
        hashBinders(binders)
        hash(body)
    case .setBuilder(let element, let binders, let predicate):
        hasher.combine(24)
        hash(element)
        hashBinders(binders)
        hasher.combine(predicate != nil)
        if let predicate { hash(predicate) }
    case .functionConstructor(let binders, let body):
        hasher.combine(25)
        hashBinders(binders)
        hash(body)
    case .functionSet(let domain, let codomain):
        hasher.combine(26)
        hash(domain)
        hash(codomain)
    case .recordSet(let fields):
        hasher.combine(27)
        hasher.combine(fields.count)
        for field in fields {
            hasher.combine(field.name)
            hash(field.domain)
        }
    case .except(let base, let updates):
        hasher.combine(28)
        hash(base)
        hasher.combine(updates.count)
        for update in updates {
            hasher.combine(update.path.count)
            for component in update.path {
                switch component {
                case .key(let key):
                    hasher.combine(0)
                    hash(key)
                case .field(let name):
                    hasher.combine(1)
                    hasher.combine(name)
                }
            }
            hash(update.value)
        }
    case .tlaIndex(let base, let key):
        hasher.combine(29)
        hash(base)
        hash(key)
    case .choose(let binder, let body):
        hasher.combine(30)
        hashBinders([binder])
        hash(body)
    case .letIn(let bindings, let body):
        hasher.combine(31)
        hasher.combine(bindings.count)
        for binding in bindings {
            hasher.combine(binding.name)
            hasher.combine(binding.parameters)
            hasher.combine(
                binding.operatorParameters
                    .sorted { $0.key < $1.key }
                    .map { "\($0.key)/\($0.value)" })
            hash(binding.value)
        }
        hash(body)
    case .prime(let inner):
        hasher.combine(32)
        hash(inner)
    case .unchanged(let inner):
        hasher.combine(33)
        hash(inner)
    case .always(let inner):
        hasher.combine(34)
        hash(inner)
    case .eventually(let inner):
        hasher.combine(35)
        hash(inner)
    case .leadsTo(let left, let right):
        hasher.combine(36)
        hash(left)
        hash(right)
    case .actionBox(let body, let subscriptExpr, let isAlways):
        hasher.combine(37)
        hash(body)
        hash(subscriptExpr)
        hasher.combine(isAlways)
    case .actionDiamond(let body, let subscriptExpr):
        hasher.combine(38)
        hash(body)
        hash(subscriptExpr)
    case .fairness(let isStrong, let subscriptExpr, let action):
        hasher.combine(39)
        hasher.combine(isStrong)
        hash(subscriptExpr)
        hash(action)
    case .enabled(let inner):
        hasher.combine(40)
        hash(inner)
    case .trap(let message):
        hasher.combine(41)
        hasher.combine(message)
    case .lambda(let parameters, let body):
        hasher.combine(42)
        hasher.combine(parameters)
        hash(body)
    case .label(let name, let body):
        hasher.combine(43)
        hasher.combine(name)
        hash(body)
    case .subexpression(let base, let selector):
        hasher.combine(44)
        hash(base)
        hasher.combine(selector)
    case .subexpressionApply(let base, let arguments):
        hasher.combine(48)
        hash(base)
        hasher.combine(arguments.count)
        for argument in arguments { hash(argument) }
    case .actionCompose(let left, let right):
        hasher.combine(49)
        hash(left)
        hash(right)
    case .enumCase(let typeName, let caseName, let arguments):
        hasher.combine(45)
        hasher.combine(typeName)
        hasher.combine(caseName)
        hasher.combine(arguments.count)
        for argument in arguments {
            hasher.combine(argument.label)
            hash(argument.value)
        }
    case .enumPayload(let base, let caseName, let index):
        hasher.combine(46)
        hash(base)
        hasher.combine(caseName)
        hasher.combine(index)
    case .enumCaseMatch(let subject, let typeName, let caseName):
        hasher.combine(47)
        hash(subject)
        hasher.combine(typeName)
        hasher.combine(caseName)
    }
}
