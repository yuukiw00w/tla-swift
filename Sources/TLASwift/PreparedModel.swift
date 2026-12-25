/// Preparing a model for checking: constant folding and small
/// operator inlining, done once before the search so the
/// tree-walking evaluator does not redo the same work in every
/// state. `Messages == [kind : {"prepared"}, from : Participants]
/// \cup ...` was rebuilt for every TypeOK check (282,251 times in
/// the two-phase commit benchmark), `Seats == 0..(Count - 1)` for
/// every invariant and binder domain, and `Right(seat)` paid a
/// dictionary copy per call. The prepared model is only for
/// checking: code generation still sees the model as written, so
/// the generated TLA+ is unchanged.
///
/// The rewriting is conservative, because it must not change a
/// verdict, a trace, or an error:
///
/// - A constant operator folds to its value only when its body is
///   closed over constants (and other folded operators), pure
///   (nothing that can observe or mutate the TLC runtime, print,
///   or touch the file system, transitively), and evaluates
///   successfully at preparation time. A failing or impure
///   definition is left alone, so its error or side effect still
///   happens at the use site, exactly as often as before.
/// - A set literal folds only when its elements are literals of
///   one scalar kind: membership in `{"a", 1}` searches in source
///   order in TLC, and a canonical set value would compare the
///   probe against `1` first. Function/record sets, function
///   constructors, and `\cap` / `\` never fold to a set value,
///   for the same membership-semantics reason. A set builder
///   folds only when it is closed over constants (below) and
///   its value's elements pairwise compare.
/// - Closedness is modulo the binder/parameter names in scope,
///   so a quantified formula or set builder over constants is
///   closed as a whole. A subexpression under a binder is
///   never folded by evaluating it in the constant
///   environment: a binder may shadow a constant of the same
///   name (Paxos' `\A v1, v2 \in Value : ... => v1 = v2`,
///   where v1 and v2 are also model values), and the constant
///   environment would read the model values, not the
///   binder's.
/// - A small scalar operator inlines only at literal arguments
///   or identifiers that are plain environment reads (a binder,
///   parameter, state variable, or constant), with no capture
///   by a binder in its body, no recursion cycle, and no impure
///   or control construct in its body. A LET-bound or
///   definition-name argument is not a plain read: it evaluates
///   lazily from its definition, whose free names a binder in
///   the callee body could capture after substitution. Argument
///   evaluation is then a plain read, so TLC's lazy-argument
///   error deferral is preserved.
/// - Shadowing is tracked: a binder, LET definition, or operator
///   parameter that shadows a name blocks folding and inlining
///   under it, and lambda bodies are left entirely alone (their
///   captured names resolve in an unknown call environment).

/// Names whose evaluation can observe or mutate run-global
/// state, print, or touch the file system, plus the random and
/// assertion operators whose evaluation timing is observable.
/// The parallel search's list (Checker.swift) plus these.
private let preparationImpureNames: Set<String> = [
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

private func plainName(_ name: String) -> String {
    name.split(separator: "!").last.map(String.init) ?? name
}

private func valueNodeCount(_ value: Value, cap: Int) -> Int {
    switch value {
    case .dictionary(let entries):
        var count = 1
        for entry in entries {
            count += valueNodeCount(entry.key, cap: cap)
            count += valueNodeCount(entry.value, cap: cap)
            if count > cap { return count }
        }
        return count
    case .array(let elements), .set(let elements):
        var count = 1
        for element in elements {
            count += valueNodeCount(element, cap: cap)
            if count > cap { return count }
        }
        return count
    case .optional(let wrapped):
        return 1 + (wrapped.map { valueNodeCount($0, cap: cap) } ?? 0)
    case .infiniteSet(let set):
        switch set {
        case .seq(let inner), .subset(let inner):
            return 1 + valueNodeCount(inner, cap: cap)
        case .functionSet(let domain, let codomain):
            return 1 + valueNodeCount(domain, cap: cap)
                + valueNodeCount(codomain, cap: cap)
        case .recordSet(let fields):
            return 1 + fields.reduce(0) {
                $0 + valueNodeCount($1.value, cap: cap)
            }
        case .product(let parts), .union(let parts),
             .intersection(let parts):
            return 1 + parts.reduce(0) {
                $0 + valueNodeCount($1, cap: cap)
            }
        case .difference(let left, let right):
            return 1 + valueNodeCount(left, cap: cap)
                + valueNodeCount(right, cap: cap)
        case .nat, .int, .string, .interval, .any:
            return 1
        }
    case .enumeration(_, _, let payloads):
        return 1 + payloads.reduce(0) {
            $0 + valueNodeCount($1.value, cap: cap)
        }
    case .int, .bool, .string, .modelValue:
        return 1
    }
}

/// Folding a set value into a literal changes membership search
/// to canonical order. That is only verdict-preserving when the
/// elements pairwise compare: `1 \in UNION {1..2, {"a"}}` fails
/// in TLC because the smaller member set is asked first and the
/// probe does not compare with "a", while the folded set
/// {1, 2, "a"} would find 1 first.
private func foldPreservesMembership(_ value: Value) -> Bool {
    guard case .set(let elements) = value else { return true }
    return (try? validateComparableElements(elements)) != nil
}

private final class ModelRewriter {
    let model: AnalyzedModel
    let operatorsByName: OperatorTable
    let variableNames: [String]
    /// Operators whose bodies depend only on their parameters,
    /// constants, and folded constant operators.
    private(set) var closedOperators: Set<String> = []
    /// Parameterless closed operators, folded to their value.
    private(set) var constantOperatorValues: [String: Value] = [:]
    private var inlineBudget = 512

    init(model: AnalyzedModel) {
        self.model = model
        operatorsByName = model.operatorTable
        variableNames = model.variables.map(\.name)
        computeClosedOperators()
    }

    // MARK: Closedness

    /// Whether the expression's value depends only on constants
    /// (given the value-bound names in scope), with no observable
    /// side effect. Evaluation in the constant environment then
    /// decides the fold; a failure there simply does not fold.
    func isClosedConstant(
        _ expression: Expr, bound: Set<String>,
        operatorShadow: Set<String>
    ) -> Bool {
        switch expression.kind {
        case .literal, .nilLiteral, .memberAccess:
            return true
        case .identifier(let name):
            // A binder/parameter read is closed modulo
            // that binding: the enclosing quantified /
            // set-builder / operator form decides.
            if bound.contains(name) { return true }
            // A LET binding shadows a constant or a folded
            // operator of the same name.
            if operatorShadow.contains(name) { return false }
            if model.constantValues[name] != nil { return true }
            if constantOperatorValues[name] != nil {
                return true
            }
            return ["Nat", "Int", "STRING", "Any", "ANY", "EmptyBag",
                "IOEnv"]
                .contains(name)
                && operatorsByName[name] == nil
        case .functionCall(let name, let arguments):
            let plain = plainName(name)
            if preparationImpureNames.contains(plain) { return false }
            if plain == "Seq" { return false }
            if operatorShadow.contains(name) { return false }
            // A call of a binder/parameter-bound name is
            // not a definition call.
            if bound.contains(name) { return false }
            if operatorsByName[name] != nil,
               !closedOperators.contains(name) {
                return false
            }
            return arguments.allSatisfy {
                isClosedConstant(
                    $0.value, bound: bound,
                    operatorShadow: operatorShadow)
            }
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            return binders.allSatisfy {
                isClosedConstant(
                    $0.domain, bound: bound,
                    operatorShadow: operatorShadow)
            } && isClosedConstant(
                body,
                bound: bound.union(binders.flatMap(\.boundNames)),
                operatorShadow: operatorShadow)
        case .setBuilder(let element, let binders, let predicate):
            let inner = bound.union(binders.flatMap(\.boundNames))
            return binders.allSatisfy {
                isClosedConstant(
                    $0.domain, bound: bound,
                    operatorShadow: operatorShadow)
            } && isClosedConstant(
                element, bound: inner, operatorShadow: operatorShadow)
                && (predicate.map {
                    isClosedConstant(
                        $0, bound: inner,
                        operatorShadow: operatorShadow)
                } ?? true)
        case .choose(let binder, let body):
            return isClosedConstant(
                binder.domain, bound: bound,
                operatorShadow: operatorShadow)
                && isClosedConstant(
                    body, bound: bound.union(binder.boundNames),
                    operatorShadow: operatorShadow)
        case .letIn(let bindings, let body):
            let shadow = operatorShadow.union(bindings.map(\.name))
            return bindings.allSatisfy { binding in
                isClosedConstant(
                    binding.value,
                    bound: bound.union(binding.parameters),
                    operatorShadow: shadow)
            } && isClosedConstant(
                body, bound: bound, operatorShadow: shadow)
        case .except(let base, let updates):
            return isClosedConstant(
                base, bound: bound, operatorShadow: operatorShadow)
                && updates.allSatisfy { update in
                    update.path.allSatisfy { component in
                        switch component {
                        case .key(let key):
                            return isClosedConstant(
                                key, bound: bound,
                                operatorShadow: operatorShadow)
                        case .field:
                            return true
                        }
                    } && isClosedConstant(
                        update.value, bound: bound.union(["@"]),
                        operatorShadow: operatorShadow)
                }
        case .lambda, .enabled, .prime, .unchanged, .always,
             .eventually, .leadsTo, .actionBox, .actionDiamond,
             .fairness, .subexpression, .subexpressionApply,
             .actionCompose, .trap:
            return false
        default:
            return expressionChildren(of: expression).allSatisfy {
                isClosedConstant(
                    $0, bound: bound, operatorShadow: operatorShadow)
            }
        }
    }

    /// Whether folding this operator's value into a literal at
    /// its use sites preserves membership semantics (see the
    /// file header).
    private func topLevelFoldable(_ expression: Expr) -> Bool {
        switch expression.kind {
        case .functionConstructor, .setBuilder, .functionSet,
             .recordSet, .lambda:
            return false
        case .binary(.intersect, _, _), .binary(.setMinus, _, _):
            return false
        case .setLiteral(let elements):
            return sameScalarKindLiterals(elements)
        case .conditional(_, let thenExpr, let elseExpr):
            return topLevelFoldable(thenExpr)
                && topLevelFoldable(elseExpr)
        case .label(_, let body):
            return topLevelFoldable(body)
        default:
            return true
        }
    }

    private func sameScalarKindLiterals(_ elements: [Expr]) -> Bool {
        var kind: String?
        for element in elements {
            guard case .literal(let value) = element.kind else {
                return false
            }
            let elementKind: String
            switch value {
            case .int: elementKind = "int"
            case .bool: elementKind = "bool"
            case .string: elementKind = "string"
            case .modelValue: elementKind = "model"
            default: return false
            }
            if let kind, kind != elementKind { return false }
            kind = elementKind
        }
        return true
    }

    private func computeClosedOperators() {
        var dead: Set<String> = []
        var changed = true
        while changed {
            changed = false
            for analyzedOperator in model.allOperators
            where !closedOperators.contains(analyzedOperator.name)
                && !dead.contains(analyzedOperator.name) {
                guard analyzedOperator.operatorParameters.isEmpty else {
                    dead.insert(analyzedOperator.name)
                    continue
                }
                let bound = Set(analyzedOperator.parameters.map(\.name))
                guard isClosedConstant(
                    analyzedOperator.expression, bound: bound,
                    operatorShadow: [])
                else { continue }
                if analyzedOperator.parameters.isEmpty,
                   topLevelFoldable(analyzedOperator.expression) {
                    // Evaluate once, here. A failure (or a huge
                    // value) leaves the operator unfolded and its
                    // dependents unclosed, as if it were not
                    // constant at all.
                    guard let value = try? evaluate(
                        analyzedOperator.expression,
                        environment: Environment(model.constantValues),
                        operators: operatorsByName,
                        variables: variableNames),
                        valueNodeCount(value, cap: 100_000) <= 100_000,
                        foldPreservesMembership(value)
                    else {
                        dead.insert(analyzedOperator.name)
                        continue
                    }
                    constantOperatorValues[analyzedOperator.name] = value
                }
                closedOperators.insert(analyzedOperator.name)
                changed = true
            }
        }
    }

    // MARK: Rewriting

    func rewrite(
        _ expression: Expr, bound: Set<String>,
        operatorShadow: Set<String>, inlineStack: Set<String> = []
    ) -> Expr {
        rewriteClosed(
            expression, bound: bound,
            operatorShadow: operatorShadow,
            inlineStack: inlineStack).expr
    }

    /// Rewrites and reports whether the result is a closed
    /// constant (see `isClosedConstant`), combined bottom-up
    /// from the children. Deciding that by rescanning the
    /// subtree at every node, as `foldAttempt` once did, is
    /// quadratic on the large trees a `while` loop's
    /// unrolling produces.
    private func rewriteClosed(
        _ expression: Expr, bound: Set<String>,
        operatorShadow: Set<String>, inlineStack: Set<String> = []
    ) -> (expr: Expr, closed: Bool) {
        // Inline a small scalar operator at identifier / literal
        // arguments, then rewrite the substituted body.
        if case .functionCall(let name, let arguments) = expression.kind,
           let inlined = inlineCall(
               name: name, arguments: arguments, bound: bound,
               operatorShadow: operatorShadow,
               inlineStack: inlineStack) {
            return rewriteClosed(
                inlined, bound: bound, operatorShadow: operatorShadow,
                inlineStack: inlineStack.union([name]))
        }

        let rewritten: Expr
        let closed: Bool
        switch expression.kind {
        case .literal, .memberAccess, .nilLiteral:
            return (expression, true)
        case .trap, .lambda, .enabled, .prime, .unchanged,
             .always, .eventually, .leadsTo, .actionBox,
             .actionDiamond, .fairness, .subexpression,
             .subexpressionApply, .actionCompose:
            return (expression, false)
        case .identifier(let name):
            if bound.contains(name) { return (expression, true) }
            // A LET binding shadows a constant or a folded
            // operator of the same name.
            if operatorShadow.contains(name) {
                return (expression, false)
            }
            if let value = model.constantValues[name] {
                return (Expr(.literal(value), line: expression.line, column: expression.column), true)
            }
            if let value = constantOperatorValues[name] {
                return (Expr(.literal(value), line: expression.line, column: expression.column), true)
            }
            return (
                expression,
                isClosedConstant(
                    expression, bound: bound,
                    operatorShadow: operatorShadow))
        case .conditional(let condition, let thenExpr, let elseExpr):
            let rewrittenCondition = rewriteClosed(
                condition, bound: bound, operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            if case .literal(.bool(let holds)) = rewrittenCondition.expr.kind {
                return rewriteClosed(
                    holds ? thenExpr : elseExpr, bound: bound,
                    operatorShadow: operatorShadow,
                    inlineStack: inlineStack)
            }
            let rewrittenThen = rewriteClosed(
                thenExpr, bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            let rewrittenElse = rewriteClosed(
                elseExpr, bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            rewritten = Expr(
                .conditional(
                    condition: rewrittenCondition.expr,
                    then: rewrittenThen.expr,
                    else: rewrittenElse.expr),
                line: expression.line, column: expression.column)
            closed = rewrittenCondition.closed
                && rewrittenThen.closed && rewrittenElse.closed
        case .binary(let binaryOperator, let left, let right):
            let rewrittenLeft = rewriteClosed(
                left, bound: bound, operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            // Deciding boolean literal: the right side's
            // evaluation is skipped or required exactly as the
            // short-circuit reading does.
            if case .literal(.bool(let holds)) = rewrittenLeft.expr.kind {
                switch (binaryOperator, holds) {
                case (.and, false), (.or, true), (.implies, false):
                    return (
                        Expr(
                            .literal(.bool(binaryOperator != .and)),
                            line: expression.line, column: expression.column),
                        true)
                case (.and, true), (.or, false), (.implies, true):
                    return rewriteClosed(
                        right, bound: bound,
                        operatorShadow: operatorShadow,
                        inlineStack: inlineStack)
                default:
                    break
                }
            }
            let rewrittenRight = rewriteClosed(
                right, bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            rewritten = Expr(
                .binary(
                    binaryOperator, rewrittenLeft.expr,
                    rewrittenRight.expr),
                line: expression.line, column: expression.column)
            closed = rewrittenLeft.closed && rewrittenRight.closed
        case .quantified(let isUniversal, let binders, let body):
            let rewrittenBinders = rewriteBindersClosed(
                binders, bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            let rewrittenBody = rewriteClosed(
                body,
                bound: bound.union(binders.flatMap(\.boundNames)),
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            rewritten = Expr(
                .quantified(
                    isUniversal: isUniversal,
                    binders: rewrittenBinders.binders,
                    body: rewrittenBody.expr),
                line: expression.line, column: expression.column)
            closed = rewrittenBinders.closed && rewrittenBody.closed
        case .setBuilder(let element, let binders, let predicate):
            let inner = bound.union(binders.flatMap(\.boundNames))
            let rewrittenBinders = rewriteBindersClosed(
                binders, bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            let rewrittenElement = rewriteClosed(
                element, bound: inner,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            let rewrittenPredicate = predicate.map {
                rewriteClosed(
                    $0, bound: inner,
                    operatorShadow: operatorShadow,
                    inlineStack: inlineStack)
            }
            let setBuilderClosed = rewrittenBinders.closed
                && rewrittenElement.closed
                && (rewrittenPredicate?.closed ?? true)
            let setBuilderExpr = Expr(
                .setBuilder(
                    element: rewrittenElement.expr,
                    binders: rewrittenBinders.binders,
                    predicate: rewrittenPredicate?.expr),
                line: expression.line, column: expression.column)
            return (
                foldAttempt(
                    setBuilderExpr, closed: setBuilderClosed,
                    bound: bound, operatorShadow: operatorShadow),
                setBuilderClosed)
        case .functionConstructor(let binders, let body):
            let rewrittenBinders = rewriteBindersClosed(
                binders, bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            let rewrittenBody = rewriteClosed(
                body,
                bound: bound.union(binders.flatMap(\.boundNames)),
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            return (
                Expr(
                    .functionConstructor(
                        binders: rewrittenBinders.binders,
                        body: rewrittenBody.expr),
                    line: expression.line, column: expression.column),
                rewrittenBinders.closed && rewrittenBody.closed)
        case .choose(let binder, let body):
            let rewrittenBinders = rewriteBindersClosed(
                [binder], bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            let rewrittenBody = rewriteClosed(
                body, bound: bound.union(binder.boundNames),
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            rewritten = Expr(
                .choose(
                    binder: rewrittenBinders.binders[0],
                    body: rewrittenBody.expr),
                line: expression.line, column: expression.column)
            closed = rewrittenBinders.closed && rewrittenBody.closed
        case .letIn(let bindings, let body):
            let shadow = operatorShadow.union(bindings.map(\.name))
            var bindingsClosed = true
            let rewrittenBindings = bindings.map { binding in
                let rewrittenValue = rewriteClosed(
                    binding.value,
                    bound: bound.union(binding.parameters),
                    operatorShadow: shadow,
                    inlineStack: inlineStack)
                bindingsClosed = bindingsClosed && rewrittenValue.closed
                return TLALetBinding(
                    name: binding.name,
                    parameters: binding.parameters,
                    value: rewrittenValue.expr,
                    operatorParameters: binding.operatorParameters)
            }
            let rewrittenBody = rewriteClosed(
                body, bound: bound, operatorShadow: shadow,
                inlineStack: inlineStack)
            return (
                Expr(
                    .letIn(
                        bindings: rewrittenBindings,
                        body: rewrittenBody.expr),
                    line: expression.line, column: expression.column),
                bindingsClosed && rewrittenBody.closed)
        case .except(let base, let updates):
            let rewrittenBase = rewriteClosed(
                base, bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            var updatesClosed = true
            let rewrittenUpdates = updates.map { update in
                let rewrittenPath = update.path.map { component in
                    switch component {
                    case .key(let key):
                        let rewrittenKey = rewriteClosed(
                            key, bound: bound,
                            operatorShadow: operatorShadow,
                            inlineStack: inlineStack)
                        updatesClosed = updatesClosed
                            && rewrittenKey.closed
                        return TLAExceptUpdate.Component.key(
                            rewrittenKey.expr)
                    case .field:
                        return component
                    }
                }
                let rewrittenValue = rewriteClosed(
                    update.value, bound: bound.union(["@"]),
                    operatorShadow: operatorShadow,
                    inlineStack: inlineStack)
                updatesClosed = updatesClosed && rewrittenValue.closed
                return TLAExceptUpdate(
                    path: rewrittenPath, value: rewrittenValue.expr)
            }
            rewritten = Expr(
                .except(
                    base: rewrittenBase.expr,
                    updates: rewrittenUpdates),
                line: expression.line, column: expression.column)
            closed = rewrittenBase.closed && updatesClosed
        case .functionSet(let domain, let codomain):
            let rewrittenDomain = rewriteClosed(
                domain, bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            let rewrittenCodomain = rewriteClosed(
                codomain, bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            return (
                Expr(
                    .functionSet(
                        domain: rewrittenDomain.expr,
                        codomain: rewrittenCodomain.expr),
                    line: expression.line, column: expression.column),
                rewrittenDomain.closed && rewrittenCodomain.closed)
        case .recordSet(let fields):
            var fieldsClosed = true
            let rewrittenFields = fields.map { field in
                let rewrittenDomain = rewriteClosed(
                    field.domain, bound: bound,
                    operatorShadow: operatorShadow,
                    inlineStack: inlineStack)
                fieldsClosed = fieldsClosed && rewrittenDomain.closed
                return TLARecordField(
                    name: field.name, domain: rewrittenDomain.expr)
            }
            return (
                Expr(
                    .recordSet(fields: rewrittenFields),
                    line: expression.line, column: expression.column),
                fieldsClosed)
        case .label(let name, let body):
            let rewrittenBody = rewriteClosed(
                body, bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            rewritten = Expr(
                .label(name: name, body: rewrittenBody.expr),
                line: expression.line, column: expression.column)
            closed = rewrittenBody.closed
        default:
            let rewrittenChildren = rewriteChildrenClosed(
                expression, bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            rewritten = rewrittenChildren.expr
            closed = rewrittenChildren.closed
        }
        return (
            foldAttempt(
                rewritten, closed: closed, bound: bound,
                operatorShadow: operatorShadow),
            closed)
    }

    private func rewriteBindersClosed(
        _ binders: [TLABinder], bound: Set<String>,
        operatorShadow: Set<String>, inlineStack: Set<String>
    ) -> (binders: [TLABinder], closed: Bool) {
        var closed = true
        let rewritten = binders.map { binder in
            let domain = rewriteClosed(
                binder.domain, bound: bound,
                operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            closed = closed && domain.closed
            return TLABinder(
                name: binder.name, domain: domain.expr,
                tupleNames: binder.tupleNames)
        }
        return (rewritten, closed)
    }

    /// The remaining expression kinds, whose children all live
    /// in the same scope.
    private func rewriteChildrenClosed(
        _ expression: Expr, bound: Set<String>,
        operatorShadow: Set<String>, inlineStack: Set<String>
    ) -> (expr: Expr, closed: Bool) {
        var closed = true
        func child(_ expr: Expr) -> Expr {
            let rewritten = rewriteClosed(
                expr, bound: bound, operatorShadow: operatorShadow,
                inlineStack: inlineStack)
            closed = closed && rewritten.closed
            return rewritten.expr
        }
        switch expression.kind {
        case .unary(let unaryOperator, let inner):
            return (Expr(
                .unary(unaryOperator, child(inner)),
                line: expression.line, column: expression.column), closed)
        case .dictionaryLiteral(let entries):
            return (Expr(
                .dictionaryLiteral(entries.map {
                    DictionaryLiteralEntry(
                        key: child($0.key), value: child($0.value))
                }),
                line: expression.line, column: expression.column), closed)
        case .index(let base, let key):
            return (Expr(
                .index(base: child(base), key: child(key)),
                line: expression.line, column: expression.column), closed)
        case .dictionaryUpdate(let base, let key, let value):
            return (Expr(
                .dictionaryUpdate(
                    base: child(base), key: child(key),
                    value: child(value)),
                line: expression.line, column: expression.column), closed)
        case .coalesce(let left, let right):
            return (Expr(
                .coalesce(child(left), child(right)),
                line: expression.line, column: expression.column), closed)
        case .unwrap(let inner):
            return (Expr(.unwrap(child(inner)), line: expression.line, column: expression.column), closed)
        case .arrayLiteral(let elements):
            return (Expr(
                .arrayLiteral(elements.map(child)),
                line: expression.line, column: expression.column), closed)
        case .setLiteral(let elements):
            return (Expr(
                .setLiteral(elements.map(child)), line: expression.line, column: expression.column), closed)
        case .tupleLiteral(let elements):
            return (Expr(
                .tupleLiteral(elements.map {
                    CallArgument(label: $0.label, value: child($0.value))
                }), line: expression.line, column: expression.column), closed)
        case .member(let base, let name):
            return (Expr(
                .member(base: child(base), name: name),
                line: expression.line, column: expression.column), closed)
        case .call(let base, let method, let arguments):
            return (Expr(
                .call(
                    base: child(base), method: method,
                    arguments: arguments.map(child)),
                line: expression.line, column: expression.column), closed)
        case .allSatisfy(let base, let predicate):
            return (Expr(
                .allSatisfy(
                    base: child(base),
                    predicate: {
                        let rewritten = rewriteClosed(
                            predicate, bound: bound.union(["$0"]),
                            operatorShadow: operatorShadow,
                            inlineStack: inlineStack)
                        closed = closed && rewritten.closed
                        return rewritten.expr
                    }()),
                line: expression.line, column: expression.column), closed)
        case .append(let base, let element):
            return (Expr(
                .append(base: child(base), element: child(element)),
                line: expression.line, column: expression.column), closed)
        case .tail(let base):
            return (Expr(.tail(base: child(base)), line: expression.line, column: expression.column), closed)
        case .arrayUpdate(let base, let index, let value):
            return (Expr(
                .arrayUpdate(
                    base: child(base), index: child(index),
                    value: child(value)),
                line: expression.line, column: expression.column), closed)
        case .setInsert(let base, let element):
            return (Expr(
                .setInsert(base: child(base), element: child(element)),
                line: expression.line, column: expression.column), closed)
        case .setRemove(let base, let element):
            return (Expr(
                .setRemove(base: child(base), element: child(element)),
                line: expression.line, column: expression.column), closed)
        case .functionCall(let name, let arguments):
            // Some builtins inspect the argument's shape, not
            // just its value: AssertError requires a literal
            // string node, ToJsonArray rejects a record literal,
            // and operator arguments (SelectSeq's predicate, an
            // operator parameter) must stay a name or a LAMBDA.
            // Impure calls keep their arguments as written too.
            let plain = plainName(name)
            if preparationImpureNames.contains(plain)
                || plain == "ToJsonArray"
                || operatorsByName[name]?.operatorParameters
                    .isEmpty == false {
                return (
                    expression,
                    isClosedConstant(
                        expression, bound: bound,
                        operatorShadow: operatorShadow))
            }
            if plain == "Seq" || operatorShadow.contains(name)
                || (operatorsByName[name] != nil
                    && !closedOperators.contains(name)) {
                closed = false
            }
            return (Expr(
                .functionCall(
                    name: name,
                    arguments: arguments.map { argument in
                        switch argument.value.kind {
                        case .identifier, .lambda:
                            closed = closed && isClosedConstant(
                                argument.value, bound: bound,
                                operatorShadow: operatorShadow)
                            return argument
                        default:
                            return CallArgument(
                                label: argument.label,
                                value: child(argument.value))
                        }
                    }),
                line: expression.line, column: expression.column), closed)
        case .tlaIndex(let base, let key):
            return (Expr(
                .tlaIndex(base: child(base), key: child(key)),
                line: expression.line, column: expression.column), closed)
        default:
            return (
                expression,
                isClosedConstant(
                    expression, bound: bound,
                    operatorShadow: operatorShadow))
        }
    }

    private func foldAttempt(
        _ expression: Expr, closed: Bool, bound: Set<String>,
        operatorShadow: Set<String>
    ) -> Expr {
        switch expression.kind {
        case .literal, .functionConstructor,
             .functionSet, .recordSet, .letIn, .lambda, .enabled,
             .prime, .unchanged, .always, .eventually, .leadsTo,
             .actionBox, .actionDiamond, .fairness, .subexpression,
             .subexpressionApply, .actionCompose,
             .trap, .binary(.intersect, _, _),
             .binary(.setMinus, _, _), .binary(.product, _, _):
            return expression
        case .setLiteral(let elements):
            guard sameScalarKindLiterals(elements) else {
                return expression
            }
        default:
            break
        }
        // Closed is modulo the bound names in scope, but
        // evaluating in the constant environment is only
        // sound when the expression does not read any of
        // them free: a binder may shadow a constant of
        // the same name, and the constant environment
        // would read the constant's value instead of the
        // binder's (Paxos' `v1 = v2` under binders v1, v2
        // folded to FALSE). A whole quantified formula /
        // set builder whose binders are internal reads
        // none of the outer bound names and still folds.
        guard closed,
            !readsNameFree(
                expression,
                names: bound.union(operatorShadow)),
            let value = try? evaluate(
                expression, environment: Environment(model.constantValues),
                operators: operatorsByName, variables: variableNames),
            valueNodeCount(value, cap: 100_000) <= 100_000,
            foldPreservesMembership(value)
        else { return expression }
        return Expr(.literal(value), line: expression.line, column: expression.column)
    }

    /// Whether the expression reads one of `names` free
    /// (not shadowed by a binder inside the expression).
    /// Binder domains are sequential: a later domain may
    /// read an earlier binder.
    private func readsNameFree(
        _ expression: Expr, names: Set<String>,
        shadowed: Set<String> = []
    ) -> Bool {
        func reads(_ expr: Expr, _ shadowed: Set<String>) -> Bool {
            readsNameFree(expr, names: names, shadowed: shadowed)
        }
        switch expression.kind {
        case .identifier(let name):
            return names.contains(name)
                && !shadowed.contains(name)
        case .functionCall(let name, let arguments):
            if names.contains(name),
               !shadowed.contains(name) {
                return true
            }
            return arguments.contains {
                reads($0.value, shadowed)
            }
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            var inner = shadowed
            for binder in binders {
                if reads(binder.domain, inner) { return true }
                inner.formUnion(binder.boundNames)
            }
            return reads(body, inner)
        case .setBuilder(let element, let binders, let predicate):
            var inner = shadowed
            for binder in binders {
                if reads(binder.domain, inner) { return true }
                inner.formUnion(binder.boundNames)
            }
            return reads(element, inner)
                || (predicate.map { reads($0, inner) } ?? false)
        case .choose(let binder, let body):
            return reads(binder.domain, shadowed)
                || reads(
                    body,
                    shadowed.union(binder.boundNames))
        case .letIn(let bindings, let body):
            let inner = shadowed.union(bindings.map(\.name))
            return bindings.contains { binding in
                reads(
                    binding.value,
                    inner.union(binding.parameters))
            } || reads(body, inner)
        case .lambda(let parameters, let body):
            return reads(body, shadowed.union(parameters))
        case .except(let base, let updates):
            if reads(base, shadowed) { return true }
            return updates.contains { update in
                update.path.contains { component in
                    if case .key(let key) = component {
                        return reads(key, shadowed)
                    }
                    return false
                } || reads(
                    update.value, shadowed.union(["@"]))
            }
        case .allSatisfy(let base, let predicate):
            return reads(base, shadowed)
                || reads(predicate, shadowed.union(["$0"]))
        default:
            return expressionChildren(of: expression)
                .contains { reads($0, shadowed) }
        }
    }

    // MARK: Inlining

    private func isScalar(_ type: ValueType) -> Bool {
        switch type {
        case .int, .bool, .string, .enumeration:
            return true
        case .dictionary, .optional, .array, .set, .record:
            return false
        }
    }

    /// The substituted body when the call may inline, else nil.
    private func inlineCall(
        name: String, arguments: [CallArgument],
        bound: Set<String>,
        operatorShadow: Set<String>, inlineStack: Set<String>
    ) -> Expr? {
        guard inlineBudget > 0,
              !operatorShadow.contains(name),
              !inlineStack.contains(name),
              let analyzedOperator = operatorsByName[name],
              analyzedOperator.operatorParameters.isEmpty,
              analyzedOperator.parameters.count == arguments.count,
              isScalar(analyzedOperator.returnType),
              analyzedOperator.parameters.allSatisfy({ isScalar($0.type) })
        else { return nil }
        var argumentNames: Set<String> = []
        for argument in arguments {
            switch argument.value.kind {
            case .identifier(let argumentName):
                // `@` and primed / before-state spellings read
                // through special environment entries; leave
                // those calls alone.
                guard !argumentName.contains("'"),
                      !argumentName.contains("."),
                      argumentName != "@"
                else { return nil }
                // Only a plain environment read (a binder or
                // parameter in `bound`, a state variable, a
                // constant) may move under the callee's
                // binders. A LET-bound identifier
                // (`operatorShadow`) or a definition name is
                // evaluated lazily from its definition, whose
                // free names a binder in the callee body could
                // capture after substitution: IsCausalOrder
                // passes LET-bound clocks, defined from the
                // enclosing binder `i`, to a helper that
                // quantifies over `i`.
                guard bound.contains(argumentName)
                        || variableNames.contains(argumentName)
                        || model.constantValues[argumentName] != nil
                else { return nil }
                argumentNames.insert(argumentName)
            case .literal:
                break
            default:
                return nil
            }
        }
        // Body scan: small, pure, no control constructs, and no
        // binder that could capture an argument identifier.
        var nodes = 0
        var acceptable = true
        func scan(_ expression: Expr) {
            guard acceptable else { return }
            nodes += 1
            if nodes > 24 { acceptable = false; return }
            switch expression.kind {
            case .letIn, .lambda, .enabled, .prime, .unchanged,
                 .always, .eventually, .leadsTo, .actionBox,
                 .actionDiamond, .fairness, .subexpression,
                 .subexpressionApply, .actionCompose, .trap,
                 .functionConstructor:
                acceptable = false
                return
            case .identifier(let identifierName):
                if preparationImpureNames.contains(
                    plainName(identifierName)) {
                    acceptable = false
                    return
                }
            case .functionCall(let callName, _):
                if preparationImpureNames.contains(plainName(callName)) {
                    acceptable = false
                    return
                }
            case .quantified(_, let binders, _),
                 .setBuilder(_, let binders, _):
                if !argumentNames.isDisjoint(
                    with: binders.flatMap(\.boundNames)) {
                    acceptable = false
                    return
                }
            case .choose(let binder, _):
                if !argumentNames.isDisjoint(with: binder.boundNames) {
                    acceptable = false
                    return
                }
            default:
                break
            }
            for child in expressionChildren(of: expression) {
                scan(child)
            }
            if case .except(_, let updates) = expression.kind {
                for update in updates {
                    for component in update.path {
                        if case .key(let key) = component { scan(key) }
                    }
                }
            }
        }
        scan(analyzedOperator.expression)
        guard acceptable else { return nil }
        inlineBudget -= 1
        return substituting(
            analyzedOperator.expression,
            assignments: zip(analyzedOperator.parameters, arguments)
                .map { (name: $0.name, value: $1.value) })
    }
}

/// The model as the checker evaluates it: constant folding and
/// small-operator inlining applied to every operator body,
/// invariant, action guard / assignment, alias expression, and
/// refinement mapping (and, recursively, each abstract model).
/// Prime constraints are left as written: the predicate solver
/// pattern-matches their shape. Code generation never sees this
/// form.
func preparedForChecking(_ model: AnalyzedModel) -> AnalyzedModel {
    let rewriter = ModelRewriter(model: model)
    var prepared = model
    func rewriteOperator(_ analyzedOperator: AnalyzedOperator)
        -> AnalyzedOperator {
        var rewritten = analyzedOperator
        rewritten.expression = rewriter.rewrite(
            analyzedOperator.expression,
            bound: Set(analyzedOperator.parameters.map(\.name)),
            operatorShadow: Set(analyzedOperator.operatorParameters.keys))
        return rewritten
    }
    prepared.allOperators = model.allOperators.map(rewriteOperator)
    let rewrittenByName = Dictionary(
        uniqueKeysWithValues: prepared.allOperators.map {
            ($0.name, $0)
        })
    prepared.operators = model.operators.map {
        rewrittenByName[$0.name] ?? $0
    }
    prepared.actions = model.actions.map { action in
        var rewritten = action
        let bound = Set(action.parameters.map(\.name))
        rewritten.paths = action.paths.map { path in
            var rewrittenPath = path
            rewrittenPath.guards = path.guards.map {
                rewriter.rewrite($0, bound: bound, operatorShadow: [])
            }
            rewrittenPath.assignments = path.assignments.map {
                (name: $0.name,
                 value: rewriter.rewrite(
                    $0.value, bound: bound, operatorShadow: []))
            }
            rewrittenPath.bindings = path.bindings.map {
                (name: $0.name,
                 value: rewriter.rewrite(
                    $0.value, bound: bound, operatorShadow: []))
            }
            return rewrittenPath
        }
        return rewritten
    }
    prepared.invariants = model.invariants.map { invariant in
        var rewritten = invariant
        rewritten.expression = rewriter.rewrite(
            invariant.expression, bound: [], operatorShadow: [])
        return rewritten
    }
    if let alias = model.aliasExpression {
        prepared.aliasExpression = rewriter.rewrite(
            alias, bound: [], operatorShadow: [])
    }
    prepared.refinements = model.refinements.map { refinement in
        var rewritten = refinement
        rewritten.fields = refinement.fields.map { field in
            (name: field.name,
             expression: rewriter.rewrite(
                field.expression, bound: [], operatorShadow: []),
             type: field.type)
        }
        if var abstract = refinement.abstract {
            abstract.model = preparedForChecking(abstract.model)
            rewritten.abstract = abstract
        }
        return rewritten
    }
    return prepared
}
