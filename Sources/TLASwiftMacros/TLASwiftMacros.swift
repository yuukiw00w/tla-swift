// The Swift Macros frontend implementation. `@Model` reads a
// struct's declarations syntactically -- stored properties are
// state, `mutating` methods are actions, computed properties are
// derived operators, `-> Bool` methods are invariants, the same
// classification as the source frontend's struct sugar -- and
// generates result-builder DSL construction code (`TLAModel { ... }`)
// as a `tlaModel` member. Generating DSL code rather than IR is
// deliberate: the Swift compiler type-checks the generated code,
// so the model is checked twice over, and the checker/codegen
// path is shared with the other frontends unchanged.
//
// A macro sees syntax only. Anything outside the supported model
// subset (loops, switch, helper calls, force unwrap, ...) is a
// diagnostic at the offending syntax, never a silent misreading.

import SwiftCompilerPlugin
import SwiftDiagnostics
import SwiftSyntax
import SwiftSyntaxMacros

@main
struct TLASwiftPlugin: CompilerPlugin {
    let providingMacros: [Macro.Type] = [
        ModelMacro.self,
        ModelEnumMacro.self,
        TagMacro.self,
    ]
}

/// A tag attribute (`@Fair`, `@Eventually`, ...): expands to
/// nothing; `@Model` reads it from the member's attribute list.
public struct TagMacro: PeerMacro {
    public static func expansion(
        of node: AttributeSyntax,
        providingPeersOf declaration: some DeclSyntaxProtocol,
        in context: some MacroExpansionContext
    ) throws -> [DeclSyntax] {
        []
    }
}

/// `@ModelEnum`: the `ModelEnum` conformance for a plain enum.
public struct ModelEnumMacro: ExtensionMacro {
    public static func expansion(
        of node: AttributeSyntax,
        attachedTo declaration: some DeclGroupSyntax,
        providingExtensionsOf type: some TypeSyntaxProtocol,
        conformingTo protocols: [TypeSyntax],
        in context: some MacroExpansionContext
    ) throws -> [ExtensionDeclSyntax] {
        guard declaration.is(EnumDeclSyntax.self) else {
            throw ModelDiagnostic(
                node: Syntax(node),
                message: "@ModelEnum can only be applied to an enum"
            )
        }
        return [try ExtensionDeclSyntax(
            "extension \(type.trimmed): TLASwift.ModelEnum {}"
        )]
    }
}

struct ModelDiagnostic: Error {
    let node: Syntax
    let message: String
}

extension ModelDiagnostic: DiagnosticMessage {
    var diagnosticID: MessageID {
        MessageID(domain: "TLASwiftMacros", id: "model")
    }
    var severity: DiagnosticSeverity { .error }
}

func unsupported(_ node: some SyntaxProtocol, _ what: String) -> ModelDiagnostic {
    ModelDiagnostic(
        node: Syntax(node),
        message: "\(what) is not supported in a @Model struct; "
            + "the macros frontend covers the model subset "
            + "(see docs/modeling.md), and the source frontend "
            + "covers the rest"
    )
}

// MARK: - @Model

public struct ModelMacro: MemberMacro {
    public static func expansion(
        of node: AttributeSyntax,
        providingMembersOf declaration: some DeclGroupSyntax,
        conformingTo protocols: [TypeSyntax],
        in context: some MacroExpansionContext
    ) throws -> [DeclSyntax] {
        do {
            return [DeclSyntax(stringLiteral: try generate(
                node: node, declaration: declaration, context: context
            ))]
        } catch let diagnostic as ModelDiagnostic {
            throw DiagnosticsError(diagnostics: [
                Diagnostic(node: diagnostic.node, message: diagnostic)
            ])
        }
    }

    static func generate(
        node: AttributeSyntax,
        declaration: some DeclGroupSyntax,
        context: some MacroExpansionContext
    ) throws -> String {
        guard let structDecl = declaration.as(StructDeclSyntax.self) else {
            throw ModelDiagnostic(
                node: Syntax(node),
                message: "@Model can only be applied to a struct"
            )
        }
        if structDecl.genericParameterClause != nil {
            throw unsupported(structDecl, "a generic @Model struct")
        }
        let symmetricTypes = try symmetricArguments(node)

        var model = ModelMembers()
        for member in structDecl.memberBlock.members {
            try model.collect(member.decl, context: context)
        }

        // `private` on the struct is lexical, so the generated
        // member would be unreachable from the file that declares
        // the struct; `fileprivate` is the reachable spelling.
        let access = structDecl.modifiers.first {
            ["public", "package", "internal", "fileprivate", "private"]
                .contains($0.name.text)
        }?.name.text
        let accessPrefix = access.map {
            "\($0 == "private" ? "fileprivate" : $0) "
        } ?? ""

        var lines: [String] = []
        lines.append("\(accessPrefix)static var tlaModel: TLASwift.TLAModel {")
        lines.append("    TLASwift.TLAModel {")
        for type in symmetricTypes {
            lines.append("        TLASwift.Symmetric(\(type).self)")
        }
        // Handles first: variables and constants in declaration
        // order, then derived operators in dependency order (a
        // computed property may read a variable declared below it).
        for handle in model.handles where !handle.isDerived {
            lines.append("        \(handle.declaration)")
        }
        for handle in try model.derivedInDependencyOrder(node: node) {
            lines.append("        \(handle.declaration)")
        }
        // Declare in declaration order, so the model's declaration
        // order (and the generated TLA+) matches the struct's.
        for handle in model.handles {
            lines.append("        TLASwift.Declare(\(handle.name))")
        }
        for component in model.components {
            lines.append(contentsOf: component.map { "        \($0)" })
        }
        lines.append("    }")
        lines.append("}")
        return lines.joined(separator: "\n")
    }

    /// `@Model(symmetric: User.self, ...)`: the enum type names.
    static func symmetricArguments(_ node: AttributeSyntax) throws -> [String] {
        guard case .argumentList(let arguments) = node.arguments else {
            return []
        }
        var types: [String] = []
        for argument in arguments {
            guard argument.label?.text == "symmetric" || !types.isEmpty else {
                throw ModelDiagnostic(
                    node: Syntax(argument),
                    message: "@Model takes only `symmetric:` arguments"
                )
            }
            guard let member = argument.expression.as(MemberAccessExprSyntax.self),
                  member.declName.baseName.text == "self",
                  let base = member.base
            else {
                throw ModelDiagnostic(
                    node: Syntax(argument),
                    message: "symmetric: takes enum types, as `User.self`"
                )
            }
            types.append(base.trimmedDescription)
        }
        return types
    }
}

/// One `let name = Var(...)` / `Constant(...)` / `Derived(...)`
/// handle in the generated builder.
struct Handle {
    let name: String
    let declaration: String
    let isDerived: Bool
}

/// The classified members of a `@Model` struct.
struct ModelMembers {
    /// Declaration order, passed as the DSL components' `line:`
    /// so operator order in the generated TLA+ is the struct's
    /// declaration order (generated code shares one `#line`, and
    /// analysis orders operators by line).
    var order = 0
    var handles: [Handle] = []
    /// Action/invariant/temporal components, as generated lines.
    var components: [[String]] = []
    var variables: Set<String> = []
    var constants: Set<String> = []
    var derived: Set<String> = []

    var context: ExprContext {
        ExprContext(
            variables: variables, constants: constants, derived: derived,
            parameters: [], locals: [], substitutions: [:]
        )
    }

    mutating func collect(
        _ decl: DeclSyntax, context: some MacroExpansionContext
    ) throws {
        if let variable = decl.as(VariableDeclSyntax.self) {
            try collectVariable(variable)
        } else if let function = decl.as(FunctionDeclSyntax.self) {
            try collectFunction(function)
        } else if decl.is(InitializerDeclSyntax.self) {
            // The model reads initial values from property
            // defaults; an explicit initializer is real-code
            // behaviour the model does not see.
            context.diagnose(Diagnostic(
                node: Syntax(decl),
                message: WarningMessage(
                    message: "this initializer is not part of the "
                        + "model; @Model reads initial values from "
                        + "property defaults"
                )
            ))
        } else {
            throw unsupported(decl, "this declaration")
        }
    }

    mutating func collectVariable(_ decl: VariableDeclSyntax) throws {
        let tags = try Tags(decl.attributes)
        if decl.modifiers.contains(where: {
            ["static", "class", "lazy"].contains($0.name.text)
        }) {
            throw unsupported(decl, "a static or lazy property")
        }
        let isVar = decl.bindingSpecifier.text == "var"
        for binding in decl.bindings {
            order += 1
            let line = order
            guard let name = binding.pattern.as(IdentifierPatternSyntax.self)?
                .identifier.text
            else {
                throw unsupported(binding.pattern, "this property pattern")
            }
            if let accessorBlock = binding.accessorBlock {
                guard isVar else {
                    throw unsupported(binding, "a computed `let`")
                }
                if tags.invariant {
                    throw ModelDiagnostic(
                        node: Syntax(decl),
                        message: "@Invariant on a computed property is "
                            + "not supported; use a -> Bool method"
                    )
                }
                let body = try computedBody(accessorBlock, name: name)
                if let refines = tags.refines {
                    components.append([try refinementComponent(
                        name: name, refines: refines, body: body,
                        context: context, line: line)])
                    continue
                }
                let term = try predicateTerm(body, context: context)
                let view = tags.view ? ", view: true" : ""
                handles.append(Handle(
                    name: name,
                    declaration: "let \(name) = TLASwift.Derived("
                        + "\"\(name)\", \(term)\(view), line: \(line))",
                    isDerived: true
                ))
                derived.insert(name)
                continue
            }
            guard let initial = binding.initializer?.value else {
                throw ModelDiagnostic(
                    node: Syntax(binding),
                    message: "state variable '\(name)' needs an initial "
                        + "value for the model"
                )
            }
            let annotation = binding.typeAnnotation?.type.trimmedDescription
            let generic = annotation.map { "<\($0)>" } ?? ""
            if isVar {
                handles.append(Handle(
                    name: name,
                    declaration: "let \(name) = TLASwift.Var\(generic)("
                        + "\"\(name)\", initial: \(initial.trimmedDescription), "
                        + "line: \(line))",
                    isDerived: false
                ))
                variables.insert(name)
            } else {
                handles.append(Handle(
                    name: name,
                    declaration: "let \(name) = TLASwift.Constant\(generic)("
                        + "\"\(name)\", \(initial.trimmedDescription), "
                        + "line: \(line))",
                    isDerived: false
                ))
                constants.insert(name)
            }
        }
    }

    /// The getter's statements of a computed property.
    func computedBody(
        _ accessorBlock: AccessorBlockSyntax, name: String
    ) throws -> CodeBlockItemListSyntax {
        switch accessorBlock.accessors {
        case .getter(let items):
            return items
        case .accessors(let accessors):
            for accessor in accessors {
                if accessor.accessorSpecifier.text == "get",
                   let body = accessor.body {
                    return body.statements
                }
                if accessor.accessorSpecifier.text == "set" {
                    throw unsupported(
                        accessor, "a computed property with a setter")
                }
            }
            throw unsupported(accessorBlock, "this computed property")
        }
    }

    mutating func collectFunction(_ decl: FunctionDeclSyntax) throws {
        order += 1
        let line = order
        let tags = try Tags(decl.attributes)
        if tags.always || tags.actionConstraint {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "@Always / @actionConstraint step properties "
                    + "are not in the macros frontend yet; use the "
                    + "source frontend for this model"
            )
        }
        if decl.genericParameterClause != nil
            || decl.signature.effectSpecifiers != nil {
            throw unsupported(decl, "a generic, async, or throwing method")
        }
        guard let body = decl.body else {
            throw unsupported(decl, "a method without a body")
        }
        let name = decl.name.text
        let isMutating = decl.modifiers.contains { $0.name.text == "mutating" }
        let returnType = decl.signature.returnClause?.type.trimmedDescription
        let parameters = Array(decl.signature.parameterClause.parameters)

        if let refines = tags.refines {
            guard parameters.isEmpty, !isMutating else {
                throw ModelDiagnostic(
                    node: Syntax(decl),
                    message: "@Refines mapping '\(name)' takes no "
                        + "parameters and is not mutating"
                )
            }
            components.append([try refinementComponent(
                name: name, refines: refines, body: body.statements,
                context: context, line: line)])
            return
        }
        let isPredicate = tags.predicateKind != nil || tags.invariant
            || (!isMutating && !tags.action && returnType == "Bool")
        if isPredicate {
            guard parameters.isEmpty else {
                throw ModelDiagnostic(
                    node: Syntax(decl),
                    message: "predicate '\(name)' takes no parameters "
                        + "in the model"
                )
            }
            guard returnType == "Bool" else {
                throw ModelDiagnostic(
                    node: Syntax(decl),
                    message: "predicate '\(name)' must return Bool"
                )
            }
            let term = try predicateTerm(body.statements, context: context)
            let component: String
            switch tags.predicateKind {
            case .eventually:
                component = "TLASwift.Eventually(\"\(name)\", \(term), line: \(line))"
            case .alwaysEventually:
                component = "TLASwift.AlwaysEventually(\"\(name)\", \(term), line: \(line))"
            case .eventuallyAlways:
                component = "TLASwift.EventuallyAlways(\"\(name)\", \(term), line: \(line))"
            case .leadsTo(let target):
                component = "TLASwift.LeadsTo(\"\(name)\", \(term), "
                    + "to: \"\(target)\", line: \(line))"
            case .constraint:
                component = "TLASwift.Constraint(\"\(name)\", \(term), line: \(line))"
            case nil:
                component = "TLASwift.Invariant(\"\(name)\", \(term), line: \(line))"
            }
            components.append([component])
            return
        }

        guard isMutating || tags.action else {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "'\(name)' is neither an action (mutating) "
                    + "nor an invariant (-> Bool); helper methods "
                    + "are not in the macros frontend yet"
            )
        }
        if returnType != nil && returnType != "Void" && returnType != "()" {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "action '\(name)' returns a value; actions "
                    + "return Void in the model (add @Invariant for "
                    + "a Bool predicate)"
            )
        }
        guard parameters.count <= 4 else {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "action '\(name)' has more than four "
                    + "parameters, the DSL's current limit"
            )
        }
        var parameterNames: [String] = []
        var parameterDecls: [String] = []
        for parameter in parameters {
            if parameter.ellipsis != nil || parameter.defaultValue != nil {
                throw unsupported(parameter, "this parameter")
            }
            let internalName = (parameter.secondName ?? parameter.firstName).text
            let label = parameter.firstName.text
            var decl = "TLASwift.Param<\(parameter.type.trimmedDescription)>("
                + "\"\(internalName)\""
            if label == "_" {
                decl += ", unlabeled: true"
            } else if label != internalName {
                decl += ", label: \"\(label)\""
            }
            if let bound = tags.bounds[internalName] {
                decl += ", in: \(bound)"
            }
            decl += ")"
            parameterNames.append(internalName)
            parameterDecls.append(decl)
        }
        for boundedName in tags.bounds.keys
        where !parameterNames.contains(boundedName) {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "@Bounded names '\(boundedName)', which is "
                    + "not a parameter of '\(name)'"
            )
        }

        var actionContext = context
        actionContext.parameters = Set(parameterNames)
        let statements = try translateStatements(
            Array(body.statements), context: actionContext
        )
        let fairness: String
        if tags.strongFair {
            fairness = ", fairness: .strong"
        } else if tags.fair {
            fairness = ", fairness: .weak"
        } else {
            fairness = ""
        }
        let params = parameterDecls.isEmpty
            ? "" : ", " + parameterDecls.joined(separator: ", ")
        let closureParams = parameterNames.isEmpty
            ? "" : parameterNames.joined(separator: ", ") + " in"
        var lines = [
            "TLASwift.Action(\"\(name)\"\(params)\(fairness), "
                + "line: \(line)) { \(closureParams)"
        ]
        lines += statements.map { "    \($0)" }
        lines.append("}")
        components.append(lines)
    }

    /// Derived handles ordered so each reads only earlier ones.
    /// Reads are detected in the generated declaration text, so a
    /// computed property may read one declared below it.
    func derivedInDependencyOrder(node: AttributeSyntax) throws -> [Handle] {
        let derivedNames = Set(handles.filter(\.isDerived).map(\.name))
        func reads(_ handle: Handle) -> [String] {
            derivedNames.filter {
                $0 != handle.name
                    && handle.declaration.contains("\($0).term")
            }
        }
        var ordered: [Handle] = []
        var placed: Set<String> = []
        var remaining = handles.filter(\.isDerived)
        while !remaining.isEmpty {
            let ready = remaining.filter {
                reads($0).allSatisfy { placed.contains($0) }
            }
            guard !ready.isEmpty else {
                throw ModelDiagnostic(
                    node: Syntax(node),
                    message: "computed properties read each other "
                        + "cyclically: \(remaining.map(\.name).joined(separator: ", "))"
                )
            }
            for handle in ready {
                ordered.append(handle)
                placed.insert(handle.name)
            }
            remaining.removeAll { placed.contains($0.name) }
        }
        return ordered
    }
}

struct WarningMessage: DiagnosticMessage {
    let message: String
    var diagnosticID: MessageID {
        MessageID(domain: "TLASwiftMacros", id: "warning")
    }
    var severity: DiagnosticSeverity { .warning }
}

// MARK: - Tag attributes

struct Tags {
    enum PredicateKind {
        case eventually, alwaysEventually, eventuallyAlways
        case leadsTo(String), constraint
    }

    var action = false
    var invariant = false
    var fair = false
    var strongFair = false
    var view = false
    var always = false
    var actionConstraint = false
    var predicateKind: PredicateKind?
    /// `@Refines("./AbstractBank.tla", spec: "Spec")`.
    var refines: (target: String, spec: String?)?
    /// `@Bounded("amount", 1...2)`: parameter name to domain text.
    var bounds: [String: String] = [:]

    init(_ attributes: AttributeListSyntax) throws {
        for element in attributes {
            guard case .attribute(let attribute) = element,
                  let name = attribute.attributeName
                      .as(IdentifierTypeSyntax.self)?.name.text
            else { continue }
            switch name {
            case "Action": action = true
            case "Invariant": invariant = true
            case "Fair": fair = true
            case "StrongFair": strongFair = true
            case "View": view = true
            case "Always": always = true
            case "ActionConstraint": actionConstraint = true
            case "Eventually": predicateKind = .eventually
            case "AlwaysEventually": predicateKind = .alwaysEventually
            case "EventuallyAlways": predicateKind = .eventuallyAlways
            case "Constraint": predicateKind = .constraint
            case "LeadsTo":
                guard case .argumentList(let arguments) = attribute.arguments,
                      let first = arguments.first,
                      let target = stringLiteral(first.expression)
                else {
                    throw ModelDiagnostic(
                        node: Syntax(attribute),
                        message: "@LeadsTo takes the target predicate's "
                            + "name, as @LeadsTo(\"finishes\")"
                    )
                }
                predicateKind = .leadsTo(target)
            case "Refines":
                guard case .argumentList(let arguments) = attribute.arguments,
                      let first = arguments.first,
                      let target = stringLiteral(first.expression)
                else {
                    throw ModelDiagnostic(
                        node: Syntax(attribute),
                        message: "@Refines takes the abstract contract "
                            + "file, as @Refines(\"./AbstractBank.tla\")"
                    )
                }
                var spec: String?
                if arguments.count == 2,
                   let second = arguments.last,
                   second.label?.text == "spec" {
                    spec = stringLiteral(second.expression)
                }
                refines = (target: target, spec: spec)
            case "Bounded":
                guard case .argumentList(let arguments) = attribute.arguments,
                      arguments.count == 2,
                      let parameter = stringLiteral(arguments.first!.expression)
                else {
                    throw ModelDiagnostic(
                        node: Syntax(attribute),
                        message: "@Bounded takes a parameter name and "
                            + "a domain, as @Bounded(\"amount\", 1...2)"
                    )
                }
                bounds[parameter] = arguments.last!.expression
                    .trimmedDescription
            default:
                // Other attributes (@available, @MainActor, ...)
                // are the real code's business, not the model's.
                continue
            }
        }
    }
}

func stringLiteral(_ expr: ExprSyntax) -> String? {
    guard let literal = expr.as(StringLiteralExprSyntax.self),
          literal.segments.count == 1,
          case .stringSegment(let segment) = literal.segments.first
    else { return nil }
    return segment.content.text
}

// MARK: - Expression translation

struct ExprContext {
    var variables: Set<String>
    var constants: Set<String>
    var derived: Set<String>
    var parameters: Set<String>
    var locals: Set<String>
    /// Predicate-local `let` bindings, inlined (a predicate does
    /// not mutate, so inlining is exact there).
    var substitutions: [String: String]

    func isHandle(_ name: String) -> Bool {
        variables.contains(name) || constants.contains(name)
            || derived.contains(name)
    }
}

/// Translates a model expression to DSL term code. Identifiers
/// naming state become `name.term`; parameters and locals are
/// already terms; literals are wrapped in `Term(...)` so every
/// subexpression is a term and the operator overloads apply.
func translateExpr(_ expr: ExprSyntax, context: ExprContext) throws -> String {
    if let literal = expr.as(IntegerLiteralExprSyntax.self) {
        return "TLASwift.Term(\(literal.trimmedDescription))"
    }
    if let literal = expr.as(BooleanLiteralExprSyntax.self) {
        return "TLASwift.Term(\(literal.trimmedDescription))"
    }
    if let literal = expr.as(StringLiteralExprSyntax.self) {
        guard literal.segments.allSatisfy({
            if case .stringSegment = $0 { return true }
            return false
        }) else {
            throw unsupported(expr, "string interpolation")
        }
        return "TLASwift.Term(\(literal.trimmedDescription))"
    }
    if expr.is(FloatLiteralExprSyntax.self) {
        throw unsupported(expr, "a floating-point literal")
    }
    if expr.is(NilLiteralExprSyntax.self) {
        throw unsupported(expr, "`nil` here (compare with `== nil` "
            + "or assign it directly)")
    }
    if let reference = expr.as(DeclReferenceExprSyntax.self) {
        let name = reference.baseName.text
        if let substitution = context.substitutions[name] {
            return "(\(substitution))"
        }
        if context.isHandle(name) {
            return "\(name).term"
        }
        if context.parameters.contains(name) || context.locals.contains(name) {
            return name
        }
        throw ModelDiagnostic(
            node: Syntax(expr),
            message: "'\(name)' is not a state variable, constant, "
                + "computed property, parameter, or local of the model"
        )
    }
    if let member = expr.as(MemberAccessExprSyntax.self) {
        return try translateMember(member, context: context)
    }
    if let subscriptCall = expr.as(SubscriptCallExprSyntax.self) {
        guard let key = subscriptKey(subscriptCall) else {
            throw unsupported(expr, "this subscript")
        }
        let base = try translateExpr(subscriptCall.calledExpression, context: context)
        return "\(base)[\(try translateExpr(key, context: context))]"
    }
    if let call = expr.as(FunctionCallExprSyntax.self) {
        return try translateCall(call, context: context)
    }
    if let sequence = expr.as(SequenceExprSyntax.self) {
        return try translateSequence(Array(sequence.elements), context: context)
    }
    if let prefix = expr.as(PrefixOperatorExprSyntax.self) {
        let op = prefix.operator.text
        guard op == "-" || op == "!" else {
            throw unsupported(expr, "the prefix operator '\(op)'")
        }
        return "(\(op)\(try translateExpr(prefix.expression, context: context)))"
    }
    if let ternary = expr.as(TernaryExprSyntax.self) {
        return "TLASwift.Conditional("
            + "\(try translateExpr(ternary.condition, context: context)), "
            + "then: \(try translateExpr(ternary.thenExpression, context: context)), "
            + "else: \(try translateExpr(ternary.elseExpression, context: context)))"
    }
    if let tuple = expr.as(TupleExprSyntax.self), tuple.elements.count == 1,
       let element = tuple.elements.first, element.label == nil {
        return "(\(try translateExpr(element.expression, context: context)))"
    }
    throw unsupported(expr, "this expression")
}

/// The key of a subscript, accepting the `default:` spelling real
/// Swift requires for a dictionary read (`balances[from,
/// default: 0]`): the model dictionary is total over its key
/// domain, so the default is never taken and is dropped. The
/// source frontend, parsing its own subset, accepts the bare
/// spelling; annotated code must be valid Swift, so it cannot.
func subscriptKey(_ subscriptCall: SubscriptCallExprSyntax) -> ExprSyntax? {
    let arguments = Array(subscriptCall.arguments)
    guard let first = arguments.first, first.label == nil else {
        return nil
    }
    if arguments.count == 1 {
        return first.expression
    }
    if arguments.count == 2, arguments[1].label?.text == "default" {
        return first.expression
    }
    return nil
}

func translateMember(
    _ member: MemberAccessExprSyntax, context: ExprContext
) throws -> String {
    let name = member.declName.baseName.text
    guard let base = member.base else {
        // `.alice`: an enum case literal.
        return "TLASwift.Term(.\(name))"
    }
    if let reference = base.as(DeclReferenceExprSyntax.self) {
        let baseName = reference.baseName.text
        if baseName == "self" {
            return try translateExpr(
                ExprSyntax(DeclReferenceExprSyntax(baseName: .identifier(name))),
                context: context
            )
        }
        if !context.isHandle(baseName)
            && !context.parameters.contains(baseName)
            && !context.locals.contains(baseName)
            && context.substitutions[baseName] == nil {
            if name == "allCases" {
                throw unsupported(member, "`allCases` iteration")
            }
            // `Account.alice`: an enum case literal.
            return "TLASwift.Term(\(member.trimmedDescription))"
        }
    }
    guard ["count", "isEmpty", "first"].contains(name) else {
        throw unsupported(member, "the member '.\(name)'")
    }
    return "\(try translateExpr(base, context: context)).\(name)"
}

func translateCall(
    _ call: FunctionCallExprSyntax, context: ExprContext
) throws -> String {
    guard call.trailingClosure == nil,
          let member = call.calledExpression.as(MemberAccessExprSyntax.self),
          let base = member.base
    else {
        throw unsupported(
            call, "this call (helper methods are not in the "
                + "macros frontend yet)")
    }
    let method = member.declName.baseName.text
    guard method == "contains", call.arguments.count == 1,
          let argument = call.arguments.first, argument.label == nil
    else {
        throw unsupported(call, "the method '\(method)' here")
    }
    let baseTerm = try translateExpr(base, context: context)
    let element = try translateExpr(argument.expression, context: context)
    return "\(baseTerm).contains(\(element))"
}

/// Folds an unfolded operator sequence by precedence, parenthesising
/// every node so the generated grouping is the source grouping.
func translateSequence(
    _ elements: [ExprSyntax], context: ExprContext
) throws -> String {
    // Split into operands and operators; a ternary `? a :` is one
    // operator carrying its then-branch.
    enum Operator {
        case binary(String, Int)
        case ternary(ExprSyntax)
    }
    var operands: [ExprSyntax] = []
    var operators: [Operator] = []
    var index = 0
    while index < elements.count {
        let element = elements[index]
        if index % 2 == 0 {
            operands.append(element)
        } else if let binary = element.as(BinaryOperatorExprSyntax.self) {
            let op = binary.operator.text
            let precedence: Int
            switch op {
            case "||": precedence = 1
            case "&&": precedence = 2
            case "==", "!=", "<", "<=", ">", ">=": precedence = 3
            case "??": precedence = 4
            case "+", "-": precedence = 5
            case "*", "/", "%": precedence = 6
            default:
                throw unsupported(element, "the operator '\(op)'")
            }
            operators.append(.binary(op, precedence))
        } else if let ternary = element.as(UnresolvedTernaryExprSyntax.self) {
            operators.append(.ternary(ternary.thenExpression))
        } else {
            throw unsupported(element, "this operator")
        }
        index += 1
    }
    guard operands.count == operators.count + 1 else {
        throw unsupported(elements[0], "this expression")
    }

    // `x == nil` / `x != nil` are the optional test, spelled
    // `isNil` on terms.
    if operators.count == 1, case .binary(let op, _) = operators[0],
       op == "==" || op == "!=" {
        if operands[1].is(NilLiteralExprSyntax.self) {
            let base = try translateExpr(operands[0], context: context)
            return op == "==" ? "\(base).isNil" : "(!\(base).isNil)"
        }
        if operands[0].is(NilLiteralExprSyntax.self) {
            let base = try translateExpr(operands[1], context: context)
            return op == "==" ? "\(base).isNil" : "(!\(base).isNil)"
        }
    }

    func fold(_ range: Range<Int>, minPrecedence: Int) throws -> String {
        var lhs = try translateExpr(operands[range.lowerBound], context: context)
        var position = range.lowerBound
        while position < range.upperBound - 1 {
            switch operators[position] {
            case .ternary(let thenExpression):
                guard minPrecedence == 0 else { return lhs }
                let elseBranch = try fold(
                    (position + 1)..<range.upperBound, minPrecedence: 0)
                let thenBranch = try translateExpr(
                    thenExpression, context: context)
                return "TLASwift.Conditional(\(lhs), then: \(thenBranch), "
                    + "else: \(elseBranch))"
            case .binary(let op, let precedence):
                guard precedence >= minPrecedence else { return lhs }
                // Right-associative `??`, left-associative rest.
                let nextMin = op == "??" ? precedence : precedence + 1
                var end = position + 1
                while end < range.upperBound - 1 {
                    if case .binary(_, let next) = operators[end],
                       next >= nextMin {
                        end += 1
                    } else {
                        break
                    }
                }
                let rhs = try fold((position + 1)..<(end + 1), minPrecedence: nextMin)
                lhs = "(\(lhs) \(op) \(rhs))"
                position = end
            }
        }
        return lhs
    }
    return try fold(0..<operands.count, minPrecedence: 0)
}

// MARK: - Predicate bodies

/// A `@Refines` mapping body as a DSL `Refines` component: local
/// `let`s inlined, then a dictionary literal keyed by the
/// abstract variables' names.
func refinementComponent(
    name: String, refines: (target: String, spec: String?),
    body: CodeBlockItemListSyntax, context: ExprContext, line: Int
) throws -> String {
    var context = context
    var fields: [String] = []
    var sawMapping = false
    for item in body {
        if case .decl(let decl) = item.item {
            guard let variable = decl.as(VariableDeclSyntax.self),
                  variable.bindingSpecifier.text == "let",
                  variable.bindings.count == 1,
                  let binding = variable.bindings.first,
                  let localName = binding.pattern
                      .as(IdentifierPatternSyntax.self)?.identifier.text,
                  let value = binding.initializer?.value
            else {
                throw unsupported(decl, "this declaration in a mapping")
            }
            context.substitutions[localName] = try translateExpr(
                value, context: context)
            continue
        }
        let expression: ExprSyntax?
        switch item.item {
        case .expr(let expr):
            expression = expr
        case .stmt(let stmt):
            expression = stmt.as(ReturnStmtSyntax.self)?.expression
        case .decl:
            expression = nil
        }
        guard let expression, !sawMapping,
              let dictionary = expression.as(DictionaryExprSyntax.self),
              case .elements(let elements) = dictionary.content
        else {
            throw ModelDiagnostic(
                node: Syntax(item),
                message: "@Refines mapping '\(name)' must return "
                    + "a dictionary literal keyed by the abstract "
                    + "variables, e.g. '[\"balances\": balances]'"
            )
        }
        sawMapping = true
        for element in elements {
            guard let field = stringLiteral(element.key) else {
                throw ModelDiagnostic(
                    node: Syntax(element.key),
                    message: "@Refines mapping '\(name)' keys "
                        + "must be string literals naming the "
                        + "abstract variables"
                )
            }
            let term = try translateExpr(element.value, context: context)
            fields.append("TLASwift.MappingField(\"\(field)\", \(term))")
        }
    }
    guard sawMapping, !fields.isEmpty else {
        throw ModelDiagnostic(
            node: Syntax(body),
            message: "@Refines mapping '\(name)' must return a "
                + "dictionary literal with one field per abstract "
                + "variable"
        )
    }
    let spec = refines.spec.map { ", spec: \"\($0)\"" } ?? ""
    return "TLASwift.Refines(\"\(name)\", \"\(refines.target)\""
        + "\(spec), fields: [\(fields.joined(separator: ", "))], "
        + "line: \(line))"
}

/// A predicate/computed body as one term: local `let`s inlined
/// (exact, since nothing mutates), then a single expression or
/// `return`.
func predicateTerm(
    _ statements: CodeBlockItemListSyntax, context: ExprContext
) throws -> String {
    var context = context
    var result: String?
    for item in statements {
        switch item.item {
        case .decl(let decl):
            guard let variable = decl.as(VariableDeclSyntax.self),
                  variable.bindingSpecifier.text == "let",
                  variable.bindings.count == 1,
                  let binding = variable.bindings.first,
                  let name = binding.pattern
                      .as(IdentifierPatternSyntax.self)?.identifier.text,
                  let value = binding.initializer?.value
            else {
                throw unsupported(decl, "this declaration in a predicate")
            }
            context.substitutions[name] = try translateExpr(
                value, context: context)
        case .expr(let expr):
            guard result == nil else {
                throw unsupported(expr, "a second expression in a predicate")
            }
            result = try translateExpr(expr, context: context)
        case .stmt(let stmt):
            guard let returnStmt = stmt.as(ReturnStmtSyntax.self),
                  let expr = returnStmt.expression, result == nil
            else {
                throw unsupported(stmt, "this statement in a predicate")
            }
            result = try translateExpr(expr, context: context)
        }
    }
    guard let result else {
        throw ModelDiagnostic(
            node: Syntax(statements),
            message: "a predicate body is a single Bool expression"
        )
    }
    return result
}

// MARK: - Action statement translation

/// Translates an action body to DSL statement lines. Bindings
/// (`let`, `guard let`) become continuation closures wrapping the
/// rest of the block, which is how the DSL spells them.
func translateStatements(
    _ items: [CodeBlockItemSyntax], context: ExprContext
) throws -> [String] {
    guard let first = items.first else { return [] }
    let rest = Array(items.dropFirst())

    switch first.item {
    case .decl(let decl):
        guard let variable = decl.as(VariableDeclSyntax.self),
              variable.bindings.count == 1,
              let binding = variable.bindings.first,
              let name = binding.pattern
                  .as(IdentifierPatternSyntax.self)?.identifier.text,
              let value = binding.initializer?.value
        else {
            throw unsupported(decl, "this declaration in an action")
        }
        let mutable = variable.bindingSpecifier.text == "var"
        var inner = context
        inner.locals.insert(name)
        let body = try translateStatements(rest, context: inner)
        let mutableArg = mutable ? ", mutable: true" : ""
        var lines = [
            "TLASwift.Local(\"\(name)\", "
                + "\(try translateExpr(value, context: context))"
                + "\(mutableArg)) { \(name) in"
        ]
        lines += body.map { "    \($0)" }
        lines.append("}")
        return lines

    case .stmt(let stmt):
        if let guardStmt = stmt.as(GuardStmtSyntax.self) {
            return try translateGuard(guardStmt, rest: rest, context: context)
        }
        if let returnStmt = stmt.as(ReturnStmtSyntax.self) {
            guard returnStmt.expression == nil else {
                throw unsupported(stmt, "returning a value from an action")
            }
            return ["TLASwift.Return()"]
                + (try translateStatements(rest, context: context))
        }
        if let expressionStmt = stmt.as(ExpressionStmtSyntax.self) {
            // An `if` in statement position arrives wrapped.
            let expr = expressionStmt.expression
            if let ifExpr = expr.as(IfExprSyntax.self) {
                let lines = try translateIf(ifExpr, context: context)
                return lines + (try translateStatements(rest, context: context))
            }
            let line = try translateActionExpression(expr, context: context)
            return [line] + (try translateStatements(rest, context: context))
        }
        throw unsupported(stmt, "this statement")

    case .expr(let expr):
        if let ifExpr = expr.as(IfExprSyntax.self) {
            let lines = try translateIf(ifExpr, context: context)
            return lines + (try translateStatements(rest, context: context))
        }
        let line = try translateActionExpression(expr, context: context)
        return [line] + (try translateStatements(rest, context: context))
    }
}

func translateGuard(
    _ guardStmt: GuardStmtSyntax, rest: [CodeBlockItemSyntax],
    context: ExprContext
) throws -> [String] {
    let elseStatements = Array(guardStmt.body.statements)
    let isReturn = elseStatements.count == 1
        && elseStatements[0].item.as(ReturnStmtSyntax.self)?.expression == nil
    guard isReturn else {
        throw unsupported(
            guardStmt, "a guard whose else does not just return")
    }
    // Conditions apply in order; an optional binding wraps the
    // remaining conditions and the rest of the block.
    func apply(
        _ conditions: [ConditionElementSyntax], context: ExprContext
    ) throws -> [String] {
        guard let first = conditions.first else {
            return try translateStatements(rest, context: context)
        }
        switch first.condition {
        case .expression(let expr):
            return ["TLASwift.Guard(\(try translateExpr(expr, context: context)))"]
                + (try apply(Array(conditions.dropFirst()), context: context))
        case .optionalBinding(let binding):
            guard let name = binding.pattern
                    .as(IdentifierPatternSyntax.self)?.identifier.text,
                  let value = binding.initializer?.value
            else {
                throw unsupported(binding, "this guard binding")
            }
            var inner = context
            inner.locals.insert(name)
            let body = try apply(Array(conditions.dropFirst()), context: inner)
            var lines = [
                "TLASwift.IfLet(\"\(name)\", "
                    + "\(try translateExpr(value, context: context))) { \(name) in"
            ]
            lines += body.map { "    \($0)" }
            lines.append("}")
            return lines
        default:
            throw unsupported(first, "this guard condition")
        }
    }
    return try apply(Array(guardStmt.conditions), context: context)
}

func translateIf(
    _ ifExpr: IfExprSyntax, context: ExprContext
) throws -> [String] {
    let thenStatements = Array(ifExpr.body.statements)
    var elseLines: [String] = []
    if let elseBody = ifExpr.elseBody {
        switch elseBody {
        case .codeBlock(let block):
            elseLines = try translateStatements(
                Array(block.statements), context: context)
        case .ifExpr(let nested):
            elseLines = try translateIf(nested, context: context)
        }
    }
    guard ifExpr.conditions.count == 1,
          let condition = ifExpr.conditions.first
    else {
        throw unsupported(ifExpr, "an if with several conditions")
    }
    switch condition.condition {
    case .expression(let expr):
        var lines = [
            "TLASwift.If(\(try translateExpr(expr, context: context))) {"
        ]
        lines += try translateStatements(thenStatements, context: context)
            .map { "    \($0)" }
        if elseLines.isEmpty {
            lines.append("}")
        } else {
            lines.append("} else: {")
            lines += elseLines.map { "    \($0)" }
            lines.append("}")
        }
        return lines
    case .optionalBinding(let binding):
        guard let name = binding.pattern
                .as(IdentifierPatternSyntax.self)?.identifier.text,
              let value = binding.initializer?.value
        else {
            throw unsupported(binding, "this if binding")
        }
        var inner = context
        inner.locals.insert(name)
        var lines = [
            "TLASwift.IfLet(\"\(name)\", "
                + "\(try translateExpr(value, context: context))) { \(name) in"
        ]
        lines += try translateStatements(thenStatements, context: inner)
            .map { "    \($0)" }
        if elseLines.isEmpty {
            lines.append("}")
        } else {
            lines.append("} else: {")
            lines += elseLines.map { "    \($0)" }
            lines.append("}")
        }
        return lines
    default:
        throw unsupported(condition, "this if condition")
    }
}

/// One action statement that is an expression: an assignment, a
/// compound assignment, or a collection mutation call.
func translateActionExpression(
    _ expr: ExprSyntax, context: ExprContext
) throws -> String {
    if let sequence = expr.as(SequenceExprSyntax.self) {
        let elements = Array(sequence.elements)
        guard elements.count == 3 else {
            throw unsupported(expr, "this statement")
        }
        let target = elements[0]
        let value = elements[2]
        if elements[1].is(AssignmentExprSyntax.self) {
            return try translateAssign(
                target: target, value: value, compound: nil, context: context)
        }
        if let binary = elements[1].as(BinaryOperatorExprSyntax.self),
           ["+=", "-=", "*=", "/=", "%="].contains(binary.operator.text) {
            let op = String(binary.operator.text.dropLast())
            return try translateAssign(
                target: target, value: value, compound: op, context: context)
        }
        throw unsupported(expr, "this statement")
    }
    if let call = expr.as(FunctionCallExprSyntax.self),
       let member = call.calledExpression.as(MemberAccessExprSyntax.self),
       let base = member.base,
       let reference = base.as(DeclReferenceExprSyntax.self),
       context.variables.contains(reference.baseName.text) {
        let variable = reference.baseName.text
        let method = member.declName.baseName.text
        switch method {
        case "append", "insert", "remove":
            guard call.arguments.count == 1,
                  let argument = call.arguments.first,
                  argument.label == nil
            else {
                throw unsupported(call, "this \(method) call")
            }
            let element = try translateExpr(argument.expression, context: context)
            let constructor = method == "append" ? "Append"
                : method == "insert" ? "Insert" : "Remove"
            return "TLASwift.\(constructor)(\(variable), \(element))"
        case "removeFirst":
            guard call.arguments.isEmpty else {
                throw unsupported(call, "removeFirst with an argument")
            }
            return "TLASwift.RemoveFirst(\(variable))"
        default:
            throw unsupported(call, "the method '\(method)'")
        }
    }
    throw unsupported(expr, "this statement")
}

func translateAssign(
    target: ExprSyntax, value: ExprSyntax, compound: String?,
    context: ExprContext
) throws -> String {
    // The assigned term; `nil` and `[]` go through the
    // value-typed `Assign` overload instead of a term.
    func assignedTerm(current: String?) throws -> String {
        if let compound, let current {
            return "(\(current) \(compound) "
                + "\(try translateExpr(value, context: context)))"
        }
        return try translateExpr(value, context: context)
    }

    if let reference = target.as(DeclReferenceExprSyntax.self) {
        let name = reference.baseName.text
        if context.variables.contains(name) {
            if compound == nil, value.is(NilLiteralExprSyntax.self) {
                return "TLASwift.Assign(\(name), nil)"
            }
            if compound == nil,
               let array = value.as(ArrayExprSyntax.self),
               array.elements.isEmpty {
                return "TLASwift.Assign(\(name), [])"
            }
            let term = try assignedTerm(current: "\(name).term")
            return "TLASwift.Assign(\(name), \(term))"
        }
        if context.locals.contains(name) {
            let term = try assignedTerm(current: name)
            return "TLASwift.AssignLocal(\"\(name)\", \(term))"
        }
        throw ModelDiagnostic(
            node: Syntax(target),
            message: "'\(name)' is not a state variable or local "
                + "that the action can assign"
        )
    }
    if let member = target.as(MemberAccessExprSyntax.self),
       let base = member.base,
       base.as(DeclReferenceExprSyntax.self)?.baseName.text == "self" {
        return try translateAssign(
            target: ExprSyntax(DeclReferenceExprSyntax(
                baseName: .identifier(member.declName.baseName.text))),
            value: value, compound: compound, context: context
        )
    }
    if let subscriptCall = target.as(SubscriptCallExprSyntax.self),
       let reference = subscriptCall.calledExpression
           .as(DeclReferenceExprSyntax.self),
       context.variables.contains(reference.baseName.text),
       let keyExpr = subscriptKey(subscriptCall) {
        let variable = reference.baseName.text
        let key = try translateExpr(keyExpr, context: context)
        let term = try assignedTerm(current: "\(variable).term[\(key)]")
        return "TLASwift.Assign(\(variable), \(key), \(term))"
    }
    throw unsupported(target, "this assignment target")
}
