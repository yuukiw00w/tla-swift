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
// subset (while loops, force unwrap, ...) is a diagnostic at the
// offending syntax, never a silent misreading.

import SwiftCompilerPlugin
import SwiftParser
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

/// `@ModelEnum`: the `ModelEnum` conformance for a plain
/// enum, or the `ModelPayloadEnum` conformance and case
/// declaration for an enum with associated values, at top
/// level or nested in a `@Model` struct. The domain is the
/// cases (every case/payload combination over the payload
/// types' bounds); an `Int` / `String` raw type is carried
/// through the `ModelEnum` conformance's `RawRepresentable`
/// reading, as the source frontend reads it.
public struct ModelEnumMacro: ExtensionMacro {
    public static func expansion(
        of node: AttributeSyntax,
        attachedTo declaration: some DeclGroupSyntax,
        providingExtensionsOf type: some TypeSyntaxProtocol,
        conformingTo protocols: [TypeSyntax],
        in context: some MacroExpansionContext
    ) throws -> [ExtensionDeclSyntax] {
        guard let enumDecl = declaration.as(EnumDeclSyntax.self) else {
            throw ModelDiagnostic(
                node: Syntax(node),
                message: "@ModelEnum can only be applied to an enum"
            )
        }
        let cases = try validateModelEnum(enumDecl)
        guard cases.contains(where: { !$0.payloads.isEmpty }) else {
            return [try ExtensionDeclSyntax(
                "extension \(type.trimmed): TLASwift.ModelEnum {}"
            )]
        }
        let declarations = cases.map { enumCase -> String in
            if enumCase.payloads.isEmpty {
                return ".plain(\"\(enumCase.name)\")"
            }
            let payloads = enumCase.payloads.map { payload in
                if let label = payload.label {
                    return "TLASwift.Payload(label: \"\(label)\", "
                        + "type: \(payload.type).self)"
                }
                return "TLASwift.Payload(type: \(payload.type).self)"
            }.joined(separator: ", ")
            return ".payload(\"\(enumCase.name)\", [\(payloads)])"
        }.joined(separator: ", ")
        return [try ExtensionDeclSyntax(
            """
            extension \(type.trimmed): TLASwift.ModelPayloadEnum {
                public static var payloadEnumCases: [TLASwift.PayloadEnumCase] {
                    [\(raw: declarations)]
                }
            }
            """
        )]
    }
}

/// A model enum's cases, with their payloads: an `Int` /
/// `String` raw type and raw values on a plain enum (the
/// `CaseIterable` conformance its domain reads is
/// accepted, as are the `Hashable`/`Equatable`/`Sendable`
/// conformances a payload enum carries), at least one
/// case, no case declared twice, no payload default
/// values. A raw type beside associated values, or any
/// other raw type, is diagnosed.
func validateModelEnum(
    _ decl: EnumDeclSyntax
) throws -> [(name: String, payloads: [(label: String?, type: String)])] {
    let name = decl.name.text
    if decl.genericParameterClause != nil {
        throw unsupported(decl, "a generic model enum")
    }
    var cases: [(name: String, payloads: [(label: String?, type: String)])] = []
    for member in decl.memberBlock.members {
        guard let caseDecl = member.decl.as(EnumCaseDeclSyntax.self)
        else { continue }
        for element in caseDecl.elements {
            var payloads: [(label: String?, type: String)] = []
            for parameter in element.parameterClause?.parameters ?? [] {
                if parameter.defaultValue != nil {
                    throw ModelDiagnostic(
                        node: Syntax(decl.enumKeyword),
                        message: "enum case '\(element.name.text)' "
                            + "payload has a default value; "
                            + "payload defaults are not "
                            + "supported yet"
                    )
                }
                let label = parameter.firstName?.text
                payloads.append((
                    label: label == "_" ? nil : label,
                    type: try dslTypeSpelling(parameter.type)))
            }
            cases.append((name: element.name.text, payloads: payloads))
        }
    }
    let hasPayloads = cases.contains { !$0.payloads.isEmpty }
    let hasRawValues = decl.memberBlock.members.contains { member in
        guard let caseDecl = member.decl
            .as(EnumCaseDeclSyntax.self) else { return false }
        return caseDecl.elements.contains { $0.rawValue != nil }
    }
    var rawType: String?
    for inherited in decl.inheritanceClause?.inheritedTypes ?? [] {
        let typeName = inherited.type.trimmedDescription
        if hasPayloads, typeName == "CaseIterable" {
            throw ModelDiagnostic(
                node: Syntax(decl.enumKeyword),
                message: "enum '\(name)' has associated values, "
                    + "so it is not CaseIterable; remove the "
                    + "conformance (the domain is every "
                    + "case/payload combination)"
            )
        }
        if typeName == "Int" || typeName == "String" {
            guard !hasPayloads else {
                throw ModelDiagnostic(
                    node: Syntax(decl.enumKeyword),
                    message: "enum '\(name)' has associated "
                        + "values, so it cannot have raw "
                        + "values; Swift forbids the combination"
                )
            }
            guard rawType == nil else {
                throw ModelDiagnostic(
                    node: Syntax(decl.enumKeyword),
                    message: "enum '\(name)' declares two raw "
                        + "types; keep one of Int / String"
                )
            }
            rawType = typeName
            continue
        }
        let accepted = hasPayloads
            ? ["Hashable", "Equatable", "Sendable"]
            : ["CaseIterable", "Hashable", "Equatable", "Sendable"]
        guard accepted.contains(typeName) else {
            throw ModelDiagnostic(
                node: Syntax(decl.enumKeyword),
                message: "enum '\(name)' has raw type "
                    + "'\(typeName)'; only Int and String raw "
                    + "values are supported"
            )
        }
    }
    if hasRawValues, rawType == nil {
        throw ModelDiagnostic(
            node: Syntax(decl.enumKeyword),
            message: "enum '\(name)' has raw values but no "
                + "raw type; write 'enum \(name): Int' or "
                + "'enum \(name): String'"
        )
    }
    if cases.isEmpty {
        throw ModelDiagnostic(
            node: Syntax(decl.enumKeyword),
            message: "enum '\(name)' has no cases; its domain "
                + "would be empty"
        )
    }
    var seen: Set<String> = []
    for enumCase in cases where !seen.insert(enumCase.name).inserted {
        throw ModelDiagnostic(
            node: Syntax(decl.enumKeyword),
            message: "enum '\(name)' declares case '\(enumCase.name)' twice"
        )
    }
    return cases
}

/// A written type as the DSL spells it: a tuple type
/// `(count: Int, ready: Bool)` becomes the wrapper
/// `TLASwift.Tuple2<Int, Bool>` (Swift tuples cannot
/// conform to `ModelValue`), recursively inside arrays,
/// dictionaries, optionals, and generic arguments. Labels
/// are access spelling only, so they drop here and are
/// kept separately for member translation. A tuple wider
/// than four elements, and the empty tuple, are diagnosed:
/// the source frontend covers wider tuples.
func dslTypeSpelling(_ type: TypeSyntax) throws -> String {
    if let tuple = type.as(TupleTypeSyntax.self) {
        let elements = Array(tuple.elements)
        if elements.count == 1, elements[0].firstName == nil {
            return try dslTypeSpelling(elements[0].type)
        }
        guard (1...4).contains(elements.count) else {
            throw ModelDiagnostic(
                node: Syntax(type),
                message: elements.isEmpty
                    ? "the empty tuple type '()' is Void; a "
                        + "tuple value needs at least one element"
                    : "a tuple of \(elements.count) elements "
                        + "is not supported in a @Model struct "
                        + "yet (up to four); the source "
                        + "frontend covers wider tuples")
        }
        let inner = try elements.map {
            try dslTypeSpelling($0.type)
        }.joined(separator: ", ")
        return "TLASwift.Tuple\(elements.count)<\(inner)>"
    }
    if let array = type.as(ArrayTypeSyntax.self) {
        return "[\(try dslTypeSpelling(array.element))]"
    }
    if let dictionary = type.as(DictionaryTypeSyntax.self) {
        return "[\(try dslTypeSpelling(dictionary.key)): "
            + "\(try dslTypeSpelling(dictionary.value))]"
    }
    if let optional = type.as(OptionalTypeSyntax.self) {
        return "\(try dslTypeSpelling(optional.wrappedType))?"
    }
    if let optional = type.as(ImplicitlyUnwrappedOptionalTypeSyntax.self) {
        return "\(try dslTypeSpelling(optional.wrappedType))?"
    }
    if let identifier = type.as(IdentifierTypeSyntax.self) {
        guard let arguments = identifier.genericArgumentClause
        else { return identifier.name.text }
        let inner = try arguments.arguments.map { argument in
            switch argument.argument {
            case .type(let type):
                return try dslTypeSpelling(type)
            default:
                return argument.argument.trimmedDescription
            }
        }.joined(separator: ", ")
        return "\(identifier.name.text)<\(inner)>"
    }
    if let member = type.as(MemberTypeSyntax.self) {
        let base = try dslTypeSpelling(member.baseType)
        guard let arguments = member.genericArgumentClause
        else { return "\(base).\(member.name.text)" }
        let inner = try arguments.arguments.map { argument in
            switch argument.argument {
            case .type(let type):
                return try dslTypeSpelling(type)
            default:
                return argument.argument.trimmedDescription
            }
        }.joined(separator: ", ")
        return "\(base).\(member.name.text)<\(inner)>"
    }
    if let attributed = type.as(AttributedTypeSyntax.self) {
        return try dslTypeSpelling(attributed.baseType)
    }
    return type.trimmedDescription
}

/// `dslTypeSpelling` for a spelling held as a string,
/// parsed back to syntax. A spelling that does not parse
/// passes through unchanged (the compiler diagnoses the
/// generated code, as before).
func dslTypeSpelling(_ spelling: String) throws -> String {
    guard let type = parseTypeSpelling(spelling) else {
        return spelling
    }
    return try dslTypeSpelling(type)
}

func parseTypeSpelling(_ spelling: String) -> TypeSyntax? {
    let tree = Parser.parse(
        source: "typealias _TLASwiftType = \(spelling)")
    guard !tree.hasError,
          let statement = tree.statements.first,
          case .decl(let decl) = statement.item,
          let alias = decl.as(TypeAliasDeclSyntax.self)
    else { return nil }
    return alias.initializer.value
}

/// The element labels of a tuple type spelling, in order
/// (nil for an unlabeled element), or nil when the type is
/// not a tuple. A single unlabeled element is grouping,
/// not a tuple.
func macroTupleLabels(of type: TypeSyntax) -> [String?]? {
    guard let tuple = type.as(TupleTypeSyntax.self) else {
        return nil
    }
    let elements = Array(tuple.elements)
    if elements.count == 1, elements[0].firstName == nil {
        return nil
    }
    if elements.isEmpty { return nil }
    return elements.map { $0.firstName?.text }
}

func macroTupleLabels(ofSpelling spelling: String?) -> [String?]? {
    guard let spelling,
          let type = parseTypeSpelling(spelling)
    else { return nil }
    return macroTupleLabels(of: type)
}

/// The element type spellings of a tuple type spelling.
func tupleElementTypes(
    ofSpelling spelling: String?
) -> [String]? {
    guard let spelling,
          let type = parseTypeSpelling(spelling),
          let tuple = type.as(TupleTypeSyntax.self)
    else { return nil }
    let elements = Array(tuple.elements)
    if elements.count == 1, elements[0].firstName == nil {
        return nil
    }
    return elements.map { $0.type.trimmedDescription }
}

/// The DSL accessor for a tuple element: by label or by
/// position (`pair.count` / `pair.0` both read `.first`).
/// Nil when no element answers to the name.
func tupleAccessor(
    _ name: String, labels: [String?]
) -> (accessor: String, field: String, index: Int)? {
    let accessors = ["first", "second", "third", "fourth"]
    let index: Int?
    if let position = Int(name), labels.indices.contains(position) {
        index = position
    } else {
        index = labels.firstIndex { $0 == name }
    }
    guard let index, accessors.indices.contains(index) else {
        return nil
    }
    return (accessors[index], "arg\(index + 1)", index)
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
        model.prescan(
            structDecl.memberBlock.members,
            structName: structDecl.name.text)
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

/// A `@View` record's name and field names, when the member
/// is one: a computed property or parameterless method
/// returning `[String: Any]` whose body returns a dictionary
/// literal. Nil for anything else.
func recordViewFields(
    _ decl: DeclSyntax
) -> (name: String, fields: [String])? {
    func hasViewTag(_ attributes: AttributeListSyntax) -> Bool {
        attributes.contains { element in
            guard case .attribute(let attribute) = element else {
                return false
            }
            return attribute.attributeName
                .as(IdentifierTypeSyntax.self)?.name.text == "View"
        }
    }
    func fieldNames(
        _ body: CodeBlockItemListSyntax
    ) -> [String]? {
        for item in body {
            let expression: ExprSyntax?
            switch item.item {
            case .expr(let expr): expression = expr
            case .stmt(let stmt):
                expression = stmt.as(ReturnStmtSyntax.self)?.expression
            case .decl: expression = nil
            }
            guard let expression,
                  let dictionary = expression
                      .as(DictionaryExprSyntax.self),
                  case .elements(let elements) = dictionary.content
            else { continue }
            return elements.compactMap { stringLiteral($0.key) }
        }
        return nil
    }
    if let variable = decl.as(VariableDeclSyntax.self),
       hasViewTag(variable.attributes) {
        for binding in variable.bindings {
            guard let name = binding.pattern
                    .as(IdentifierPatternSyntax.self)?.identifier.text,
                  let annotation = binding.typeAnnotation?.type,
                  compactType(annotation.trimmedDescription)
                      == "[String:Any]",
                  let accessorBlock = binding.accessorBlock
            else { continue }
            let body: CodeBlockItemListSyntax?
            switch accessorBlock.accessors {
            case .getter(let items): body = items
            case .accessors(let accessors):
                body = accessors.first {
                    $0.accessorSpecifier.text == "get"
                }?.body?.statements
            }
            if let body, let fields = fieldNames(body) {
                return (name, fields)
            }
        }
    }
    if let function = decl.as(FunctionDeclSyntax.self),
       hasViewTag(function.attributes),
       function.signature.parameterClause.parameters.isEmpty,
       let returnType = function.signature.returnClause?.type,
       compactType(returnType.trimmedDescription) == "[String:Any]",
       let body = function.body,
       let fields = fieldNames(body.statements) {
        return (function.name.text, fields)
    }
    return nil
}

/// One stored field of a nested struct type, as written.
struct MacroStructField {
    let name: String
    let annotation: String?
    let initial: ExprSyntax?
    let isVar: Bool
    let node: Syntax
}

/// A struct type nested in the `@Model` struct (or in
/// another nested struct), held as state through a stored
/// property of that type. As in the source frontend, the
/// property desugars to one flat handle per leaf field
/// (`progress.done` is the `progressDone` handle), so the
/// generated model is the flat spelling's.
struct MacroStructType {
    let name: String
    let fields: [MacroStructField]
    let node: Syntax
}

/// One leaf field of a nested-struct value: the flat-name
/// suffix, the field's annotation spelling, its initial
/// expression (the memberwise argument where given, the
/// field default otherwise), and whether a direct field
/// assignment may write it.
struct MacroStructLeaf {
    let suffix: String
    let annotation: String?
    let initial: ExprSyntax
    let isVar: Bool
}

func capitalisedMacroName(_ name: String) -> String {
    guard let first = name.first else { return name }
    return first.uppercased() + name.dropFirst()
}

/// The nested struct type an annotation spelling names, in
/// any qualified spelling (`Progress`, `Job.Progress`,
/// `Self.Progress`), or nil.
func macroStructType(
    ofAnnotation annotation: String?,
    spellings: [String: String]
) -> String? {
    guard let annotation else { return nil }
    return spellings[annotation.filter { $0 != " " }]
}

/// Whether an annotation spelling mentions a nested struct
/// type inside a collection, optional, or dictionary.
func macroAnnotationMentionsStruct(
    _ annotation: String, spellings: [String: String]
) -> Bool {
    let components = annotation.split {
        !$0.isLetter && !$0.isNumber && $0 != "_"
    }.map(String.init)
    return components.contains { spellings[$0] != nil }
}

/// The nested struct value a constructor call constructs:
/// the type's flat name and the labelled field arguments.
func macroConstructor(
    _ expr: ExprSyntax, spellings: [String: String]
) -> (type: String, arguments: [(label: String?, value: ExprSyntax)])? {
    guard let call = expr.as(FunctionCallExprSyntax.self),
          call.trailingClosure == nil else { return nil }
    let spelling: String?
    if let reference = call.calledExpression
        .as(DeclReferenceExprSyntax.self) {
        spelling = reference.baseName.text
    } else if let member = call.calledExpression
        .as(MemberAccessExprSyntax.self) {
        spelling = member.trimmedDescription.filter { $0 != " " }
    } else {
        spelling = nil
    }
    guard let spelling, let type = spellings[spelling] else {
        return nil
    }
    return (type, call.arguments.map {
        (label: $0.label?.text, value: $0.expression)
    })
}

/// The nested struct type of a field, from its annotation
/// or from the value its default constructs.
func macroFieldStructType(
    _ field: MacroStructField, spellings: [String: String]
) -> String? {
    macroStructType(ofAnnotation: field.annotation, spellings: spellings)
        ?? field.initial.flatMap {
            macroConstructor($0, spellings: spellings)?.type
        }
}

/// The leaf fields of a value of `type`, in declaration
/// order. A recursive type, an unknown or unlabelled
/// memberwise argument, and a field with neither argument
/// nor default are diagnostics, as in the source frontend.
func macroStructLeaves(
    of type: String,
    arguments: [(label: String?, value: ExprSyntax)]?,
    types: [String: MacroStructType],
    spellings: [String: String],
    node: Syntax,
    stack: [String] = []
) throws -> [MacroStructLeaf] {
    guard !stack.contains(type) else {
        throw ModelDiagnostic(
            node: node,
            message: "nested struct '\(type)' contains itself; "
                + "a recursive value would expand to infinitely "
                + "many field variables")
    }
    guard let decl = types[type] else {
        throw ModelDiagnostic(
            node: node, message: "unknown nested struct '\(type)'")
    }
    var given: [String: ExprSyntax] = [:]
    for argument in arguments ?? [] {
        guard let label = argument.label else {
            throw ModelDiagnostic(
                node: Syntax(argument.value),
                message: "memberwise initializer arguments are "
                    + "labelled by field, as '\(type)(done: 0)'")
        }
        guard decl.fields.contains(where: { $0.name == label }) else {
            throw ModelDiagnostic(
                node: Syntax(argument.value),
                message: "'\(type)' has no field '\(label)'; its "
                    + "fields are "
                    + decl.fields.map(\.name).joined(separator: ", "))
        }
        guard given[label] == nil else {
            throw ModelDiagnostic(
                node: Syntax(argument.value),
                message: "field '\(label)' of '\(type)' is given twice")
        }
        given[label] = argument.value
    }
    var result: [MacroStructLeaf] = []
    for field in decl.fields {
        let suffix = capitalisedMacroName(field.name)
        let givenValue = given[field.name]
        if let fieldType = macroFieldStructType(
            field, spellings: spellings) {
            let givenConstructor = givenValue.flatMap {
                macroConstructor($0, spellings: spellings)
            }
            if let givenValue, givenConstructor == nil {
                throw ModelDiagnostic(
                    node: Syntax(givenValue),
                    message: "field '\(field.name)' of '\(type)' "
                        + "is a '\(fieldType)' value; construct "
                        + "it as '\(field.name): \(fieldType)(...)'")
            }
            if let givenConstructor,
               givenConstructor.type != fieldType {
                throw ModelDiagnostic(
                    node: givenValue.map { Syntax($0) } ?? field.node,
                    message: "field '\(field.name)' of '\(type)' "
                        + "is a '\(fieldType)', not a "
                        + "'\(givenConstructor.type)'")
            }
            let defaultConstructor = field.initial.flatMap {
                macroConstructor($0, spellings: spellings)
            }
            if givenValue == nil, field.initial != nil,
               defaultConstructor == nil {
                throw ModelDiagnostic(
                    node: field.node,
                    message: "field '\(field.name)' of '\(type)' "
                        + "is a '\(fieldType)' value; its default "
                        + "must construct one, as '= \(fieldType)()'")
            }
            guard let subArguments = givenConstructor?.arguments
                ?? defaultConstructor?.arguments else {
                throw ModelDiagnostic(
                    node: node,
                    message: "field '\(field.name)' of '\(type)' "
                        + "has no default; give it a value, as "
                        + "'\(field.name): \(fieldType)()'")
            }
            let subLeaves = try macroStructLeaves(
                of: fieldType, arguments: subArguments,
                types: types, spellings: spellings, node: node,
                stack: stack + [type])
            result += subLeaves.map {
                MacroStructLeaf(
                    suffix: suffix + $0.suffix,
                    annotation: $0.annotation, initial: $0.initial,
                    isVar: field.isVar && $0.isVar)
            }
            continue
        }
        if let annotation = field.annotation,
           macroAnnotationMentionsStruct(
               annotation, spellings: spellings) {
            throw ModelDiagnostic(
                node: field.node,
                message: "field '\(field.name)' of '\(type)' "
                    + "cannot hold a collection or optional of "
                    + "nested struct values; declare the value "
                    + "as its own field")
        }
        if let givenValue,
           macroConstructor(givenValue, spellings: spellings) != nil {
            throw ModelDiagnostic(
                node: Syntax(givenValue),
                message: "field '\(field.name)' of '\(type)' is "
                    + "not a nested struct value; give it a "
                    + "value of its own type")
        }
        guard let initial = givenValue ?? field.initial else {
            throw ModelDiagnostic(
                node: node,
                message: "field '\(field.name)' of '\(type)' has "
                    + "no default; give it a value, as "
                    + "'\(field.name): 0'")
        }
        result.append(MacroStructLeaf(
            suffix: suffix, annotation: field.annotation,
            initial: initial, isVar: field.isVar))
    }
    return result
}

/// The flat-name suffixes and annotations of a type's leaf
/// fields, without needing field values.
func macroLeafSuffixes(
    of type: String,
    types: [String: MacroStructType],
    spellings: [String: String],
    node: Syntax,
    stack: [String] = []
) throws -> [(suffix: String, annotation: String?)] {
    guard !stack.contains(type) else {
        throw ModelDiagnostic(
            node: node,
            message: "nested struct '\(type)' contains itself; "
                + "a recursive value would expand to infinitely "
                + "many field variables")
    }
    guard let decl = types[type] else { return [] }
    var result: [(suffix: String, annotation: String?)] = []
    for field in decl.fields {
        let suffix = capitalisedMacroName(field.name)
        if let fieldType = macroFieldStructType(
            field, spellings: spellings) {
            result += try macroLeafSuffixes(
                of: fieldType, types: types, spellings: spellings,
                node: node, stack: stack + [type]
            ).map { (suffix: suffix + $0.suffix, annotation: $0.annotation) }
        } else {
            result.append((suffix: suffix, annotation: field.annotation))
        }
    }
    return result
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
    var helpers: Set<String> = []
    /// Record views by name, with their field names, so a
    /// field read can be recognised (and an unknown field
    /// diagnosed) wherever it is written.
    var recordViews: [String: [String]] = [:]
    /// Annotation spellings by member name, where written: the
    /// switch translation needs a subject's type to spell an
    /// implicit enum-case pattern as a term.
    var types: [String: String] = [:]
    /// Helper parameter annotation spellings by helper name,
    /// so a literal argument gets its expected type.
    var helperParameterTypes: [String: [String]] = [:]
    /// Nested struct types by flat name, and every qualified
    /// spelling of each (`Job.Progress`) to the flat name.
    var structTypes: [String: MacroStructType] = [:]
    var structSpellings: [String: String] = [:]
    /// Stored properties holding a nested struct value, by
    /// property name to the type's flat name. The property
    /// itself is no handle; its leaf fields are, under their
    /// flat names in `variables` / `constants`.
    var structStates: [String: String] = [:]
    /// Tuple element labels by member name, and by helper
    /// name for its return value.
    var tupleLabels: [String: [String?]] = [:]
    var helperReturnTupleLabels: [String: [String?]] = [:]

    var context: ExprContext {
        ExprContext(
            variables: variables, constants: constants, derived: derived,
            helpers: helpers, recordViews: recordViews, types: types,
            helperParameterTypes: helperParameterTypes,
            structTypes: structTypes, structSpellings: structSpellings,
            structStates: structStates,
            parameters: [], parameterTypes: [:], locals: [],
            tupleLabels: tupleLabels,
            helperReturnTupleLabels: helperReturnTupleLabels,
            substitutions: [:], beforeParameter: nil,
            recursingHelper: nil
        )
    }

    /// Registers a nested struct type and, recursively, the
    /// struct types nested in it. Best-effort in the prescan;
    /// `collectNestedStruct` validates the declaration.
    mutating func registerStructType(
        _ decl: StructDeclSyntax, parentChain: [String]
    ) {
        let name = decl.name.text
        var fields: [MacroStructField] = []
        for member in decl.memberBlock.members {
            if let nested = member.decl.as(StructDeclSyntax.self) {
                registerStructType(
                    nested, parentChain: parentChain + [name])
            } else if let variable = member.decl
                .as(VariableDeclSyntax.self),
                variable.bindings.count == 1,
                let binding = variable.bindings.first,
                let fieldName = binding.pattern
                    .as(IdentifierPatternSyntax.self)?.identifier.text,
                binding.accessorBlock == nil {
                fields.append(MacroStructField(
                    name: fieldName,
                    annotation: binding.typeAnnotation?.type
                        .trimmedDescription,
                    initial: binding.initializer?.value,
                    isVar: variable.bindingSpecifier.text == "var",
                    node: Syntax(member.decl)))
            }
        }
        if structTypes[name] == nil {
            structTypes[name] = MacroStructType(
                name: name, fields: fields, node: Syntax(decl))
        }
        structSpellings[name] = name
        for start in parentChain.indices {
            let spelling = (Array(parentChain[start...]) + [name])
                .joined(separator: ".")
            structSpellings[spelling] = name
        }
        if parentChain.count == 1 {
            structSpellings["Self.\(name)"] = name
        }
    }

    /// Registers member names and annotation spellings before any
    /// body is translated, so a member may read a variable,
    /// computed property, or helper declared below it, as in the
    /// source frontend. Classification here is best-effort;
    /// `collect` re-checks each member and diagnoses properly.
    mutating func prescan(
        _ members: MemberBlockItemListSyntax, structName: String
    ) {
        // Nested struct types first, so a stored property of
        // such a type is recognised wherever it stands.
        for member in members {
            if let nested = member.decl.as(StructDeclSyntax.self) {
                registerStructType(nested, parentChain: [structName])
            }
        }
        for member in members {
            // A record view's fields, registered before any
            // body is translated so a field read is recognised
            // wherever it stands. Best-effort, as the rest of
            // the prescan: `collect` diagnoses the shape.
            if let fields = recordViewFields(member.decl) {
                recordViews[fields.name] = fields.fields
            }
            if let variable = member.decl.as(VariableDeclSyntax.self) {
                let isVar = variable.bindingSpecifier.text == "var"
                for binding in variable.bindings {
                    guard let name = binding.pattern
                        .as(IdentifierPatternSyntax.self)?.identifier.text
                    else { continue }
                    if let annotation = binding.typeAnnotation?.type {
                        types[name] = annotation.trimmedDescription
                        if let labels = macroTupleLabels(of: annotation) {
                            tupleLabels[name] = labels
                        }
                    }
                    if binding.accessorBlock != nil {
                        derived.insert(name)
                    } else if let structType = macroStructType(
                        ofAnnotation: binding.typeAnnotation?.type
                            .trimmedDescription,
                        spellings: structSpellings)
                        ?? (binding.initializer?.value).flatMap({
                            macroConstructor(
                                $0, spellings: structSpellings)?.type
                        }) {
                        // A nested-struct property: its leaf
                        // fields are the handles, under their
                        // flat names. Best-effort here;
                        // `collectVariable` diagnoses the
                        // declaration properly.
                        structStates[name] = structType
                        types[name] = nil
                        let arguments = (binding.initializer?.value)
                            .flatMap {
                                macroConstructor(
                                    $0, spellings: structSpellings)?
                                    .arguments
                            }
                        if let leaves = try? macroStructLeaves(
                            of: structType, arguments: arguments,
                            types: structTypes,
                            spellings: structSpellings,
                            node: Syntax(binding)) {
                            for leaf in leaves {
                                let flat = name + leaf.suffix
                                if isVar {
                                    variables.insert(flat)
                                } else {
                                    constants.insert(flat)
                                }
                                if let annotation = leaf.annotation {
                                    types[flat] = annotation
                                }
                            }
                        }
                    } else if isVar {
                        variables.insert(name)
                    } else {
                        constants.insert(name)
                    }
                }
            } else if let function = member.decl.as(FunctionDeclSyntax.self) {
                let isMutating = function.modifiers.contains {
                    $0.name.text == "mutating"
                }
                let returnType = function.signature.returnClause?
                    .type.trimmedDescription
                let parameterCount = function.signature
                    .parameterClause.parameters.count
                if !isMutating, returnType != nil {
                    helperParameterTypes[function.name.text] =
                        function.signature.parameterClause.parameters
                        .map { $0.type.trimmedDescription }
                }
                guard !isMutating, let returnType else { continue }
                if let returnSyntax = function.signature
                    .returnClause?.type,
                   let labels = macroTupleLabels(of: returnSyntax) {
                    if parameterCount == 0 {
                        tupleLabels[function.name.text] = labels
                    } else {
                        helperReturnTupleLabels[function.name.text]
                            = labels
                    }
                }
                if parameterCount == 0, returnType != "Bool" {
                    derived.insert(function.name.text)
                    types[function.name.text] = returnType
                } else if (1...4).contains(parameterCount) {
                    helpers.insert(function.name.text)
                }
            }
        }
    }

    mutating func collect(
        _ decl: DeclSyntax, context: some MacroExpansionContext
    ) throws {
        if let variable = decl.as(VariableDeclSyntax.self) {
            try collectVariable(variable)
        } else if let function = decl.as(FunctionDeclSyntax.self) {
            try collectFunction(function)
        } else if let enumDecl = decl.as(EnumDeclSyntax.self) {
            try collectNestedEnum(enumDecl)
        } else if let structDecl = decl.as(StructDeclSyntax.self) {
            try collectNestedStruct(structDecl)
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

    /// A nested enum is a finite domain declared inside the
    /// struct, as in the source frontend. It generates no
    /// handle: its declaration reaches the model through the
    /// terms that reference it (the DSL collects it from the
    /// `ModelEnum` conformance), so this only checks the
    /// annotation is there and no tag is misplaced on it.
    /// `@Model(symmetric: Phase.self)` marks its cases
    /// interchangeable, as a top-level enum's does.
    mutating func collectNestedEnum(_ decl: EnumDeclSyntax) throws {
        order += 1
        let name = decl.name.text
        var attributeNames: [String] = []
        for element in decl.attributes {
            guard case .attribute(let attribute) = element,
                  let attributeName = attribute.attributeName
                      .as(IdentifierTypeSyntax.self)?.name.text
            else { continue }
            attributeNames.append(attributeName)
        }
        let tags = try Tags(decl.attributes)
        if let tag = tags.names.first(where: { $0 != "Symmetric" }) {
            throw ModelDiagnostic(
                node: Syntax(decl.enumKeyword),
                message: "@\(tag) cannot annotate an enum; only "
                    + "@ModelEnum and @Symmetric go on a nested enum"
            )
        }
        guard attributeNames.contains("ModelEnum") else {
            throw ModelDiagnostic(
                node: Syntax(decl.enumKeyword),
                message: "nested enum '\(name)' needs '@ModelEnum' so "
                    + "it conforms to ModelEnum, as a top-level "
                    + "model enum does"
            )
        }
        if tags.names.filter({ $0 == "Symmetric" }).count > 1 {
            throw ModelDiagnostic(
                node: Syntax(decl.enumKeyword),
                message: "duplicate tag '@Symmetric' on '\(name)'"
            )
        }
        if tags.symmetric {
            // The attribute argument of `@Model(symmetric:)`
            // cannot name a type nested in the struct it
            // annotates, so the tag on the enum itself is the
            // spelling; it generates the same component.
            components.append(["TLASwift.Symmetric(\(name).self)"])
        }
    }

    /// A nested struct type: stored fields only, held as
    /// state through a property of the type, whose leaf
    /// fields are the handles. It generates no handle or
    /// component itself; this validates the declaration, so
    /// a method, computed property, tag, or nested enum
    /// inside it is a diagnostic, never silently ignored.
    mutating func collectNestedStruct(
        _ decl: StructDeclSyntax
    ) throws {
        order += 1
        let name = decl.name.text
        let tags = try Tags(decl.attributes)
        if let tag = tags.names.first {
            throw ModelDiagnostic(
                node: Syntax(decl.structKeyword),
                message: "@\(tag) cannot annotate nested struct "
                    + "'\(name)'; tags go above an action or a "
                    + "Bool predicate")
        }
        if decl.genericParameterClause != nil {
            throw unsupported(decl, "a generic nested struct")
        }
        var seenFields: Set<String> = []
        for member in decl.memberBlock.members {
            if let nested = member.decl.as(StructDeclSyntax.self) {
                try collectNestedStruct(nested)
                continue
            }
            if member.decl.is(EnumDeclSyntax.self) {
                throw ModelDiagnostic(
                    node: Syntax(member.decl),
                    message: "a nested enum inside '\(name)' is "
                        + "not supported; declare it in the "
                        + "@Model struct with '@ModelEnum'")
            }
            guard let variable = member.decl
                .as(VariableDeclSyntax.self) else {
                throw ModelDiagnostic(
                    node: Syntax(member.decl),
                    message: "nested struct '\(name)' holds "
                        + "stored fields only; methods and "
                        + "initializers are not part of the model")
            }
            let fieldTags = try Tags(variable.attributes)
            if let tag = fieldTags.names.first {
                throw ModelDiagnostic(
                    node: Syntax(variable),
                    message: "@\(tag) cannot annotate a field "
                        + "of nested struct '\(name)'; tags go "
                        + "above an action or a Bool predicate")
            }
            if variable.modifiers.contains(where: {
                ["static", "class", "lazy"].contains($0.name.text)
            }) {
                throw unsupported(
                    variable, "a static or lazy field")
            }
            for binding in variable.bindings {
                guard let fieldName = binding.pattern
                    .as(IdentifierPatternSyntax.self)?
                    .identifier.text else {
                    throw unsupported(
                        binding.pattern, "this field pattern")
                }
                guard binding.accessorBlock == nil else {
                    throw ModelDiagnostic(
                        node: Syntax(variable),
                        message: "field '\(fieldName)' of "
                            + "'\(name)' is computed; a nested "
                            + "struct holds stored fields only")
                }
                guard seenFields.insert(fieldName).inserted else {
                    throw ModelDiagnostic(
                        node: Syntax(variable),
                        message: "nested struct '\(name)' "
                            + "declares field '\(fieldName)' twice")
                }
                if binding.typeAnnotation == nil,
                   binding.initializer == nil {
                    throw ModelDiagnostic(
                        node: Syntax(variable),
                        message: "field '\(fieldName)' of "
                            + "'\(name)' needs a type annotation "
                            + "or a default value, as "
                            + "'var \(fieldName): Int'")
                }
            }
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
                try validateComputedTags(tags, name: name, decl: decl)
                let body = try computedBody(accessorBlock, name: name)
                if let refines = tags.refines {
                    components.append([try refinementComponent(
                        name: name, refines: refines, body: body,
                        context: context, line: line)])
                    continue
                }
                let annotation = binding.typeAnnotation?.type
                    .trimmedDescription
                if let annotation,
                   macroAnnotationMentionsStruct(
                       annotation, spellings: structSpellings) {
                    throw ModelDiagnostic(
                        node: Syntax(decl),
                        message: "a nested struct value cannot "
                            + "be a computed property; it is held "
                            + "as state through a stored property "
                            + "and read field by field")
                }
                if tags.view,
                   annotation.map(compactType) == "[String:Any]" {
                    handles.append(Handle(
                        name: name,
                        declaration: try recordViewComponent(
                            name: name, body: body,
                            context: context, line: line),
                        isDerived: true))
                    derived.insert(name)
                    continue
                }
                let view = tags.view ? ", view: true" : ""
                let declaration: String
                switch try predicateBody(
                    body, context: context, expectedType: annotation) {
                case .term(let term):
                    declaration = "let \(name) = TLASwift.Derived("
                        + "\"\(name)\", \(term)\(view), line: \(line))"
                case .statements(let lines):
                    guard let annotation else {
                        throw ModelDiagnostic(
                            node: Syntax(decl),
                            message: "computed property '\(name)' "
                                + "with a statement body needs a "
                                + "type annotation")
                    }
                    declaration = "let \(name): "
                        + "TLASwift.Derived<\(try dslTypeSpelling(annotation))> = "
                        + "TLASwift.Derived(\"\(name)\"\(view), "
                        + "line: \(line)) {\n"
                        + lines.map { "            \($0)" }
                            .joined(separator: "\n")
                        + "\n        }"
                }
                handles.append(Handle(
                    name: name, declaration: declaration,
                    isDerived: true
                ))
                derived.insert(name)
                if tags.invariant || tags.predicateKind != nil
                    || tags.actionConstraint {
                    guard annotation == "Bool" else {
                        throw ModelDiagnostic(
                            node: Syntax(decl),
                            message: "predicate '\(name)' must "
                                + "return Bool")
                    }
                    components.append([try computedPredicateComponent(
                        name: name, tags: tags, line: line)])
                }
                continue
            }
            if let tag = tags.names.first {
                throw ModelDiagnostic(
                    node: Syntax(decl),
                    message: storedTagMessage(tag, name: name))
            }
            guard let initial = binding.initializer?.value else {
                throw ModelDiagnostic(
                    node: Syntax(binding),
                    message: "state variable '\(name)' needs an initial "
                        + "value for the model"
                )
            }
            let annotation = binding.typeAnnotation?.type.trimmedDescription
            let annotatedStruct = macroStructType(
                ofAnnotation: annotation, spellings: structSpellings)
            let constructed = macroConstructor(
                initial, spellings: structSpellings)
            if annotatedStruct != nil || constructed != nil {
                // A nested-struct property: one flat handle
                // per leaf field, in declaration order, at
                // the property's place. A `let` field of a
                // `var` value is still a variable (assigning
                // the whole value replaces it); only a direct
                // field assignment is refused, in translation.
                guard let structType = annotatedStruct
                    ?? constructed?.type else { continue }
                guard let constructed else {
                    throw ModelDiagnostic(
                        node: Syntax(binding),
                        message: "'\(name)' is a '\(structType)' "
                            + "value; initialise it by "
                            + "constructing one, as "
                            + "'= \(structType)()'")
                }
                guard constructed.type == structType else {
                    throw ModelDiagnostic(
                        node: Syntax(binding),
                        message: "'\(name)' is annotated "
                            + "'\(structType)' but initialised "
                            + "with a '\(constructed.type)'")
                }
                let leaves = try macroStructLeaves(
                    of: structType, arguments: constructed.arguments,
                    types: structTypes, spellings: structSpellings,
                    node: Syntax(binding))
                for (index, leaf) in leaves.enumerated() {
                    if index > 0 { order += 1 }
                    let flat = name + leaf.suffix
                    let generic = try leaf.annotation.map {
                        "<\(try dslTypeSpelling($0))>"
                    } ?? ""
                    let declaration = try initialDeclaration(
                        name: flat, annotation: leaf.annotation,
                        initial: leaf.initial, generic: generic,
                        isVar: isVar, line: order)
                    handles.append(Handle(
                        name: flat, declaration: declaration,
                        isDerived: false))
                    if isVar {
                        variables.insert(flat)
                    } else {
                        constants.insert(flat)
                    }
                    if let leafAnnotation = leaf.annotation {
                        types[flat] = leafAnnotation
                    }
                }
                structStates[name] = structType
                continue
            }
            if let annotation,
               macroAnnotationMentionsStruct(
                   annotation, spellings: structSpellings) {
                throw ModelDiagnostic(
                    node: Syntax(binding),
                    message: "'\(name)' cannot hold a collection "
                        + "or optional of nested struct values; "
                        + "declare the value as its own property")
            }
            let generic = try annotation.map {
                "<\(try dslTypeSpelling($0))>"
            } ?? ""
            let declaration = try initialDeclaration(
                name: name, annotation: annotation, initial: initial,
                generic: generic, isVar: isVar, line: line)
            handles.append(Handle(
                name: name, declaration: declaration, isDerived: false))
            if isVar {
                variables.insert(name)
            } else {
                constants.insert(name)
            }
        }
    }

    /// Tag placement on a computed property, mirroring the
    /// source frontend: predicate tags and `@View` /
    /// `@Refines` belong here, action tags and `@Always`
    /// (which needs the before state) do not. A tag in the
    /// wrong place is a diagnostic, never silently ignored.
    func validateComputedTags(
        _ tags: Tags, name: String, decl: VariableDeclSyntax
    ) throws {
        if tags.always {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "@Always on '\(name)' needs the state "
                    + "before the step, which a computed "
                    + "property cannot take; write a method, "
                    + "e.g. 'func \(name)(before: BeforeState) "
                    + "-> Bool'")
        }
        for tag in tags.names
        where ["Action", "Fair", "StrongFair", "Bounded"].contains(tag) {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "@\(tag) can only annotate an action; "
                    + "'\(name)' is a computed property")
        }
        if tags.symmetric {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "@Symmetric can only annotate a nested "
                    + "enum; '\(name)' is a computed property")
        }
        let predicateTags = (tags.invariant ? 1 : 0)
            + (tags.predicateKind == nil ? 0 : 1)
            + (tags.actionConstraint ? 1 : 0)
        if predicateTags > 1 {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "'\(name)' cannot carry more than one "
                    + "predicate tag")
        }
        if tags.view, predicateTags > 0 || tags.refines != nil {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "@View on '\(name)' cannot combine "
                    + "with another tag")
        }
        if tags.refines != nil, predicateTags > 0 {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "@Refines on '\(name)' cannot combine "
                    + "with another tag")
        }
        if tags.variant != nil || !tags.via.isEmpty {
            switch tags.predicateKind {
            case .eventually, .alwaysEventually,
                 .eventuallyAlways, .leadsTo:
                break
            case .constraint, nil:
                throw ModelDiagnostic(
                    node: Syntax(decl),
                    message: "@Variant/@Via on '\(name)' must "
                        + "accompany @Eventually, "
                        + "@AlwaysEventually, "
                        + "@EventuallyAlways, or @LeadsTo")
            }
        }
    }

    func storedTagMessage(_ tag: String, name: String) -> String {
        switch tag {
        case "Action", "Fair", "StrongFair", "Bounded":
            return "@\(tag) can only annotate an action; "
                + "'\(name)' is a stored property"
        case "View", "Refines":
            return "@\(tag) can only annotate a computed "
                + "property; '\(name)' is a stored property"
        case "Variant", "Via":
            return "@\(tag) goes beside a temporal predicate "
                + "tag, not on a stored property"
        case "Symmetric":
            return "@Symmetric can only annotate a nested enum; "
                + "'\(name)' is a stored property"
        default:
            return "@\(tag) can only annotate a Bool predicate; "
                + "'\(name)' is a stored property"
        }
    }

    /// The predicate component a tagged computed Bool
    /// carries, reading the derived operator by name, as
    /// the source frontend's tagged computed property does.
    func computedPredicateComponent(
        name: String, tags: Tags, line: Int
    ) throws -> String {
        var variantArgument = ""
        if let variant = tags.variant {
            variantArgument = ", variant: "
                + (try translateExpr(variant, context: context))
        }
        var viaArgument = ""
        if !tags.via.isEmpty {
            let terms = try tags.via.map {
                try translateExpr($0, context: context)
            }
            viaArgument = ", via: [" + terms.joined(separator: ", ") + "]"
        }
        let term = name
        switch tags.predicateKind {
        case .eventually:
            return "TLASwift.Eventually(\(term)\(variantArgument)\(viaArgument), line: \(line))"
        case .alwaysEventually:
            return "TLASwift.AlwaysEventually(\(term)\(variantArgument)\(viaArgument), line: \(line))"
        case .eventuallyAlways:
            return "TLASwift.EventuallyAlways(\(term)\(variantArgument)\(viaArgument), line: \(line))"
        case .leadsTo(let target):
            return "TLASwift.LeadsTo(\(term), "
                + "to: \"\(target)\"\(variantArgument)\(viaArgument), line: \(line))"
        case .constraint:
            return "TLASwift.Constraint(\(term), line: \(line))"
        case nil:
            if tags.actionConstraint {
                return "TLASwift.ActionConstraint(\(term), line: \(line))"
            }
            return "TLASwift.Invariant(\(term), line: \(line))"
        }
    }

    /// A stored property's handle declaration. A literal
    /// initial value stays the concrete Swift value; an
    /// expression in the model subset becomes an initial
    /// term, as the source frontend reads it (`let limit =
    /// 1 + 1` is `limit == 1 + 1`, not `limit == 2`). An
    /// expression outside the subset (a global constant)
    /// keeps the concrete reading:
    /// its value is fixed before the model runs.
    func initialDeclaration(
        name: String, annotation: String?, initial: ExprSyntax,
        generic: String, isVar: Bool, line: Int
    ) throws -> String {
        let constructor = isVar ? "Var" : "Constant"
        func concrete() -> String {
            let label = isVar ? "initial: " : ""
            return "let \(name) = TLASwift.\(constructor)\(generic)("
                + "\"\(name)\", \(label)\(initial.trimmedDescription), "
                + "line: \(line))"
        }
        func term(_ translated: String) -> String {
            let label = isVar ? "initialTerm: " : "term: "
            return "let \(name) = TLASwift.\(constructor)\(generic)("
                + "\"\(name)\", \(label)\(translated), line: \(line))"
        }
        if initial.is(NilLiteralExprSyntax.self)
            || initial.is(IntegerLiteralExprSyntax.self)
            || initial.is(BooleanLiteralExprSyntax.self) {
            return concrete()
        }
        if let literal = initial.as(StringLiteralExprSyntax.self),
           literal.segments.allSatisfy({
               if case .stringSegment = $0 { return true }
               return false
           }) {
            return concrete()
        }
        if let member = initial.as(MemberAccessExprSyntax.self),
           member.declName.baseName.text != "allCases" {
            return concrete()
        }
        if let prefix = initial.as(PrefixOperatorExprSyntax.self),
           prefix.expression.is(IntegerLiteralExprSyntax.self) {
            return concrete()
        }
        do {
            return term(try translateExpr(
                initial, context: context, expectedType: annotation))
        } catch {
            return concrete()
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
        if decl.genericParameterClause != nil
            || decl.signature.effectSpecifiers != nil {
            throw unsupported(decl, "a generic, async, or throwing method")
        }
        guard let body = decl.body else {
            throw unsupported(decl, "a method without a body")
        }
        let name = decl.name.text
        if tags.symmetric {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "@Symmetric can only annotate a nested "
                    + "enum; '\(name)' is a method"
            )
        }
        let isMutating = decl.modifiers.contains { $0.name.text == "mutating" }
        let returnType = decl.signature.returnClause?.type.trimmedDescription
        let parameters = Array(decl.signature.parameterClause.parameters)
        for parameter in parameters
        where macroAnnotationMentionsStruct(
            parameter.type.trimmedDescription,
            spellings: structSpellings) {
            throw ModelDiagnostic(
                node: Syntax(parameter),
                message: "a nested struct value cannot be a "
                    + "parameter; it is held as state through "
                    + "a stored property and read field by field")
        }
        if let returnType,
           macroAnnotationMentionsStruct(
               returnType, spellings: structSpellings) {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "a nested struct value cannot be a "
                    + "return value; it is held as state "
                    + "through a stored property and read "
                    + "field by field")
        }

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

        // A `@View` method: the projected state as a derived
        // operator, or a record view's fields as a
        // `RecordView` handle, as the computed-property form
        // is. The source frontend's `@view` function.
        if tags.view {
            guard parameters.isEmpty, !isMutating,
                  let returnType, returnType != "Void",
                  returnType != "()"
            else {
                throw ModelDiagnostic(
                    node: Syntax(decl),
                    message: "@View on '\(name)' annotates a "
                        + "parameterless method returning the "
                        + "projected state, or a computed property")
            }
            guard tags.names == ["View"] else {
                throw ModelDiagnostic(
                    node: Syntax(decl),
                    message: "@View on '\(name)' cannot combine "
                        + "with another tag")
            }
            if compactType(returnType) == "[String:Any]" {
                handles.append(Handle(
                    name: name,
                    declaration: try recordViewComponent(
                        name: name, body: body.statements,
                        context: context, line: line),
                    isDerived: true))
            } else {
                let declaration: String
                switch try predicateBody(
                    body.statements, context: context,
                    expectedType: returnType) {
                case .term(let term):
                    declaration = "let \(name): "
                        + "TLASwift.Derived<\(try dslTypeSpelling(returnType))> = "
                        + "TLASwift.Derived"
                        + "(\"\(name)\", \(term), view: true, "
                        + "line: \(line))"
                case .statements(let lines):
                    declaration = "let \(name): "
                        + "TLASwift.Derived<\(try dslTypeSpelling(returnType))> = "
                        + "TLASwift.Derived(\"\(name)\", "
                        + "view: true, line: \(line)) {\n"
                        + lines.map { "            \($0)" }
                            .joined(separator: "\n")
                        + "\n        }"
                }
                handles.append(Handle(
                    name: name, declaration: declaration,
                    isDerived: true))
            }
            derived.insert(name)
            types[name] = returnType
            return
        }

        // A step predicate: `@Always` / `@ActionConstraint` on a
        // Bool method taking the before state. A labelled tuple
        // of the state variables is not valid Swift for a single
        // field, so the parameter is spelled `BeforeState` and
        // each `before.<variable>` read is that variable's type.
        if tags.always || tags.actionConstraint {
            let tagName = tags.always ? "@Always" : "@ActionConstraint"
            guard returnType == "Bool", !isMutating else {
                throw ModelDiagnostic(
                    node: Syntax(decl),
                    message: "\(tagName) predicate '\(name)' is a "
                        + "non-mutating method returning Bool"
                )
            }
            guard tags.predicateKind == nil, !tags.invariant,
                  !tags.fair, !tags.strongFair, !tags.view,
                  !tags.action, tags.bounds.isEmpty,
                  tags.variant == nil, tags.via.isEmpty
            else {
                throw ModelDiagnostic(
                    node: Syntax(decl),
                    message: "\(tagName) predicate '\(name)' cannot "
                        + "carry another tag"
                )
            }
            let constructor = tags.always ? "Always" : "ActionConstraint"
            if parameters.isEmpty {
                guard tags.actionConstraint else {
                    throw ModelDiagnostic(
                        node: Syntax(decl),
                        message: "@Always predicate '\(name)' takes "
                            + "the state before the step, e.g. "
                            + "'func \(name)(before: BeforeState) "
                            + "-> Bool'; a Bool predicate without "
                            + "parameters is already checked in "
                            + "every state"
                    )
                }
                switch try predicateBody(
                    body.statements, context: context,
                    expectedType: "Bool") {
                case .term(let term):
                    components.append([
                        "TLASwift.ActionConstraint(\"\(name)\", "
                            + "\(term), line: \(line))"
                    ])
                case .statements(let lines):
                    components.append(
                        ["TLASwift.ActionConstraint(\"\(name)\", "
                            + "line: \(line)) {"]
                            + lines.map { "    \($0)" } + ["}"])
                }
                return
            }
            guard parameters.count == 1,
                  let parameter = parameters.first,
                  parameter.ellipsis == nil,
                  parameter.defaultValue == nil
            else {
                throw ModelDiagnostic(
                    node: Syntax(decl),
                    message: "\(tagName) predicate '\(name)' takes "
                        + "the state before the step as one "
                        + "parameter, e.g. 'func \(name)(before: "
                        + "BeforeState) -> Bool'"
                )
            }
            let parameterType = parameter.type.trimmedDescription
            guard parameterType == "BeforeState"
                || parameterType == "TLASwift.BeforeState"
            else {
                throw ModelDiagnostic(
                    node: Syntax(parameter),
                    message: "\(tagName) predicate '\(name)' takes "
                        + "the state before the step as "
                        + "'before: BeforeState', reading it field "
                        + "by field as 'before.<variable>'"
                )
            }
            let beforeName = (parameter.secondName ?? parameter.firstName).text
            var stepContext = context
            stepContext.beforeParameter = beforeName
            let lines: [String]
            let closureLabel: String
            switch try predicateBody(
                body.statements, context: stepContext,
                expectedType: "Bool") {
            case .term(let term):
                lines = [term]
                closureLabel = ""
            case .statements(let statements):
                lines = statements
                closureLabel = "statements: "
            }
            components.append(
                ["TLASwift.\(constructor)(\"\(name)\", "
                    + "line: \(line), \(closureLabel)"
                    + "{ \(beforeName) in"]
                    + lines.map { "    \($0)" } + ["})"])
            return
        }

        // A pure helper: a non-mutating method returning a value
        // from its parameters (and constants and other helpers).
        // Reading state is the analyser's semantic error, as in
        // the source frontend; recursion is diagnosed here,
        // since the generated handle cannot see itself.
        if !isMutating, let returnType,
           returnType != "Void", returnType != "()",
           !parameters.isEmpty || returnType != "Bool",
           !tags.action, !tags.invariant, tags.predicateKind == nil,
           !tags.fair, !tags.strongFair, !tags.view,
           tags.bounds.isEmpty, tags.variant == nil,
           tags.via.isEmpty {
            var parameterNames: [String] = []
            var parameterDecls: [String] = []
            var parameterTypes: [String] = []
            for parameter in parameters {
                if parameter.ellipsis != nil || parameter.defaultValue != nil {
                    throw unsupported(parameter, "this parameter")
                }
                let internalName = (parameter.secondName
                    ?? parameter.firstName).text
                let label = parameter.firstName.text
                var paramDecl = "TLASwift.Param<"
                    + "\(try dslTypeSpelling(parameter.type))>"
                    + "(\"\(internalName)\""
                if label == "_" {
                    paramDecl += ", unlabeled: true"
                } else if label != internalName {
                    paramDecl += ", label: \"\(label)\""
                }
                paramDecl += ")"
                parameterNames.append(internalName)
                parameterDecls.append(paramDecl)
                parameterTypes.append(parameter.type.trimmedDescription)
            }
            var helperContext = context
            helperContext.parameters = Set(parameterNames)
            helperContext.parameterTypes = Dictionary(
                uniqueKeysWithValues: zip(
                    parameterNames, parameterTypes))
            for (parameter, parameterName)
                in zip(parameters, parameterNames) {
                if let labels = macroTupleLabels(of: parameter.type) {
                    helperContext.parameterTupleLabels[parameterName]
                        = labels
                }
            }
            helperContext.recursingHelper = name
            let helperBody = try predicateBody(
                body.statements, context: helperContext,
                expectedType: returnType)
            if parameters.isEmpty {
                // A parameterless returning method is a derived
                // operator, as a computed property is.
                let declaration: String
                switch helperBody {
                case .term(let term):
                    declaration = "let \(name): "
                        + "TLASwift.Derived<\(try dslTypeSpelling(returnType))> = "
                        + "TLASwift.Derived"
                        + "(\"\(name)\", \(term), line: \(line))"
                case .statements(let lines):
                    declaration = "let \(name): "
                        + "TLASwift.Derived<\(try dslTypeSpelling(returnType))> = "
                        + "TLASwift.Derived(\"\(name)\", "
                        + "line: \(line)) {\n"
                        + lines.map { "            \($0)" }
                            .joined(separator: "\n")
                        + "\n        }"
                }
                handles.append(Handle(
                    name: name, declaration: declaration,
                    isDerived: true
                ))
                derived.insert(name)
                types[name] = returnType
                return
            }
            let generics = try (parameterTypes + [returnType])
                .map { try dslTypeSpelling($0) }
                .joined(separator: ", ")
            let params = parameterDecls.joined(separator: ", ")
            let closureParams = parameterNames.joined(separator: ", ")
            let declaration: String
            switch helperBody {
            case .term(let term):
                declaration = "let \(name): "
                    + "TLASwift.Helper<\(generics)> = "
                    + "TLASwift.Helper"
                    + "(\"\(name)\", \(params), line: \(line)) "
                    + "{ \(closureParams) in \(term) }"
            case .statements(let lines):
                declaration = "let \(name): "
                    + "TLASwift.Helper<\(generics)> = "
                    + "TLASwift.Helper"
                    + "(\"\(name)\", \(params), line: \(line)) "
                    + "{ \(closureParams) in\n"
                    + lines.map { "            \($0)" }
                        .joined(separator: "\n")
                    + "\n        }"
            }
            handles.append(Handle(
                name: name, declaration: declaration,
                isDerived: true
            ))
            helpers.insert(name)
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
            let predicate = try predicateBody(
                body.statements, context: context,
                expectedType: "Bool")
            var variantArgument = ""
            if let variant = tags.variant {
                switch tags.predicateKind {
                case .eventually, .alwaysEventually,
                     .eventuallyAlways, .leadsTo:
                    variantArgument = ", variant: "
                        + (try translateExpr(
                            variant, context: context))
                case .constraint, nil:
                    throw ModelDiagnostic(
                        node: Syntax(decl),
                        message: "@Variant on '\(name)' must "
                            + "accompany @Eventually, "
                            + "@AlwaysEventually, "
                            + "@EventuallyAlways, or @LeadsTo; "
                            + "it ranks states for that "
                            + "property's proof"
                    )
                }
            }
            var viaArgument = ""
            if !tags.via.isEmpty {
                switch tags.predicateKind {
                case .eventually, .alwaysEventually,
                     .eventuallyAlways, .leadsTo:
                    let terms = try tags.via.map {
                        try translateExpr($0, context: context)
                    }
                    viaArgument = ", via: ["
                        + terms.joined(separator: ", ") + "]"
                case .constraint, nil:
                    throw ModelDiagnostic(
                        node: Syntax(decl),
                        message: "@Via on '\(name)' must "
                            + "accompany @Eventually, "
                            + "@AlwaysEventually, "
                            + "@EventuallyAlways, or @LeadsTo; "
                            + "it names an intermediate "
                            + "predicate for that property's "
                            + "proof chain"
                    )
                }
            }
            switch predicate {
            case .term(let term):
                let component: String
                switch tags.predicateKind {
                case .eventually:
                    component = "TLASwift.Eventually(\"\(name)\", \(term)\(variantArgument)\(viaArgument), line: \(line))"
                case .alwaysEventually:
                    component = "TLASwift.AlwaysEventually(\"\(name)\", \(term)\(variantArgument)\(viaArgument), line: \(line))"
                case .eventuallyAlways:
                    component = "TLASwift.EventuallyAlways(\"\(name)\", \(term)\(variantArgument)\(viaArgument), line: \(line))"
                case .leadsTo(let target):
                    component = "TLASwift.LeadsTo(\"\(name)\", \(term), "
                        + "to: \"\(target)\"\(variantArgument)\(viaArgument), line: \(line))"
                case .constraint:
                    component = "TLASwift.Constraint(\"\(name)\", \(term), line: \(line))"
                case nil:
                    component = "TLASwift.Invariant(\"\(name)\", \(term), line: \(line))"
                }
                components.append([component])
            case .statements(let lines):
                let header: String
                switch tags.predicateKind {
                case .eventually:
                    header = "TLASwift.Eventually(\"\(name)\"\(variantArgument)\(viaArgument), line: \(line)) {"
                case .alwaysEventually:
                    header = "TLASwift.AlwaysEventually(\"\(name)\"\(variantArgument)\(viaArgument), line: \(line)) {"
                case .eventuallyAlways:
                    header = "TLASwift.EventuallyAlways(\"\(name)\"\(variantArgument)\(viaArgument), line: \(line)) {"
                case .leadsTo(let target):
                    header = "TLASwift.LeadsTo(\"\(name)\", "
                        + "to: \"\(target)\"\(variantArgument)\(viaArgument), line: \(line)) {"
                case .constraint:
                    header = "TLASwift.Constraint(\"\(name)\", line: \(line)) {"
                case nil:
                    header = "TLASwift.Invariant(\"\(name)\", line: \(line)) {"
                }
                components.append(
                    [header] + lines.map { "    \($0)" } + ["}"])
            }
            return
        }

        if tags.variant != nil || !tags.via.isEmpty {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "@Variant/@Via on '\(name)' must "
                    + "accompany @Eventually, "
                    + "@AlwaysEventually, @EventuallyAlways, "
                    + "or @LeadsTo on a Bool predicate")
        }
        guard isMutating || tags.action else {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "'\(name)' is neither an action (mutating), "
                    + "an invariant (-> Bool), nor a helper "
                    + "(returning a value from its parameters)"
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
        var parameterNames: [String] = []
        var parameterDecls: [String] = []
        var parameterTypes: [String: String] = [:]
        for parameter in parameters {
            if parameter.ellipsis != nil || parameter.defaultValue != nil {
                throw unsupported(parameter, "this parameter")
            }
            let internalName = (parameter.secondName ?? parameter.firstName).text
            let label = parameter.firstName.text
            var decl = "TLASwift.Param<\(try dslTypeSpelling(parameter.type))>("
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
            parameterTypes[internalName] = parameter.type.trimmedDescription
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
        actionContext.parameterTypes = parameterTypes
        for parameter in parameters {
            let internalName = (parameter.secondName
                ?? parameter.firstName).text
            if let labels = macroTupleLabels(of: parameter.type) {
                actionContext.parameterTupleLabels[internalName]
                    = labels
            }
        }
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

    /// Derived and helper handles ordered so each reads only
    /// earlier ones. Reads are detected in the generated
    /// declaration text, so a computed property or helper may
    /// read one declared below it.
    func derivedInDependencyOrder(node: AttributeSyntax) throws -> [Handle] {
        let derivedNames = Set(handles.filter(\.isDerived).map(\.name))
        func reads(_ handle: Handle) -> [String] {
            derivedNames.filter {
                $0 != handle.name
                    && (handle.declaration.contains("\($0).term")
                        || handle.declaration.contains("\($0).field(")
                        || handle.declaration.contains("\($0)("))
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
                    message: "computed properties and helpers read "
                        + "each other cyclically: "
                        + "\(remaining.map(\.name).joined(separator: ", "))"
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
    var symmetric = false
    var always = false
    var actionConstraint = false
    var predicateKind: PredicateKind?
    /// `@Refines("./AbstractBank.tla", spec: "Spec")`.
    var refines: (target: String, spec: String?)?
    /// `@Bounded("amount", 1...2)`: parameter name to domain text.
    var bounds: [String: String] = [:]
    /// `@Variant("a + b")`: the ranking expression's
    /// syntax, parsed out of its string spelling and
    /// translated with the predicate's context.
    var variant: ExprSyntax?
    /// `@Via("a == 0")`, repeatable in chain order: the
    /// intermediate predicates' syntax, as `variant`.
    var via: [ExprSyntax] = []
    /// Tag attribute names in written order, for placement
    /// diagnostics.
    var names: [String] = []

    init(_ attributes: AttributeListSyntax) throws {
        for element in attributes {
            guard case .attribute(let attribute) = element,
                  let name = attribute.attributeName
                      .as(IdentifierTypeSyntax.self)?.name.text
            else { continue }
            if ["Action", "Invariant", "Fair", "StrongFair", "View",
                "Always", "ActionConstraint", "Eventually",
                "AlwaysEventually", "EventuallyAlways", "Constraint",
                "LeadsTo", "Refines", "Variant", "Via", "Bounded",
                "Symmetric"]
                .contains(name) {
                names.append(name)
            }
            switch name {
            case "Action": action = true
            case "Invariant": invariant = true
            case "Fair": fair = true
            case "StrongFair": strongFair = true
            case "View": view = true
            case "Symmetric": symmetric = true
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
            case "Variant":
                guard case .argumentList(let arguments)
                        = attribute.arguments,
                      arguments.count == 1,
                      let first = arguments.first,
                      let text = stringLiteral(first.expression)
                else {
                    throw ModelDiagnostic(
                        node: Syntax(attribute),
                        message: "@Variant takes one ranking "
                            + "expression as a string, as "
                            + "@Variant(\"a + b\")"
                    )
                }
                variant = try Self.parseVariantExpression(
                    text, node: Syntax(attribute))
            case "Via":
                guard case .argumentList(let arguments)
                        = attribute.arguments,
                      arguments.count == 1,
                      let first = arguments.first,
                      let text = stringLiteral(first.expression)
                else {
                    throw ModelDiagnostic(
                        node: Syntax(attribute),
                        message: "@Via takes one intermediate "
                            + "predicate as a string, as "
                            + "@Via(\"a == 0\")"
                    )
                }
                via.append(try Self.parseVariantExpression(
                    text, node: Syntax(attribute)))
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

extension Tags {
    /// Parses a `@Variant` ranking out of its string
    /// spelling. The generated DSL term is type-checked
    /// by the compiler; a ranking that does not parse as
    /// one expression is a diagnostic here.
    static func parseVariantExpression(
        _ text: String, node: Syntax
    ) throws -> ExprSyntax {
        let tree = Parser.parse(source: text)
        guard !tree.hasError,
              tree.statements.count == 1,
              let statement = tree.statements.first,
              case .expr(let expression) = statement.item
        else {
            throw ModelDiagnostic(
                node: node,
                message: "@Variant ranking '\(text)' is not "
                    + "one expression, as @Variant(\"a + b\")")
        }
        return expression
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
    var helpers: Set<String>
    /// Record views by name, with their field names.
    var recordViews: [String: [String]] = [:]
    /// Annotation spellings by member name, where written.
    var types: [String: String]
    var helperParameterTypes: [String: [String]] = [:]
    /// Nested struct types, their spellings, and the stored
    /// properties holding such a value (see ModelMembers).
    var structTypes: [String: MacroStructType] = [:]
    var structSpellings: [String: String] = [:]
    var structStates: [String: String] = [:]
    var parameters: Set<String>
    var parameterTypes: [String: String]
    var locals: Set<String>
    /// Annotation spellings by local name, where written:
    /// a set/dictionary literal's expected type.
    var localTypes: [String: String] = [:]
    /// Tuple element labels by member / parameter / local
    /// name, and by helper name for its return value, so a
    /// label read (`pair.count`) translates to the DSL
    /// accessor (`.first`).
    var tupleLabels: [String: [String?]] = [:]
    var parameterTupleLabels: [String: [String?]] = [:]
    var localTupleLabels: [String: [String?]] = [:]
    var helperReturnTupleLabels: [String: [String?]] = [:]
    /// Predicate-local `let` bindings, inlined (a predicate does
    /// not mutate, so inlining is exact there).
    var substitutions: [String: String]
    /// The step predicate's before parameter name, if inside one.
    var beforeParameter: String?
    /// The helper whose body is being translated, if any: a call
    /// to it is recursion, which the model does not support.
    var recursingHelper: String?
    /// Inside a predicate/helper statement body: `return`
    /// carries the value, a guard's else returns it too,
    /// and only locals may be assigned or mutated.
    var pure = false
    /// The predicate/helper return type spelling, the
    /// expected type of a returned term.
    var pureReturnType: String?

    func isHandle(_ name: String) -> Bool {
        variables.contains(name) || constants.contains(name)
            || derived.contains(name)
    }
}

/// A type spelling with spaces removed, for shape checks.
func compactType(_ annotation: String) -> String {
    String(annotation.filter { $0 != " " })
}

/// The element type spelling of an array/set annotation,
/// when it has one: `[Account]` and `Set<Account>` both
/// give `Account`.
func expectedElementType(_ annotation: String) -> String? {
    let compact = compactType(annotation)
    if compact.hasPrefix("Set<"), compact.hasSuffix(">") {
        return String(compact.dropFirst(4).dropLast())
    }
    if compact.hasPrefix("Array<"), compact.hasSuffix(">") {
        return String(compact.dropFirst(6).dropLast())
    }
    if compact.hasPrefix("["), compact.hasSuffix("]"),
       !compact.contains(":") {
        return String(compact.dropFirst().dropLast())
    }
    return nil
}

/// The key/value type spellings of a dictionary annotation.
func expectedDictionaryTypes(
    _ annotation: String
) -> (key: String, value: String)? {
    let compact = compactType(annotation)
    guard compact.hasPrefix("["), compact.hasSuffix("]") else {
        return nil
    }
    let inner = String(compact.dropFirst().dropLast())
    var depth = 0
    for (index, character) in inner.enumerated() {
        switch character {
        case "[", "<", "(": depth += 1
        case "]", ">", ")": depth -= 1
        case ":" where depth == 0:
            let split = inner.index(
                inner.startIndex, offsetBy: index)
            return (
                key: String(inner[..<split]),
                value: String(inner[inner.index(after: split)...]))
        default: break
        }
    }
    return nil
}

/// The annotation spelling of a plain name, where one is
/// written: a member, parameter, or annotated local. A
/// literal beside it in an equality takes this as its
/// expected type, as Swift's inference would give it.
func knownType(of expr: ExprSyntax, context: ExprContext) -> String? {
    if let path = macroStructPath(of: expr, context: context),
       path.count > 1,
       let resolved = try? macroResolvePath(
           path, context: context, node: Syntax(expr)),
       case .leaf(let flatName, let annotation, _, let remaining)
           = resolved,
       remaining.isEmpty {
        return annotation ?? context.types[flatName]
    }
    guard let reference = expr.as(DeclReferenceExprSyntax.self)
    else { return nil }
    let name = reference.baseName.text
    return context.types[name] ?? context.parameterTypes[name]
        ?? context.localTypes[name]
}

/// The field path an expression reads from a nested-struct
/// state property, when it is one: `progress`,
/// `self.progress`, `progress.inner`, `progress.done`.
func macroStructPath(
    of expr: ExprSyntax, context: ExprContext
) -> [String]? {
    if let reference = expr.as(DeclReferenceExprSyntax.self) {
        let name = reference.baseName.text
        return context.structStates[name] == nil ? nil : [name]
    }
    if let member = expr.as(MemberAccessExprSyntax.self),
       let base = member.base {
        let name = member.declName.baseName.text
        if base.as(DeclReferenceExprSyntax.self)?.baseName.text
            == "self" {
            return context.structStates[name] == nil ? nil : [name]
        }
        guard let path = macroStructPath(of: base, context: context)
        else { return nil }
        return path + [name]
    }
    return nil
}

/// A resolved field path: a leaf field's flat handle name
/// (plus member names read off the leaf value itself, as
/// `progress.queue.count`), or the sub-struct node it names.
enum MacroResolvedPath {
    case leaf(flatName: String, annotation: String?, isVar: Bool, remaining: [String])
    case node(type: String, flatPrefix: String)
}

func macroResolvePath(
    _ path: [String], context: ExprContext, node: Syntax
) throws -> MacroResolvedPath {
    let root = path[0]
    guard let rootType = context.structStates[root] else {
        throw ModelDiagnostic(
            node: node,
            message: "'\(path.joined(separator: "."))' is not a "
                + "nested-struct state property")
    }
    var type = rootType
    var flatPrefix = root
    var isVar = true
    for (index, component) in path.dropFirst().enumerated() {
        guard let decl = context.structTypes[type] else { break }
        guard let field = decl.fields.first(
            where: { $0.name == component }) else {
            let prefix = path[..<(index + 1)].joined(separator: ".")
            throw ModelDiagnostic(
                node: node,
                message: "'\(prefix)' has no field "
                    + "'\(component)'; the fields of '\(type)' "
                    + "are "
                    + decl.fields.map(\.name).joined(separator: ", "))
        }
        flatPrefix += capitalisedMacroName(component)
        isVar = isVar && field.isVar
        guard let fieldType = macroFieldStructType(
            field, spellings: context.structSpellings) else {
            return .leaf(
                flatName: flatPrefix, annotation: field.annotation,
                isVar: isVar,
                remaining: Array(path[(index + 2)...]))
        }
        if index == path.count - 2 {
            return .node(type: fieldType, flatPrefix: flatPrefix)
        }
        type = fieldType
    }
    return .node(type: type, flatPrefix: flatPrefix)
}

func macroWholeReadDiagnostic(
    _ name: String, type: String, context: ExprContext,
    node: Syntax
) -> ModelDiagnostic {
    let fields = context.structTypes[type]?.fields.map(\.name) ?? []
    return ModelDiagnostic(
        node: node,
        message: "'\(name)' is a '\(type)' value and is read "
            + "field by field, as "
            + "'\(name).\(fields.first ?? "field")'; its "
            + "fields are " + fields.joined(separator: ", "))
}

/// The leaf terms of a whole nested-struct value: a state
/// property's flat handles, or a constructor's field
/// values, each with its flat-name suffix and annotation.
/// Nil when the expression is neither.
func macroWholeLeaves(
    _ expr: ExprSyntax, context: ExprContext
) throws -> (type: String, leaves: [(suffix: String, annotation: String?, term: String)])? {
    if let reference = expr.as(DeclReferenceExprSyntax.self),
       let type = context.structStates[reference.baseName.text] {
        let name = reference.baseName.text
        let leaves = try macroLeafSuffixes(
            of: type, types: context.structTypes,
            spellings: context.structSpellings, node: Syntax(expr))
        return (type, leaves.map {
            (suffix: $0.suffix, annotation: $0.annotation,
             term: "\(name + $0.suffix).term")
        })
    }
    if let constructed = macroConstructor(
        expr, spellings: context.structSpellings) {
        let leaves = try macroStructLeaves(
            of: constructed.type, arguments: constructed.arguments,
            types: context.structTypes,
            spellings: context.structSpellings, node: Syntax(expr))
        var whole: [(suffix: String, annotation: String?, term: String)] = []
        for leaf in leaves {
            whole.append((
                suffix: leaf.suffix, annotation: leaf.annotation,
                term: try translateExpr(
                    leaf.initial, context: context,
                    expectedType: leaf.annotation)))
        }
        return (constructed.type, whole)
    }
    return nil
}

/// Translates a model expression to DSL term code. Identifiers
/// naming state become `name.term`; parameters and locals are
/// already terms; literals are wrapped in `Term(...)` so every
/// subexpression is a term and the operator overloads apply.
func translateExpr(
    _ expr: ExprSyntax, context: ExprContext,
    expectedType: String? = nil
) throws -> String {
    if let array = expr.as(ArrayExprSyntax.self) {
        let elementType = expectedType.flatMap(expectedElementType)
        let elements = try array.elements.map {
            try translateExpr(
                $0.expression, context: context,
                expectedType: elementType)
        }
        let joined = elements.joined(separator: ", ")
        if let expectedType,
           compactType(expectedType).hasPrefix("Set<") {
            return "TLASwift.Term<\(try dslTypeSpelling(expectedType))>(setElements: [\(joined)])"
        }
        if let expectedType, elementType != nil {
            return "TLASwift.Term<\(try dslTypeSpelling(expectedType))>([\(joined)])"
        }
        return "TLASwift.Term([\(joined)])"
    }
    if let dictionary = expr.as(DictionaryExprSyntax.self) {
        switch dictionary.content {
        case .colon:
            if let expectedType {
                return "TLASwift.Term<\(try dslTypeSpelling(expectedType))>(dictionaryEntries: [])"
            }
            return "TLASwift.Term(dictionaryEntries: [])"
        case .elements(let elements):
            let pair = expectedType.flatMap(expectedDictionaryTypes)
            let entries = try elements.map { element in
                let key = try translateExpr(
                    element.key, context: context,
                    expectedType: pair?.key)
                let value = try translateExpr(
                    element.value, context: context,
                    expectedType: pair?.value)
                return "(\(key), \(value))"
            }
            let joined = entries.joined(separator: ", ")
            if let expectedType, pair != nil {
                return "TLASwift.Term<\(try dslTypeSpelling(expectedType))>(dictionaryEntries: [\(joined)])"
            }
            return "TLASwift.Term(dictionaryEntries: [\(joined)])"
        }
    }
    if let literal = expr.as(IntegerLiteralExprSyntax.self) {
        return "TLASwift.Term(\(literal.trimmedDescription))"
    }
    if let literal = expr.as(BooleanLiteralExprSyntax.self) {
        return "TLASwift.Term(\(literal.trimmedDescription))"
    }
    if let literal = expr.as(StringLiteralExprSyntax.self) {
        // Interpolation is concatenation with each
        // segment converted by `Stringify`, as the source
        // frontend reads it.
        var parts: [String] = []
        for segment in literal.segments {
            switch segment {
            case .stringSegment(let text):
                if !text.content.text.isEmpty {
                    // The segment text is the literal as
                    // written, escapes included, so it
                    // re-emits verbatim.
                    parts.append(
                        "TLASwift.Term(\""
                            + text.content.text + "\")")
                }
            case .expressionSegment(let expression):
                guard expression.expressions.count == 1,
                      let only = expression.expressions.first,
                      only.label == nil
                else {
                    throw unsupported(
                        expr,
                        "string interpolation with a format "
                            + "specifier; interpolate the value "
                            + "itself")
                }
                parts.append(
                    "TLASwift.Stringify("
                        + (try translateExpr(
                            only.expression, context: context))
                        + ")")
            }
        }
        if parts.isEmpty {
            return "TLASwift.Term(\"\")"
        }
        return "(" + parts.joined(separator: " + ") + ")"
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
        if name == context.beforeParameter {
            throw ModelDiagnostic(
                node: Syntax(expr),
                message: "the before state is read field by field, "
                    + "as 'before.<variable>', not as a whole"
            )
        }
        if let substitution = context.substitutions[name] {
            return "(\(substitution))"
        }
        if let fields = context.recordViews[name] {
            throw ModelDiagnostic(
                node: Syntax(expr),
                message: "record view '\(name)' is read field "
                    + "by field, as '\(name)[\"\(fields.first ?? "field")\"] "
                    + "as? Int ?? 0'; its fields are "
                    + fields.joined(separator: ", "))
        }
        if let type = context.structStates[name] {
            throw macroWholeReadDiagnostic(
                name, type: type, context: context,
                node: Syntax(expr))
        }
        if context.structTypes[name] != nil {
            throw ModelDiagnostic(
                node: Syntax(expr),
                message: "'\(name)' is a nested struct type, "
                    + "not a value; construct one as "
                    + "'\(name)()' where a value is held")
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
        return try translateMember(
            member, context: context, expectedType: expectedType)
    }
    if let subscriptCall = expr.as(SubscriptCallExprSyntax.self) {
        guard let key = subscriptKey(subscriptCall) else {
            throw unsupported(expr, "this subscript")
        }
        let base = try translateExpr(subscriptCall.calledExpression, context: context)
        let baseType = knownType(
            of: subscriptCall.calledExpression, context: context)
        let keyType = baseType.flatMap(expectedDictionaryTypes)?.key
            ?? (baseType.flatMap(expectedElementType) != nil ? "Int" : nil)
        let keyTerm = try translateExpr(
            key, context: context, expectedType: keyType)
        return "\(base)[\(keyTerm)]"
    }
    if let call = expr.as(FunctionCallExprSyntax.self) {
        return try translateCall(call, context: context)
    }
    if let sequence = expr.as(SequenceExprSyntax.self) {
        let elements = Array(sequence.elements)
        if let field = try recordFieldRead(elements, context: context) {
            return field
        }
        return try translateSequence(elements, context: context)
    }
    if let prefix = expr.as(PrefixOperatorExprSyntax.self) {
        let op = prefix.operator.text
        guard op == "-" || op == "!" else {
            throw unsupported(expr, "the prefix operator '\(op)'")
        }
        return "(\(op)\(try translateExpr(prefix.expression, context: context)))"
    }
    if let ternary = expr.as(TernaryExprSyntax.self) {
        let condition = try translateExpr(
            ternary.condition, context: context)
        let thenBranch = try translateExpr(
            ternary.thenExpression, context: context,
            expectedType: expectedType)
        let elseBranch = try translateExpr(
            ternary.elseExpression, context: context,
            expectedType: expectedType)
        return "TLASwift.Conditional(\(condition), "
            + "then: \(thenBranch), else: \(elseBranch))"
    }
    if let tuple = expr.as(TupleExprSyntax.self) {
        let elements = Array(tuple.elements)
        if elements.count == 1, elements[0].label == nil {
            return "(\(try translateExpr(elements[0].expression, context: context)))"
        }
        guard (1...4).contains(elements.count) else {
            throw ModelDiagnostic(
                node: Syntax(expr),
                message: elements.isEmpty
                    ? "the empty tuple '()' is Void; a tuple "
                        + "value needs at least one element"
                    : "a tuple of \(elements.count) elements "
                        + "is not supported in a @Model struct "
                        + "yet (up to four); the source "
                        + "frontend covers wider tuples")
        }
        let elementTypes = tupleElementTypes(
            ofSpelling: expectedType)
        var terms: [String] = []
        for (index, element) in elements.enumerated() {
            terms.append(try translateExpr(
                element.expression, context: context,
                expectedType: elementTypes?[index]))
        }
        return "TLASwift.TupleTerm(\(terms.joined(separator: ", ")))" 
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
    _ member: MemberAccessExprSyntax, context: ExprContext,
    expectedType: String? = nil
) throws -> String {
    let name = member.declName.baseName.text
    guard let base = member.base else {
        // `.alice`: an enum case literal.
        if let expectedType {
            return "TLASwift.Term<\(try dslTypeSpelling(expectedType))>(.\(name))"
        }
        return "TLASwift.Term(.\(name))"
    }
    // A nested-struct field read: the flat handle's term,
    // with any member of the leaf value itself after it
    // (`progress.queue.count`).
    if let path = macroStructPath(
        of: ExprSyntax(member), context: context), path.count > 1 {
        switch try macroResolvePath(
            path, context: context, node: Syntax(member)) {
        case .leaf(let flatName, _, _, let remaining):
            var term = "\(flatName).term"
            for memberName in remaining {
                guard ["count", "isEmpty", "first"]
                    .contains(memberName) else {
                    throw unsupported(
                        member, "the member '.\(memberName)'")
                }
                term += ".\(memberName)"
            }
            return term
        case .node(let type, _):
            throw macroWholeReadDiagnostic(
                path.joined(separator: "."), type: type,
                context: context, node: Syntax(member))
        }
    }
    if let reference = base.as(DeclReferenceExprSyntax.self) {
        let baseName = reference.baseName.text
        if baseName == context.beforeParameter {
            guard context.variables.contains(name) else {
                throw ModelDiagnostic(
                    node: Syntax(member),
                    message: "'\(baseName).\(name)' is read but "
                        + "'\(name)' is not a state variable; the "
                        + "before state lists the state variables "
                        + "read from before the step"
                )
            }
            return "\(baseName)(\(name))"
        }
        if baseName == "self" {
            return try translateExpr(
                ExprSyntax(DeclReferenceExprSyntax(baseName: .identifier(name))),
                context: context
            )
        }
        if let fields = context.recordViews[baseName] {
            throw ModelDiagnostic(
                node: Syntax(member),
                message: "record view '\(baseName)' is read "
                    + "field by field, as "
                    + "'\(baseName)[\"\(name)\"] as? Int ?? 0' "
                    + "(the cast real Swift requires for a "
                    + "[String: Any] read); its fields are "
                    + fields.joined(separator: ", "))
        }
        if !context.isHandle(baseName)
            && !context.parameters.contains(baseName)
            && !context.locals.contains(baseName)
            && context.substitutions[baseName] == nil {
            if name == "allCases" {
                return "TLASwift.AllCases(\(base.trimmedDescription).self)"
            }
            // `Account.alice`: an enum case literal.
            return "TLASwift.Term(\(member.trimmedDescription))"
        }
    }
    if let baseMember = base.as(MemberAccessExprSyntax.self),
       let root = baseMember.base?.as(DeclReferenceExprSyntax.self) {
        // `Job.Phase.running`: a nested enum's case, qualified
        // by its struct. The root is a type name, not a value,
        // when it is no handle, parameter, or local.
        let rootName = root.baseName.text
        // `Account.allCases.count` is a member of the
        // allCases array, not a case named `count`.
        let isAllCasesMember = baseMember.declName.baseName.text
            == "allCases"
            && ["count", "isEmpty", "first"].contains(name)
        if !isAllCasesMember
            && name != "rawValue"
            && !context.isHandle(rootName)
            && !context.parameters.contains(rootName)
            && !context.locals.contains(rootName)
            && context.substitutions[rootName] == nil
            && rootName != "self" {
            if name == "allCases" {
                return "TLASwift.AllCases(\(base.trimmedDescription).self)"
            }
            return "TLASwift.Term(\(member.trimmedDescription))"
        }
    }
    // A tuple element by label or position, and a raw
    // enum's `rawValue`: both are DSL term members of the
    // translated base. The label map decides which element
    // a label names; a position needs no map.
    let labels: [String?]?
    if let reference = base.as(DeclReferenceExprSyntax.self) {
        let baseName = reference.baseName.text
        labels = context.tupleLabels[baseName]
            ?? context.parameterTupleLabels[baseName]
            ?? context.localTupleLabels[baseName]
    } else if let tuple = base.as(TupleExprSyntax.self) {
        labels = tuple.elements.map { $0.label?.text }
    } else if let call = base.as(FunctionCallExprSyntax.self),
              let reference = call.calledExpression
                  .as(DeclReferenceExprSyntax.self) {
        labels = context.helperReturnTupleLabels[
            reference.baseName.text]
    } else {
        labels = nil
    }
    if let labels {
        if let element = tupleAccessor(name, labels: labels) {
            return "\(try translateExpr(base, context: context))"
                + ".\(element.accessor)"
        }
        if name != "rawValue" {
            throw ModelDiagnostic(
                node: Syntax(member),
                message: "tuple has no element '.\(name)'; "
                    + "the elements are "
                    + labels.enumerated().map {
                        $0.element ?? ".\($0.offset)"
                    }.joined(separator: ", "))
        }
    }
    if name == "rawValue" {
        return "\(try translateExpr(base, context: context)).rawValue"
    }
    if let position = Int(name),
       let element = tupleAccessor(
           name, labels: [String?](repeating: nil, count: position + 1)) {
        return "\(try translateExpr(base, context: context))"
            + ".\(element.accessor)"
    }
    guard ["count", "isEmpty", "first"].contains(name) else {
        throw unsupported(member, "the member '.\(name)'")
    }
    return "\(try translateExpr(base, context: context)).\(name)"
}

/// The root identifier of a member-access chain
/// (`Job.Phase` roots at `Job`), nil for any other base.
func rootReference(of expr: ExprSyntax) -> String? {
    if let reference = expr.as(DeclReferenceExprSyntax.self) {
        return reference.baseName.text
    }
    if let member = expr.as(MemberAccessExprSyntax.self),
       let base = member.base {
        return rootReference(of: base)
    }
    return nil
}

/// A payload case construction as the DSL `Term.case`:
/// `.failed(code: code)` is
/// `Term.case("failed", payloads: [EnumPayloadTerm("code", code)])`,
/// with the enum type spelled when the case is qualified
/// and inferred from context when it is not. Analysis
/// checks the case, labels, and payload types.
func translateEnumCaseConstruction(
    caseName: String, typeName: String?,
    call: FunctionCallExprSyntax, context: ExprContext
) throws -> String {
    guard call.trailingClosure == nil else {
        throw unsupported(call, "an enum case with a closure")
    }
    var payloads: [String] = []
    for argument in call.arguments {
        let term = try translateExpr(
            argument.expression, context: context)
        if let label = argument.label?.text {
            payloads.append(
                "TLASwift.EnumPayloadTerm(\"\(label)\", \(term))")
        } else {
            payloads.append(
                "TLASwift.EnumPayloadTerm(nil, \(term))")
        }
    }
    let head = typeName.map { "TLASwift.Term<\($0)>" }
        ?? "TLASwift.Term"
    return "\(head).case(\"\(caseName)\", payloads: "
        + "[\(payloads.joined(separator: ", "))])"
}

func translateCall(
    _ call: FunctionCallExprSyntax, context: ExprContext
) throws -> String {
    if let constructed = macroConstructor(
        ExprSyntax(call), spellings: context.structSpellings) {
        throw ModelDiagnostic(
            node: Syntax(call),
            message: "a '\(constructed.type)' value is held as "
                + "state and read field by field; it cannot be "
                + "passed, returned, or stored in a collection")
    }
    if let reference = call.calledExpression
        .as(DeclReferenceExprSyntax.self) {
        let name = reference.baseName.text
        if name == context.recursingHelper {
            throw ModelDiagnostic(
                node: Syntax(call),
                message: "recursion is not supported in helpers; "
                    + "'\(name)' calls itself"
            )
        }
        if let fields = context.recordViews[name] {
            throw ModelDiagnostic(
                node: Syntax(call),
                message: "record view '\(name)' is read field "
                    + "by field, as '\(name)()[\"\(fields.first ?? "field")\"] "
                    + "as? Int ?? 0'; its fields are "
                    + fields.joined(separator: ", "))
        }
        if name == "String", call.arguments.count == 1,
           call.trailingClosure == nil,
           let only = call.arguments.first {
            // `String(label.prefix(2))` is the identity on
            // a string term; `String(describing: x)` is
            // interpolation's conversion.
            let inner = try translateExpr(
                only.expression, context: context)
            if only.label == nil {
                return inner
            }
            if only.label?.text == "describing" {
                return "TLASwift.Stringify(\(inner))"
            }
        }
        if !context.helpers.contains(name),
           call.arguments.count == 1,
           call.trailingClosure == nil,
           let only = call.arguments.first,
           only.label?.text == "rawValue" {
            // `Priority(rawValue: raw)`: the failable raw
            // initializer, as the DSL's `fromRawValue`.
            let raw = try translateExpr(
                only.expression, context: context)
            return "TLASwift.Term<\(name)>.fromRawValue(\(raw))"
        }
        guard context.helpers.contains(name) else {
            throw ModelDiagnostic(
                node: Syntax(call),
                message: "'\(name)' is not a helper method of the "
                    + "model; only pure helpers declared in the "
                    + "struct can be called"
            )
        }
        guard call.trailingClosure == nil else {
            throw unsupported(call, "a helper call with a closure")
        }
        var arguments: [String] = []
        let parameterTypes = context.helperParameterTypes[name] ?? []
        for (index, argument) in call.arguments.enumerated() {
            arguments.append(try translateExpr(
                argument.expression, context: context,
                expectedType: index < parameterTypes.count
                    ? parameterTypes[index] : nil))
        }
        return "\(name)(\(arguments.joined(separator: ", ")))"
    }
    if let member = call.calledExpression
            .as(MemberAccessExprSyntax.self),
       member.base == nil {
        // `.failed(code: code)`: a payload case construction.
        // The enum type is inferred from where the term is
        // used, as Swift infers it.
        return try translateEnumCaseConstruction(
            caseName: member.declName.baseName.text,
            typeName: nil, call: call, context: context)
    }
    guard let member = call.calledExpression
            .as(MemberAccessExprSyntax.self),
          let base = member.base
    else {
        throw unsupported(call, "this call")
    }
    // `Job.Phase(rawValue: raw)`: a nested raw enum's
    // failable initializer.
    if member.declName.baseName.text.first?.isUppercase == true,
       call.arguments.count == 1,
       call.trailingClosure == nil,
       let only = call.arguments.first,
       only.label?.text == "rawValue",
       let root = rootReference(of: base),
       !context.isHandle(root)
        && !context.parameters.contains(root)
        && !context.locals.contains(root)
        && context.substitutions[root] == nil
        && root != "self" {
        let raw = try translateExpr(
            only.expression, context: context)
        return "TLASwift.Term<\(member.trimmedDescription)>"
            + ".fromRawValue(\(raw))"
    }
    // `Status.failed(code: 1)` / `Job.Phase.failed(1)`: a
    // qualified payload case, when the base names a type
    // (no handle, parameter, or local) and the case name is
    // lowercase, as in the source frontend.
    if let root = rootReference(of: base),
       !context.isHandle(root)
        && !context.parameters.contains(root)
        && !context.locals.contains(root)
        && context.substitutions[root] == nil
        && root != "self",
       member.declName.baseName.text.first?.isLowercase == true {
        return try translateEnumCaseConstruction(
            caseName: member.declName.baseName.text,
            typeName: base.trimmedDescription,
            call: call, context: context)
    }
    let method = member.declName.baseName.text
    // A `.values` base is the dictionary-values reading:
    // `balances.values.reduce(0, +)` and
    // `balances.values.allSatisfy { $0 >= 0 }` translate
    // to the DSL's `valuesSum` / `allValuesSatisfy`.
    let valuesBase: ExprSyntax?
    if let baseMember = base.as(MemberAccessExprSyntax.self),
       baseMember.declName.baseName.text == "values" {
        valuesBase = baseMember.base
    } else {
        valuesBase = nil
    }
    if method == "reduce" {
        guard call.trailingClosure == nil,
              call.arguments.count == 2
        else {
            throw unsupported(
                call, "only 'reduce(0, +)' (the element sum)")
        }
        let arguments = Array(call.arguments)
        guard arguments[0].label == nil,
              arguments[0].expression.trimmedDescription == "0",
              arguments[1].label == nil,
              arguments[1].expression.trimmedDescription == "+"
        else {
            throw unsupported(
                call, "only 'reduce(0, +)' (the element sum)")
        }
        if let valuesBase {
            return "\(try translateExpr(valuesBase, context: context))"
                + ".valuesSum"
        }
        return "\(try translateExpr(base, context: context)).sum"
    }
    if method == "allSatisfy" {
        let closure: ClosureExprSyntax
        if let trailing = call.trailingClosure,
           call.arguments.isEmpty {
            closure = trailing
        } else if call.trailingClosure == nil,
                  call.arguments.count == 1,
                  let argument = call.arguments.first,
                  argument.label == nil,
                  let parenthesised = argument.expression
                      .as(ClosureExprSyntax.self) {
            closure = parenthesised
        } else {
            throw unsupported(
                call,
                "'allSatisfy' with a single closure, as in "
                    + "'queue.allSatisfy { $0 >= 0 }'")
        }
        let body = try translateAllSatisfyClosure(
            closure, context: context)
        if let valuesBase {
            return "\(try translateExpr(valuesBase, context: context))"
                + ".allValuesSatisfy { \(body) }"
        }
        return "\(try translateExpr(base, context: context))"
            + ".allSatisfy { \(body) }"
    }
    // String operations translate to the DSL's string
    // term methods of the same name.
    if ["hasPrefix", "hasSuffix", "prefix", "suffix",
        "dropFirst", "dropLast", "uppercased",
        "lowercased"].contains(method) {
        guard call.trailingClosure == nil else {
            throw unsupported(call, "the method '\(method)' here")
        }
        let baseTerm = try translateExpr(base, context: context)
        if method == "uppercased" || method == "lowercased" {
            guard call.arguments.isEmpty else {
                throw unsupported(call, "the method '\(method)' here")
            }
            return "\(baseTerm).\(method)()"
        }
        if (method == "dropFirst" || method == "dropLast")
            && call.arguments.isEmpty {
            return "\(baseTerm).\(method)()"
        }
        guard call.arguments.count == 1,
              let argument = call.arguments.first,
              argument.label == nil
        else {
            throw unsupported(call, "the method '\(method)' here")
        }
        let argumentTerm = try translateExpr(
            argument.expression, context: context,
            expectedType: ["hasPrefix", "hasSuffix"]
                .contains(method) ? "String" : "Int")
        return "\(baseTerm).\(method)(\(argumentTerm))"
    }
    guard call.trailingClosure == nil,
          method == "contains", call.arguments.count == 1,
          let argument = call.arguments.first, argument.label == nil
    else {
        throw unsupported(call, "the method '\(method)' here")
    }
    let baseTerm = try translateExpr(base, context: context)
    let element = try translateExpr(
        argument.expression, context: context,
        expectedType: knownType(of: base, context: context)
            .flatMap(expectedElementType))
    return "\(baseTerm).contains(\(element))"
}

/// An `allSatisfy` closure as DSL closure code: one
/// expression reading the element as `$0` or a named
/// parameter, translated with the element bound to a
/// fresh local so the generated DSL closure parameter
/// cannot capture a model name.
func translateAllSatisfyClosure(
    _ closure: ClosureExprSyntax, context: ExprContext
) throws -> String {
    var parameter = "$0"
    if let signature = closure.signature,
       let clause = signature.parameterClause {
        switch clause {
        case .simpleInput(let parameters):
            guard parameters.count == 1,
                  let only = parameters.first
            else {
                throw unsupported(
                    closure,
                    "an 'allSatisfy' closure with one parameter")
            }
            parameter = only.name.text
        case .parameterClause(let parameters):
            guard parameters.parameters.count == 1,
                  let only = parameters.parameters.first
            else {
                throw unsupported(
                    closure,
                    "an 'allSatisfy' closure with one parameter")
            }
            parameter = (only.secondName ?? only.firstName).text
        }
    }
    guard closure.statements.count == 1,
          let statement = closure.statements.first,
          case .expr(let body) = statement.item
    else {
        throw unsupported(
            closure,
            "an 'allSatisfy' closure with one expression, "
                + "as in '{ $0 >= 0 }'")
    }
    let taken = context.variables.union(context.constants)
        .union(context.derived).union(context.parameters)
        .union(context.locals)
    var element = "__element"
    var suffix = 1
    while taken.contains(element) {
        suffix += 1
        element = "__element\(suffix)"
    }
    var inner = context
    inner.locals.insert(element)
    inner.substitutions[parameter] = element
    let translated = try translateExpr(body, context: inner)
    return "\(element) in \(translated)"
}

/// A record view's field read, in the spelling real Swift
/// requires for a `[String: Any]` subscript:
/// `view["count"] as? Int ?? 0` (or `view()["count"] ...`
/// for the method form). The field is always present at its
/// declared type, so the cast and the default are dropped
/// and the read is the handle's field term; a field read at
/// the wrong type is the analyser's semantic error, as in
/// the source frontend. Nil when the sequence is not this
/// shape. Parenthesise the read when combining it, as
/// `(view["count"] as? Int ?? 0) <= 2`.
func recordFieldRead(
    _ elements: [ExprSyntax], context: ExprContext
) throws -> String? {
    guard elements.count == 5,
          let subscriptCall = elements[0].as(SubscriptCallExprSyntax.self),
          let cast = elements[1].as(UnresolvedAsExprSyntax.self),
          cast.questionOrExclamationMark?.text == "?",
          let type = elements[2].as(TypeExprSyntax.self),
          let coalesce = elements[3].as(BinaryOperatorExprSyntax.self),
          coalesce.operator.text == "??"
    else { return nil }
    let viewName: String
    if let reference = subscriptCall.calledExpression
        .as(DeclReferenceExprSyntax.self) {
        viewName = reference.baseName.text
    } else if let call = subscriptCall.calledExpression
        .as(FunctionCallExprSyntax.self),
        let reference = call.calledExpression
            .as(DeclReferenceExprSyntax.self),
        call.arguments.isEmpty, call.trailingClosure == nil {
        viewName = reference.baseName.text
    } else {
        return nil
    }
    guard let fields = context.recordViews[viewName] else {
        return nil
    }
    guard let key = subscriptKey(subscriptCall),
          let field = stringLiteral(key)
    else {
        throw ModelDiagnostic(
            node: Syntax(subscriptCall),
            message: "record view '\(viewName)' is read by "
                + "field name, as '\(viewName)[\"\(fields.first ?? "field")\"] "
                + "as? Int ?? 0'; its fields are "
                + fields.joined(separator: ", "))
    }
    guard fields.contains(field) else {
        throw ModelDiagnostic(
            node: Syntax(subscriptCall),
            message: "record view '\(viewName)' has no field "
                + "'\(field)'; its fields are "
                + fields.joined(separator: ", "))
    }
    // The default is never taken, but its names are still
    // the model's: translate it so an unknown name is
    // diagnosed rather than silently dropped.
    _ = try translateExpr(elements[4], context: context)
    return "\(viewName).field(\"\(field)\", "
        + "as: \(type.type.trimmedDescription).self)"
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

    // Comparing two whole nested-struct values is the
    // conjunction of the field comparisons, as in the
    // source frontend.
    if operators.count == 1, case .binary(let op, _) = operators[0],
       op == "==" || op == "!=" {
        let leftWhole = try macroWholeLeaves(
            operands[0], context: context)
        let rightWhole = try macroWholeLeaves(
            operands[1], context: context)
        if let leftWhole, let rightWhole {
            guard leftWhole.type == rightWhole.type else {
                throw ModelDiagnostic(
                    node: Syntax(operands[0]),
                    message: "cannot compare a "
                        + "'\(leftWhole.type)' value with a "
                        + "'\(rightWhole.type)' value")
            }
            let equalities = zip(leftWhole.leaves, rightWhole.leaves)
                .map { "(\($0.term) == \($1.term))" }
            let conjunction = equalities.isEmpty
                ? "TLASwift.Term(true)"
                : equalities.joined(separator: " && ")
            return op == "=="
                ? "(\(conjunction))" : "(!(\(conjunction)))"
        }
        if leftWhole != nil || rightWhole != nil {
            throw ModelDiagnostic(
                node: Syntax(operands[0]),
                message: "a nested struct value compares only "
                    + "with another value of the same type, "
                    + "field by field")
        }
    }

    // A literal beside a name of known type in an equality
    // (or an array concatenation) takes that type, as
    // Swift's inference gives it: `seen == [1, 3]` is a set
    // literal, `balances == [.alice: 1]` a dictionary one.
    func operandTerm(_ index: Int) throws -> String {
        var expected: String?
        for neighbor in [index - 1, index + 1]
        where operands.indices.contains(neighbor) {
            let operatorIndex = min(index, neighbor)
            guard operators.indices.contains(operatorIndex),
                  case .binary(let op, _) = operators[operatorIndex],
                  ["==", "!=", "+"].contains(op)
            else { continue }
            expected = knownType(of: operands[neighbor], context: context)
            if expected != nil { break }
        }
        return try translateExpr(
            operands[index], context: context, expectedType: expected)
    }

    func fold(_ range: Range<Int>, minPrecedence: Int) throws -> String {
        var lhs = try operandTerm(range.lowerBound)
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


/// A `@View` record body as a DSL `RecordView` handle
/// declaration, so other members can read its fields: local
/// `let`s inlined, then a dictionary literal keyed by the
/// field names, as a `@Refines` mapping is.
func recordViewComponent(
    name: String, body: CodeBlockItemListSyntax,
    context: ExprContext, line: Int
) throws -> String {
    var context = context
    var fields: [String] = []
    var sawRecord = false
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
                throw unsupported(decl, "this declaration in a view")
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
        guard let expression, !sawRecord,
              let dictionary = expression.as(DictionaryExprSyntax.self),
              case .elements(let elements) = dictionary.content
        else {
            throw ModelDiagnostic(
                node: Syntax(item),
                message: "@View record '\(name)' must return "
                    + "a dictionary literal keyed by the field "
                    + "names, e.g. '[\"count\": count]'")
        }
        sawRecord = true
        for element in elements {
            guard let field = stringLiteral(element.key) else {
                throw ModelDiagnostic(
                    node: Syntax(element.key),
                    message: "@View record '\(name)' keys must "
                        + "be string literals naming the fields")
            }
            let term = try translateExpr(element.value, context: context)
            fields.append("TLASwift.MappingField(\"\(field)\", \(term))")
        }
    }
    guard sawRecord, !fields.isEmpty else {
        throw ModelDiagnostic(
            node: Syntax(body),
            message: "@View record '\(name)' must return a "
                + "dictionary literal with one field per "
                + "projected value")
    }
    return "let \(name) = TLASwift.RecordView(\"\(name)\", "
        + "fields: [\(fields.joined(separator: ", "))], line: \(line))"
}

/// A predicate/computed body as one term: local `let`s inlined
/// (exact, since nothing mutates), then a single expression or
/// `return`.
func predicateTerm(
    _ statements: CodeBlockItemListSyntax, context: ExprContext,
    expectedType: String? = nil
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
            if let annotation = binding.typeAnnotation?.type,
               let labels = macroTupleLabels(of: annotation) {
                context.localTupleLabels[name] = labels
            } else if let tuple = value.as(TupleExprSyntax.self),
                      tuple.elements.count > 1
                        || tuple.elements.first?.label != nil {
                context.localTupleLabels[name] = tuple.elements.map {
                    $0.label?.text
                }
            } else if let reference = value
                        .as(DeclReferenceExprSyntax.self),
                      let labels = context.tupleLabels[
                          reference.baseName.text]
                        ?? context.parameterTupleLabels[
                            reference.baseName.text]
                        ?? context.localTupleLabels[
                            reference.baseName.text] {
                context.localTupleLabels[name] = labels
            }
            context.substitutions[name] = try translateExpr(
                value, context: context,
                expectedType: binding.typeAnnotation?.type
                    .trimmedDescription)
        case .expr(let expr):
            guard result == nil else {
                throw unsupported(expr, "a second expression in a predicate")
            }
            result = try translateExpr(
                expr, context: context, expectedType: expectedType)
        case .stmt(let stmt):
            guard let returnStmt = stmt.as(ReturnStmtSyntax.self),
                  let expr = returnStmt.expression, result == nil
            else {
                throw unsupported(stmt, "this statement in a predicate")
            }
            result = try translateExpr(
                expr, context: context, expectedType: expectedType)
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

/// A predicate/computed/helper body in the form it is
/// written: one term when it is local `let`s and a single
/// expression or `return` (the generated code is then what
/// it always was), otherwise the statement lines of the
/// DSL builder form, which analysis desugars to the
/// conditional expression the branches mean.
enum PredicateBody {
    case term(String)
    case statements([String])
}

func predicateBody(
    _ statements: CodeBlockItemListSyntax, context: ExprContext,
    expectedType: String? = nil
) throws -> PredicateBody {
    var results = 0
    var simple = true
    for item in statements {
        switch item.item {
        case .decl(let decl):
            guard let variable = decl.as(VariableDeclSyntax.self),
                  variable.bindingSpecifier.text == "let"
            else {
                simple = false
                continue
            }
        case .expr:
            results += 1
        case .stmt(let stmt):
            if stmt.as(ReturnStmtSyntax.self)?.expression != nil {
                results += 1
            } else {
                simple = false
            }
        }
    }
    if simple, results == 1 {
        return .term(try predicateTerm(
            statements, context: context, expectedType: expectedType))
    }
    var pureContext = context
    pureContext.pure = true
    pureContext.pureReturnType = expectedType
    return .statements(try translateStatements(
        Array(statements), context: pureContext))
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
        if let annotation = binding.typeAnnotation?.type
            .trimmedDescription,
           macroAnnotationMentionsStruct(
               annotation, spellings: context.structSpellings) {
            throw ModelDiagnostic(
                node: Syntax(decl),
                message: "a nested struct value cannot be a "
                    + "local binding; it is held as state "
                    + "through a stored property and read "
                    + "field by field")
        }
        let mutable = variable.bindingSpecifier.text == "var"
        var inner = context
        inner.locals.insert(name)
        if let annotation = binding.typeAnnotation?.type
            .trimmedDescription {
            inner.localTypes[name] = annotation
            if let labels = macroTupleLabels(ofSpelling: annotation) {
                inner.localTupleLabels[name] = labels
            }
        } else if let tuple = value.as(TupleExprSyntax.self),
                  tuple.elements.count > 1
                    || tuple.elements.first?.label != nil {
            inner.localTupleLabels[name] = tuple.elements.map {
                $0.label?.text
            }
        }
        let body = try translateStatements(rest, context: inner)
        let mutableArg = mutable ? ", mutable: true" : ""
        let valueTerm = try translateExpr(
            value, context: context,
            expectedType: binding.typeAnnotation?.type
                .trimmedDescription)
        var lines = [
            "TLASwift.Local(\"\(name)\", \(valueTerm)"
                + "\(mutableArg)) { \(name) in"
        ]
        lines += body.map { "    \($0)" }
        lines.append("}")
        return lines

    case .stmt(let stmt):
        if let breakStmt = stmt.as(BreakStmtSyntax.self) {
            let label = breakStmt.label.map {
                "label: \"\($0.text)\""
            } ?? ""
            return ["TLASwift.Break(\(label))"]
                + (try translateStatements(rest, context: context))
        }
        if let continueStmt = stmt.as(ContinueStmtSyntax.self) {
            let label = continueStmt.label.map {
                "label: \"\($0.text)\""
            } ?? ""
            return ["TLASwift.Continue(\(label))"]
                + (try translateStatements(rest, context: context))
        }
        if let labeled = stmt.as(LabeledStmtSyntax.self) {
            let label = labeled.label.text
            let inner = labeled.statement
            let lines: [String]
            if let forStmt = inner.as(ForStmtSyntax.self) {
                lines = try translateFor(
                    forStmt, label: label, context: context)
            } else if let whileStmt = inner.as(WhileStmtSyntax.self) {
                lines = try translateWhile(
                    whileStmt, label: label, context: context)
            } else if let repeatStmt = inner.as(RepeatStmtSyntax.self) {
                lines = try translateRepeat(
                    repeatStmt, label: label, context: context)
            } else if let expressionStmt = inner
                .as(ExpressionStmtSyntax.self),
                let switchExpr = expressionStmt.expression
                    .as(SwitchExprSyntax.self) {
                lines = try translateSwitch(
                    switchExpr, label: label, context: context)
            } else {
                throw ModelDiagnostic(
                    node: Syntax(labeled),
                    message: "label '\(label)' does not name a "
                        + "loop or switch; only those can be "
                        + "'break' / 'continue' targets")
            }
            return lines
                + (try translateStatements(rest, context: context))
        }
        if let forStmt = stmt.as(ForStmtSyntax.self) {
            let lines = try translateFor(forStmt, context: context)
            return lines + (try translateStatements(rest, context: context))
        }
        if let whileStmt = stmt.as(WhileStmtSyntax.self) {
            let lines = try translateWhile(whileStmt, context: context)
            return lines + (try translateStatements(rest, context: context))
        }
        if let repeatStmt = stmt.as(RepeatStmtSyntax.self) {
            let lines = try translateRepeat(
                repeatStmt, label: nil, context: context)
            return lines + (try translateStatements(rest, context: context))
        }
        if let guardStmt = stmt.as(GuardStmtSyntax.self) {
            return try translateGuard(guardStmt, rest: rest, context: context)
        }
        if let returnStmt = stmt.as(ReturnStmtSyntax.self) {
            if context.pure {
                guard let expression = returnStmt.expression else {
                    throw ModelDiagnostic(
                        node: Syntax(stmt),
                        message: "a predicate body returns a "
                            + "value on every path; a bare "
                            + "'return' has no value for this one")
                }
                let term = try translateExpr(
                    expression, context: context,
                    expectedType: context.pureReturnType)
                return ["TLASwift.Return(\(term))"]
                    + (try translateStatements(rest, context: context))
            }
            guard returnStmt.expression == nil else {
                throw unsupported(stmt, "returning a value from an action")
            }
            return ["TLASwift.Return()"]
                + (try translateStatements(rest, context: context))
        }
        if let expressionStmt = stmt.as(ExpressionStmtSyntax.self) {
            // An `if` in statement position arrives wrapped.
            let expr = expressionStmt.expression
            if let switchExpr = expr.as(SwitchExprSyntax.self) {
                let lines = try translateSwitch(switchExpr, context: context)
                return lines + (try translateStatements(rest, context: context))
            }
            if let ifExpr = expr.as(IfExprSyntax.self) {
                let lines = try translateIf(ifExpr, context: context)
                return lines + (try translateStatements(rest, context: context))
            }
            let line = try translateActionExpression(expr, context: context)
            return [line] + (try translateStatements(rest, context: context))
        }
        throw unsupported(stmt, "this statement")

    case .expr(let expr):
        if let switchExpr = expr.as(SwitchExprSyntax.self) {
            let lines = try translateSwitch(switchExpr, context: context)
            return lines + (try translateStatements(rest, context: context))
        }
        if let ifExpr = expr.as(IfExprSyntax.self) {
            let lines = try translateIf(ifExpr, context: context)
            return lines + (try translateStatements(rest, context: context))
        }
        let line = try translateActionExpression(expr, context: context)
        return [line] + (try translateStatements(rest, context: context))
    }
}


/// A switch in an action body, as the DSL `Switch`: each case is
/// a path whose enabling condition is subject == pattern, and
/// analysis checks exhaustiveness, as in the source frontend.
/// A `repeat`-`while` loop, as the DSL `RepeatWhile`.
func translateRepeat(
    _ repeatStmt: RepeatStmtSyntax, label: String?,
    context: ExprContext
) throws -> [String] {
    let body = try translateStatements(
        Array(repeatStmt.body.statements), context: context)
    let condition = try translateExpr(
        repeatStmt.condition, context: context)
    let labelArg = label.map { ", label: \"\($0)\"" } ?? ""
    var lines = ["TLASwift.RepeatWhile(\(condition)\(labelArg)) {"]
    lines += body.map { "    \($0)" }
    lines.append("}")
    return lines
}

func translateSwitch(
    _ switchExpr: SwitchExprSyntax, label: String? = nil,
    context: ExprContext
) throws -> [String] {
    let subject = switchExpr.subject
    // An implicit enum-case pattern (`.alice`) needs the
    // subject's type to spell as a term; it is known when the
    // subject is a member or parameter with a written annotation.
    var subjectType: String?
    if let reference = subject.as(DeclReferenceExprSyntax.self) {
        let name = reference.baseName.text
        subjectType = context.parameterTypes[name] ?? context.types[name]
            ?? context.localTypes[name]
    }
    let subjectTerm = try translateExpr(subject, context: context)
    let labelArg = label.map { ", label: \"\($0)\"" } ?? ""
    var lines = ["TLASwift.Switch(\(subjectTerm)\(labelArg)) {"]
    for element in switchExpr.cases {
        guard let switchCase = element.as(SwitchCaseSyntax.self) else {
            throw unsupported(element, "this switch case")
        }
        switch switchCase.label {
        case .case(let label):
            var patterns: [String] = []
            var bindingCase: (
                caseName: String,
                bindings: [(name: String, label: String?, index: Int)]
            )?
            for item in label.caseItems {
                guard item.whereClause == nil else {
                    throw unsupported(
                        item, "a 'where' clause in a switch case")
                }
                if let binding = try switchBindingPattern(
                    item.pattern, context: context) {
                    guard label.caseItems.count == 1 else {
                        throw unsupported(
                            item.pattern,
                            "a payload-binding pattern beside "
                                + "other patterns (split the "
                                + "case)")
                    }
                    bindingCase = binding
                    continue
                }
                guard let pattern = item.pattern
                    .as(ExpressionPatternSyntax.self)
                else {
                    throw unsupported(
                        item.pattern,
                        "this switch pattern (bind an enum "
                            + "payload, as in "
                            + "'case .failed(let code)')")
                }
                patterns.append(try translatePattern(
                    pattern.expression, subjectType: subjectType,
                    context: context))
            }
            var inner = context
            if let bindingCase {
                for binding in bindingCase.bindings {
                    inner.locals.insert(binding.name)
                }
                let body = try translateStatements(
                    Array(switchCase.statements), context: inner)
                func payloadTerm(
                    _ binding: (name: String, label: String?, index: Int)
                ) -> String {
                    if let label = binding.label {
                        return "\(subjectTerm).payload(case: "
                            + "\"\(bindingCase.caseName)\", "
                            + "label: \"\(label)\")"
                    }
                    return "\(subjectTerm).payload(case: "
                        + "\"\(bindingCase.caseName)\", "
                        + "index: \(binding.index))"
                }
                if bindingCase.bindings.count == 1,
                   let only = bindingCase.bindings.first {
                    lines.append(
                        "    TLASwift.Case(\"\(bindingCase.caseName)\", "
                            + "binding: \"\(only.name)\", payload: "
                            + "\(payloadTerm(only))) "
                            + "{ \(only.name) in")
                } else if bindingCase.bindings.count == 2 {
                    let first = bindingCase.bindings[0]
                    let second = bindingCase.bindings[1]
                    lines.append(
                        "    TLASwift.Case(\"\(bindingCase.caseName)\", "
                            + "binding: \"\(first.name)\", payload: "
                            + "\(payloadTerm(first)), "
                            + "binding: \"\(second.name)\", payload: "
                            + "\(payloadTerm(second))) "
                            + "{ \(first.name), \(second.name) in")
                } else {
                    throw unsupported(
                        switchCase.label,
                        "a switch case binding "
                            + "\(bindingCase.bindings.count) payloads "
                            + "(bind one or two, or use the DSL)")
                }
                lines += body.map { "        \($0)" }
                lines.append("    }")
            } else {
                let body = try translateStatements(
                    Array(switchCase.statements), context: context)
                lines.append(
                    "    TLASwift.Case(\(patterns.joined(separator: ", "))) {")
                lines += body.map { "        \($0)" }
                lines.append("    }")
            }
        case .default:
            let body = try translateStatements(
                Array(switchCase.statements), context: context)
            lines.append("    TLASwift.DefaultCase {")
            lines += body.map { "        \($0)" }
            lines.append("    }")
        }
    }
    lines.append("}")
    return lines
}

/// A payload-binding switch pattern, `.failed(let code)` /
/// `case let .pair(first, second)` / `.pair(_, let second)`:
/// the case name and the bound payloads in order, each with
/// its written label (nil when unlabeled; the DSL payload
/// term then names it by position through the empty label,
/// which analysis resolves against the case). Nil when the
/// pattern binds nothing. A literal payload beside a
/// binding is not supported here; the source frontend and
/// the DSL cover it.
func switchBindingPattern(
    _ pattern: PatternSyntax, context: ExprContext
) throws -> (caseName: String, bindings: [(name: String, label: String?, index: Int)])? {
    var bareBindings = false
    var inner = pattern
    if let binding = pattern.as(ValueBindingPatternSyntax.self) {
        bareBindings = true
        inner = binding.pattern
    }
    guard let expression = inner.as(ExpressionPatternSyntax.self),
          let call = expression.expression.as(FunctionCallExprSyntax.self),
          let member = call.calledExpression
            .as(MemberAccessExprSyntax.self)
    else { return nil }
    var bindings: [(name: String, label: String?, index: Int)] = []
    for (index, argument) in call.arguments.enumerated() {
        let label = argument.label?.text
        if argument.expression.is(DiscardAssignmentExprSyntax.self) {
            continue
        }
        if let patternExpr = argument.expression
            .as(PatternExprSyntax.self) {
            if let binding = patternExpr.pattern
                .as(ValueBindingPatternSyntax.self),
               let identifier = binding.pattern
                .as(IdentifierPatternSyntax.self) {
                bindings.append((
                    name: identifier.identifier.text, label: label,
                    index: index))
                continue
            }
            if bareBindings,
               let identifier = patternExpr.pattern
                .as(IdentifierPatternSyntax.self) {
                bindings.append((
                    name: identifier.identifier.text, label: label,
                    index: index))
                continue
            }
            throw unsupported(
                argument.expression, "this switch pattern")
        }
        if !bindings.isEmpty || bareBindings {
            throw unsupported(
                argument.expression,
                "a literal payload beside a binding in a "
                    + "switch pattern")
        }
        return nil
    }
    if bindings.isEmpty { return nil }
    return (
        caseName: member.declName.baseName.text, bindings: bindings)
}

func translatePattern(
    _ expr: ExprSyntax, subjectType: String?, context: ExprContext
) throws -> String {
    if let member = expr.as(MemberAccessExprSyntax.self),
       member.base == nil {
        guard let subjectType else {
            throw ModelDiagnostic(
                node: Syntax(expr),
                message: "the switch subject's type cannot be "
                    + "determined from its annotation, so the "
                    + "implicit case pattern "
                    + "'.\(member.declName.baseName.text)' cannot "
                    + "be spelled; annotate the subject or write "
                    + "the qualified case"
            )
        }
        return "TLASwift.Term<\(try dslTypeSpelling(subjectType))>"
            + "(\(member.trimmedDescription))"
    }
    if let call = expr.as(FunctionCallExprSyntax.self),
       let member = call.calledExpression
        .as(MemberAccessExprSyntax.self),
       member.base == nil {
        // A literal payload pattern, `.failed(2)`.
        guard let subjectType else {
            throw ModelDiagnostic(
                node: Syntax(expr),
                message: "the switch subject's type cannot be "
                    + "determined from its annotation, so the "
                    + "implicit case pattern "
                    + "'.\(member.declName.baseName.text)(...)' "
                    + "cannot be spelled; annotate the subject "
                    + "or write the qualified case"
            )
        }
        return try translateEnumCaseConstruction(
            caseName: member.declName.baseName.text,
            typeName: subjectType, call: call, context: context)
    }
    return try translateExpr(expr, context: context)
}

/// Bounded iteration in an action body, as the DSL `ForEach`:
/// over an enum's `allCases`, a range, an array or set variable,
/// or a literal. Expansion and its limits are analysis's, as in
/// the source frontend.
func translateFor(
    _ forStmt: ForStmtSyntax, label: String? = nil,
    context: ExprContext
) throws -> [String] {
    guard forStmt.whereClause == nil else {
        throw unsupported(forStmt, "a 'where' clause in a for loop")
    }
    let name: String
    if let identifier = forStmt.pattern.as(IdentifierPatternSyntax.self) {
        name = identifier.identifier.text
    } else if forStmt.pattern.is(WildcardPatternSyntax.self) {
        name = "_"
    } else {
        throw unsupported(forStmt.pattern, "this loop pattern")
    }
    var inner = context
    if name != "_" {
        inner.locals.insert(name)
    }
    let body = try translateStatements(
        Array(forStmt.body.statements), context: inner)
    let sequence = forStmt.sequence
    let header: String
    if let member = sequence.as(MemberAccessExprSyntax.self),
       member.declName.baseName.text == "allCases",
       let base = member.base {
        header = "TLASwift.ForEach(\"\(name)\", "
            + "in: TLASwift.AllCases(\(base.trimmedDescription).self))"
    } else if let range = rangeBounds(sequence) {
        let lower = try translateExpr(range.lower, context: context)
        let upper = try translateExpr(range.upper, context: context)
        let bound = range.inclusive ? "through" : "upTo"
        header = "TLASwift.ForEach(\"\(name)\", from: \(lower), "
            + "\(bound): \(upper))"
    } else if let array = sequence.as(ArrayExprSyntax.self) {
        // A literal's element type is inferred from its elements;
        // implicit enum cases need a qualification the macro
        // cannot invent.
        for element in array.elements {
            if let member = element.expression
                .as(MemberAccessExprSyntax.self), member.base == nil {
                throw ModelDiagnostic(
                    node: Syntax(element.expression),
                    message: "an implicit case in a for-loop "
                        + "literal cannot be typed; iterate "
                        + "'allCases' or write the qualified case"
                )
            }
        }
        let elements = try array.elements.map {
            try translateExpr($0.expression, context: context)
        }
        // The DSL iterable is a term of the array; spell it as
        // the literal term the source parser would build.
        header = "TLASwift.ForEach(\"\(name)\", in: "
            + "TLASwift.Term([\(elements.joined(separator: ", "))]))"
    } else {
        header = "TLASwift.ForEach(\"\(name)\", "
            + "in: \(try translateExpr(sequence, context: context)))"
    }
    let labelledHeader = label.map {
        String(header.dropLast()) + ", label: \"\($0)\")"
    } ?? header
    var lines = ["\(labelledHeader) { \(name) in"]
    lines += body.map { "    \($0)" }
    lines.append("}")
    return lines
}

/// A `while` loop in an action or predicate body, as the
/// DSL `While` / `WhileLet`: Bool clauses spell as the
/// condition list, and a leading optional binding carries
/// the clauses after it as its extra conditions. Analysis
/// unrolls the loop a bounded number of iterations and
/// crashes the check past the cap, as in the source
/// frontend.
func translateWhile(
    _ whileStmt: WhileStmtSyntax, label: String? = nil,
    context: ExprContext
) throws -> [String] {
    let conditions = Array(whileStmt.conditions)
    if let first = conditions.first,
       case .optionalBinding(let binding) = first.condition {
        guard binding.bindingSpecifier.text == "let" else {
            throw unsupported(
                binding,
                "a 'while var' binding (use 'while let' and a "
                    + "local 'var')")
        }
        guard let name = binding.pattern
                .as(IdentifierPatternSyntax.self)?.identifier.text,
              let value = binding.initializer?.value
        else {
            throw unsupported(binding, "this while binding")
        }
        var inner = context
        inner.locals.insert(name)
        var extraConditions: [String] = []
        for condition in conditions.dropFirst() {
            guard case .expression(let expr) = condition.condition else {
                throw unsupported(
                    condition,
                    "a second binding in a while condition list "
                        + "(bind one optional, or nest the loops)")
            }
            extraConditions.append(
                try translateExpr(expr, context: inner))
        }
        let body = try translateStatements(
            Array(whileStmt.body.statements), context: inner)
        var header = "TLASwift.WhileLet(\"\(name)\", "
            + "\(try translateExpr(value, context: context))"
        if !extraConditions.isEmpty {
            header += ", conditions: { \(name) in "
                + "[\(extraConditions.joined(separator: ", "))] }"
        }
        if let label {
            header += ", label: \"\(label)\""
        }
        header += ") { \(name) in"
        var lines = [header]
        lines += body.map { "    \($0)" }
        lines.append("}")
        return lines
    }
    var terms: [String] = []
    for condition in conditions {
        switch condition.condition {
        case .expression(let expr):
            terms.append(try translateExpr(expr, context: context))
        case .optionalBinding:
            throw ModelDiagnostic(
                node: Syntax(condition),
                message: "a 'while let' binding after a Bool "
                    + "clause cannot be spelled in the macros "
                    + "frontend; put the binding first "
                    + "('while let value = pending, open') or "
                    + "use the source frontend")
        default:
            throw unsupported(condition, "this while condition")
        }
    }
    let body = try translateStatements(
        Array(whileStmt.body.statements), context: context)
    let labelArg = label.map { ", label: \"\($0)\"" } ?? ""
    var lines = [
        "TLASwift.While(\(terms.joined(separator: ", "))\(labelArg)) {"
    ]
    lines += body.map { "    \($0)" }
    lines.append("}")
    return lines
}

/// The bounds of a range sequence (`1...2`, `1..<limit`), as an
/// unfolded operator sequence.
func rangeBounds(
    _ expr: ExprSyntax
) -> (lower: ExprSyntax, upper: ExprSyntax, inclusive: Bool)? {
    guard let sequence = expr.as(SequenceExprSyntax.self) else {
        return nil
    }
    let elements = Array(sequence.elements)
    guard elements.count == 3,
          let binary = elements[1].as(BinaryOperatorExprSyntax.self)
    else { return nil }
    switch binary.operator.text {
    case "...":
        return (elements[0], elements[2], true)
    case "..<":
        return (elements[0], elements[2], false)
    default:
        return nil
    }
}

func translateGuard(
    _ guardStmt: GuardStmtSyntax, rest: [CodeBlockItemSyntax],
    context: ExprContext
) throws -> [String] {
    let elseStatements = Array(guardStmt.body.statements)
    if context.pure {
        // The else body returns the failing path's value;
        // it rides each condition, as the source frontend's
        // desugaring puts it on each failing path.
        let elseLines = try translateStatements(
            elseStatements, context: context)
        func applyPure(
            _ conditions: [ConditionElementSyntax],
            context: ExprContext
        ) throws -> [String] {
            guard let first = conditions.first else {
                return try translateStatements(rest, context: context)
            }
            let remaining = Array(conditions.dropFirst())
            switch first.condition {
            case .expression(let expr):
                var lines = [
                    "TLASwift.Guard("
                        + "\(try translateExpr(expr, context: context))) {"
                ]
                lines += elseLines.map { "    \($0)" }
                lines.append("}")
                return lines + (try applyPure(remaining, context: context))
            case .optionalBinding(let binding):
                guard binding.bindingSpecifier.text == "let" else {
                    throw unsupported(
                        binding,
                        "a 'guard var' binding (use 'guard let' "
                            + "and a local 'var')")
                }
                guard let name = binding.pattern
                        .as(IdentifierPatternSyntax.self)?.identifier.text,
                      let value = binding.initializer?.value
                else {
                    throw unsupported(binding, "this guard binding")
                }
                var inner = context
                inner.locals.insert(name)
                var lines = [
                    "TLASwift.IfLet(\"\(name)\", "
                        + "\(try translateExpr(value, context: context))) "
                        + "{ \(name) in"
                ]
                lines += try applyPure(remaining, context: inner)
                    .map { "    \($0)" }
                lines.append("} else: {")
                lines += elseLines.map { "    \($0)" }
                lines.append("}")
                return lines
            default:
                throw unsupported(first, "this guard condition")
            }
        }
        return try applyPure(Array(guardStmt.conditions), context: context)
    }
    let isReturn = elseStatements.count == 1
        && elseStatements[0].item.as(ReturnStmtSyntax.self)?.expression == nil
    let jumpLines: [String]? = elseStatements.count == 1
        && (elseStatements[0].item.as(BreakStmtSyntax.self) != nil
            || elseStatements[0].item.as(ContinueStmtSyntax.self) != nil)
        ? try translateStatements(elseStatements, context: context)
        : nil
    guard isReturn || jumpLines != nil else {
        throw unsupported(
            guardStmt,
            "a guard whose else does not just return, break, "
                + "or continue")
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
            if let jumpLines {
                var lines = [
                    "TLASwift.Guard(\(try translateExpr(expr, context: context))) {"
                ]
                lines += jumpLines.map { "    \($0)" }
                lines.append("}")
                return lines
                    + (try apply(
                        Array(conditions.dropFirst()),
                        context: context))
            }
            return ["TLASwift.Guard(\(try translateExpr(expr, context: context)))"]
                + (try apply(Array(conditions.dropFirst()), context: context))
        case .optionalBinding(let binding):
            guard binding.bindingSpecifier.text == "let" else {
                throw unsupported(
                    binding,
                    "a 'guard var' binding (use 'guard let' and a "
                        + "local 'var')")
            }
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
            if let jumpLines {
                lines.append("} else: {")
                lines += jumpLines.map { "    \($0)" }
            }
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
    // Several conditions are the nested `if` they mean, as in
    // the source frontend: each clause is only evaluated
    // where the earlier ones held (so it may read an earlier
    // binding), and the else body rides each failing path.
    func apply(
        _ conditions: [ConditionElementSyntax], context: ExprContext
    ) throws -> [String] {
        guard let first = conditions.first else {
            return try translateStatements(thenStatements, context: context)
        }
        let rest = Array(conditions.dropFirst())
        switch first.condition {
        case .expression(let expr):
            var lines = [
                "TLASwift.If(\(try translateExpr(expr, context: context))) {"
            ]
            lines += try apply(rest, context: context)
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
            guard binding.bindingSpecifier.text == "let" else {
                throw unsupported(
                    binding,
                    "an 'if var' binding (use 'if let' and a local "
                        + "'var' inside the block)")
            }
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
                    + "\(try translateExpr(value, context: context))) "
                    + "{ \(name) in"
            ]
            lines += try apply(rest, context: inner)
                .map { "    \($0)" }
            // The else is always spelled, even when empty: an
            // `if let` without one stutters on the nil path,
            // where the DSL's else-less `IfLet` is the guard
            // form that disables the action.
            lines.append("} else: {")
            lines += elseLines.map { "    \($0)" }
            lines.append("}")
            return lines
        default:
            throw unsupported(first, "this if condition")
        }
    }
    return try apply(Array(ifExpr.conditions), context: context)
}

/// One action statement that is an expression: an assignment, a
/// compound assignment, or a collection mutation call.
func translateActionExpression(
    _ expr: ExprSyntax, context: ExprContext
) throws -> String {
    if let sequence = expr.as(SequenceExprSyntax.self) {
        let elements = Array(sequence.elements)
        guard elements.count >= 3, elements.count % 2 == 1 else {
            throw unsupported(expr, "this statement")
        }
        let target = elements[0]
        // The right-hand side may itself be a sequence
        // (`label = label + suffix`): everything after
        // the assignment operator, re-wrapped.
        let value: ExprSyntax = elements.count == 3
            ? elements[2]
            : ExprSyntax(SequenceExprSyntax(
                elements: ExprListSyntax(
                    Array(elements.dropFirst(2)))))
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
       context.locals.contains(reference.baseName.text) {
        let local = reference.baseName.text
        let method = member.declName.baseName.text
        switch method {
        case "append", "insert", "remove":
            guard call.arguments.count == 1,
                  let argument = call.arguments.first,
                  argument.label == nil
            else {
                throw unsupported(call, "this \(method) call")
            }
            let element = try translateExpr(
                argument.expression, context: context)
            let constructor = method == "append" ? "AppendLocal"
                : method == "insert" ? "InsertLocal" : "RemoveLocal"
            return "TLASwift.\(constructor)(\"\(local)\", \(element))"
        case "removeFirst":
            guard call.arguments.isEmpty else {
                throw unsupported(call, "removeFirst with an argument")
            }
            return "TLASwift.RemoveFirstLocal(\"\(local)\")"
        default:
            throw unsupported(call, "the method '\(method)'")
        }
    }
    if let call = expr.as(FunctionCallExprSyntax.self),
       let member = call.calledExpression.as(MemberAccessExprSyntax.self),
       let base = member.base,
       let reference = base.as(DeclReferenceExprSyntax.self),
       context.variables.contains(reference.baseName.text) {
        if context.pure {
            throw ModelDiagnostic(
                node: Syntax(call),
                message: "a predicate body cannot mutate state "
                    + "variable '\(reference.baseName.text)'; "
                    + "only a local 'var' may be mutated there")
        }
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
    if let call = expr.as(FunctionCallExprSyntax.self),
       let member = call.calledExpression.as(MemberAccessExprSyntax.self),
       let base = member.base,
       let path = macroStructPath(of: base, context: context),
       path.count > 1 {
        // A collection field's mutation:
        // `queue.items.append(x)` assigns the flat handle.
        let resolved = try macroResolvePath(
            path, context: context, node: Syntax(call))
        guard case .leaf(let flatName, _, let isVar, let remaining)
            = resolved, remaining.isEmpty else {
            throw ModelDiagnostic(
                node: Syntax(call),
                message: "'\(path.joined(separator: "."))' is "
                    + "not a collection field that can be mutated")
        }
        if context.pure {
            throw ModelDiagnostic(
                node: Syntax(call),
                message: "a predicate body cannot mutate state "
                    + "'\(path.joined(separator: "."))'; only a "
                    + "local 'var' may be mutated there")
        }
        guard isVar, context.variables.contains(flatName) else {
            throw ModelDiagnostic(
                node: Syntax(call),
                message: "cannot mutate "
                    + "'\(path.joined(separator: "."))'; the "
                    + "field is a 'let'")
        }
        let method = member.declName.baseName.text
        switch method {
        case "append", "insert", "remove":
            guard call.arguments.count == 1,
                  let argument = call.arguments.first,
                  argument.label == nil
            else {
                throw unsupported(call, "this \(method) call")
            }
            let element = try translateExpr(
                argument.expression, context: context)
            let constructor = method == "append" ? "Append"
                : method == "insert" ? "Insert" : "Remove"
            return "TLASwift.\(constructor)(\(flatName), \(element))"
        case "removeFirst":
            guard call.arguments.isEmpty else {
                throw unsupported(call, "removeFirst with an argument")
            }
            return "TLASwift.RemoveFirst(\(flatName))"
        default:
            throw unsupported(call, "the method '\(method)'")
        }
    }
    if context.pure {
        throw unsupported(
            expr,
            "this statement in a predicate (a predicate body "
                + "assigns only locals and returns a value on "
                + "every path)")
    }
    throw unsupported(expr, "this statement")
}

func translateAssign(
    target: ExprSyntax, value: ExprSyntax, compound: String?,
    context: ExprContext
) throws -> String {
    // The assigned term; `nil` and `[]` go through the
    // value-typed `Assign` overload instead of a term.
    func assignedTerm(
        current: String?, expectedType: String? = nil
    ) throws -> String {
        if let compound, let current {
            return "(\(current) \(compound) "
                + "\(try translateExpr(value, context: context)))"
        }
        return try translateExpr(
            value, context: context, expectedType: expectedType)
    }

    if let reference = target.as(DeclReferenceExprSyntax.self) {
        let name = reference.baseName.text
        if let type = context.structStates[name] {
            // Assigning the whole value: one assignment per
            // leaf field, in declaration order. A `let`
            // field changes here, as replacing the whole
            // value replaces it in Swift.
            guard compound == nil else {
                throw ModelDiagnostic(
                    node: Syntax(target),
                    message: "'\(name)' is a '\(type)' value; "
                        + "assign the whole value with '=', or "
                        + "assign its fields")
            }
            if context.pure {
                throw ModelDiagnostic(
                    node: Syntax(target),
                    message: "a predicate body cannot assign "
                        + "state '\(name)'; only a local 'var' "
                        + "may be assigned there")
            }
            let leaves = try macroLeafSuffixes(
                of: type, types: context.structTypes,
                spellings: context.structSpellings,
                node: Syntax(target))
            guard leaves.allSatisfy({
                context.variables.contains(name + $0.suffix)
            }) else {
                throw ModelDiagnostic(
                    node: Syntax(target),
                    message: "cannot assign to '\(name)'; it "
                        + "is a 'let' constant")
            }
            guard let whole = try macroWholeLeaves(
                value, context: context) else {
                throw ModelDiagnostic(
                    node: Syntax(value),
                    message: "'\(name)' is a '\(type)' value; "
                        + "assign a constructed value, as "
                        + "'\(name) = \(type)()', a copy of "
                        + "another '\(type)' property, or "
                        + "assign its fields")
            }
            guard whole.type == type else {
                throw ModelDiagnostic(
                    node: Syntax(value),
                    message: "'\(name)' is a '\(type)' value, "
                        + "not a '\(whole.type)'")
            }
            return whole.leaves.map {
                "TLASwift.Assign(\(name + $0.suffix), \($0.term))"
            }.joined(separator: "\n")
        }
        if context.variables.contains(name) {
            if context.pure {
                throw ModelDiagnostic(
                    node: Syntax(target),
                    message: "a predicate body cannot assign state "
                        + "variable '\(name)'; only a local 'var' "
                        + "may be assigned there")
            }
            if compound == nil, value.is(NilLiteralExprSyntax.self) {
                return "TLASwift.Assign(\(name), nil)"
            }
            if compound == nil,
               let array = value.as(ArrayExprSyntax.self),
               array.elements.isEmpty {
                return "TLASwift.Assign(\(name), [])"
            }
            if compound == nil,
               let dictionary = value.as(DictionaryExprSyntax.self),
               case .colon = dictionary.content {
                return "TLASwift.Assign(\(name), [:])"
            }
            let term = try assignedTerm(
                current: "\(name).term",
                expectedType: context.types[name])
            return "TLASwift.Assign(\(name), \(term))"
        }
        if context.locals.contains(name) {
            let term = try assignedTerm(
                current: name, expectedType: context.localTypes[name])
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
    if let path = macroStructPath(of: target, context: context),
       path.count > 1 {
        switch try macroResolvePath(
            path, context: context, node: Syntax(target)) {
        case .leaf(let flatName, let annotation, let isVar, let remaining)
            where remaining.isEmpty:
            if context.pure {
                throw ModelDiagnostic(
                    node: Syntax(target),
                    message: "a predicate body cannot assign "
                        + "state '\(path.joined(separator: "."))'; "
                        + "only a local 'var' may be assigned there")
            }
            guard isVar, context.variables.contains(flatName) else {
                throw ModelDiagnostic(
                    node: Syntax(target),
                    message: "cannot assign to "
                        + "'\(path.joined(separator: "."))'; "
                        + "the field is a 'let', so assign the "
                        + "whole value or declare the field 'var'")
            }
            if compound == nil, value.is(NilLiteralExprSyntax.self) {
                return "TLASwift.Assign(\(flatName), nil)"
            }
            if compound == nil,
               let array = value.as(ArrayExprSyntax.self),
               array.elements.isEmpty {
                return "TLASwift.Assign(\(flatName), [])"
            }
            if compound == nil,
               let dictionary = value.as(DictionaryExprSyntax.self),
               case .colon = dictionary.content {
                return "TLASwift.Assign(\(flatName), [:])"
            }
            let term = try assignedTerm(
                current: "\(flatName).term",
                expectedType: annotation ?? context.types[flatName])
            return "TLASwift.Assign(\(flatName), \(term))"
        case .leaf:
            throw ModelDiagnostic(
                node: Syntax(target),
                message: "cannot assign to "
                    + "'\(path.joined(separator: "."))'; it is "
                    + "a member of a field value, not a field")
        case .node(let type, _):
            throw ModelDiagnostic(
                node: Syntax(target),
                message: "'\(path.joined(separator: "."))' is a "
                    + "'\(type)' value; assign its fields")
        }
    }
    if let member = target.as(MemberAccessExprSyntax.self),
       let base = member.base,
       let reference = base.as(DeclReferenceExprSyntax.self) {
        // A tuple element assignment: `pair.count = ...` /
        // `pair.0 += 1` on a state variable, or on a local.
        let baseName = reference.baseName.text
        let memberName = member.declName.baseName.text
        let labels = context.tupleLabels[baseName]
            ?? context.localTupleLabels[baseName]
        let isVariable = context.variables.contains(baseName)
        let isLocal = context.locals.contains(baseName)
        if labels != nil || Int(memberName) != nil,
           isVariable || isLocal {
            let element: (accessor: String, field: String, index: Int)?
            if let labels {
                element = tupleAccessor(memberName, labels: labels)
            } else if let position = Int(memberName) {
                element = tupleAccessor(
                    memberName,
                    labels: [String?](
                        repeating: nil, count: position + 1))
            } else {
                element = nil
            }
            guard let element else {
                throw ModelDiagnostic(
                    node: Syntax(target),
                    message: "tuple '\(baseName)' has no "
                        + "element '.\(memberName)'; the "
                        + "elements are "
                        + (labels ?? []).enumerated().map {
                            $0.element ?? ".\($0.offset)"
                        }.joined(separator: ", "))
            }
            if isVariable {
                if context.pure {
                    throw ModelDiagnostic(
                        node: Syntax(target),
                        message: "a predicate body cannot "
                            + "assign state variable "
                            + "'\(baseName)'; only a local "
                            + "'var' may be assigned there")
                }
                let term = try assignedTerm(
                    current: "\(baseName).term.\(element.accessor)")
                return "TLASwift.AssignField(\(baseName), "
                    + "\"\(element.field)\", \(term))"
            }
            let term = try assignedTerm(
                current: "\(baseName).\(element.accessor)")
            return "TLASwift.AssignFieldLocal(\"\(baseName)\", "
                + "\"\(element.field)\", \(term))"
        }
    }
    if let subscriptCall = target.as(SubscriptCallExprSyntax.self),
       let path = macroStructPath(
           of: subscriptCall.calledExpression, context: context),
       path.count > 1,
       let keyExpr = subscriptKey(subscriptCall) {
        switch try macroResolvePath(
            path, context: context, node: Syntax(target)) {
        case .leaf(let flatName, _, let isVar, let remaining)
            where remaining.isEmpty:
            if context.pure {
                throw ModelDiagnostic(
                    node: Syntax(target),
                    message: "a predicate body cannot assign "
                        + "state '\(path.joined(separator: "."))'; "
                        + "only a local 'var' may be assigned there")
            }
            guard isVar, context.variables.contains(flatName) else {
                throw ModelDiagnostic(
                    node: Syntax(target),
                    message: "cannot assign into "
                        + "'\(path.joined(separator: "."))'; "
                        + "the field is a 'let'")
            }
            let key = try translateExpr(keyExpr, context: context)
            let term = try assignedTerm(
                current: "\(flatName).term[\(key)]")
            return "TLASwift.Assign(\(flatName), \(key), \(term))"
        case .leaf, .node:
            throw ModelDiagnostic(
                node: Syntax(target),
                message: "'\(path.joined(separator: "."))' is "
                    + "not a collection field that can be "
                    + "assigned into")
        }
    }
    if let subscriptCall = target.as(SubscriptCallExprSyntax.self),
       let reference = subscriptCall.calledExpression
           .as(DeclReferenceExprSyntax.self),
       context.locals.contains(reference.baseName.text),
       let keyExpr = subscriptKey(subscriptCall) {
        let local = reference.baseName.text
        let key = try translateExpr(keyExpr, context: context)
        let term = try assignedTerm(current: "\(local)[\(key)]")
        return "TLASwift.AssignLocal(\"\(local)\", \(key), \(term))"
    }
    if let subscriptCall = target.as(SubscriptCallExprSyntax.self),
       let reference = subscriptCall.calledExpression
           .as(DeclReferenceExprSyntax.self),
       context.variables.contains(reference.baseName.text),
       let keyExpr = subscriptKey(subscriptCall) {
        if context.pure {
            throw ModelDiagnostic(
                node: Syntax(target),
                message: "a predicate body cannot assign state "
                    + "variable '\(reference.baseName.text)'; "
                    + "only a local 'var' may be assigned there")
        }
        let variable = reference.baseName.text
        let key = try translateExpr(keyExpr, context: context)
        let term = try assignedTerm(current: "\(variable).term[\(key)]")
        return "TLASwift.Assign(\(variable), \(key), \(term))"
    }
    throw unsupported(target, "this assignment target")
}
