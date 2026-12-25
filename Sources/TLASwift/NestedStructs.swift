// Nested struct types: a struct declared inside the model
// struct (or inside another nested struct), held as state
// through a stored property of that type. The IR has no
// record state variable, so analysis desugars such a
// property to one flat state variable per leaf field
// (`progress.done` is the variable `progressDone`), as the
// struct sugar itself desugars to the top-level spelling
// and a nested enum's flat name is its identity. Field
// reads and assignments rewrite to the flat name, a whole
// assignment through the memberwise initializer (or a copy
// of another value of the same type) expands to one
// assignment per field in declaration order, and comparing
// two whole values is the conjunction of the field
// comparisons. A whole value is not a term: it cannot be
// read, passed, returned, or stored in a collection, and
// each such use is a semantic error naming the fields,
// never a silent misreading.

/// The leaf fields of one nested-struct value, in
/// declaration order: the flat-name suffix (`Done`,
/// `InnerValue`), the field's annotation and initial
/// expression, and whether a direct field assignment may
/// write it (a `let` field of a `var` value may only change
/// by assigning the whole value, as in Swift).
private struct StructLeaf {
    let suffix: String
    let annotation: TypeAnnotation?
    let initial: Expr
    let isMutable: Bool
    let line: Int
}

private func capitalised(_ name: String) -> String {
    guard let first = name.first else { return name }
    return first.uppercased() + name.dropFirst()
}

/// Desugars nested-struct state properties to flat field
/// variables and rewrites every field access to the flat
/// name. A model with no nested struct types passes through
/// unchanged, except that a dotted assignment target
/// (`progress.done = 1` with no such state property) is
/// diagnosed here rather than read as a dictionary write.
func expandingNestedStructs(_ model: Model) throws(TLAError) -> Model {
    // The struct type registry, by flat name. A qualified
    // spelling (`Job.Progress`, `Wrapper.Inner`,
    // `Self.Progress` inside the model struct) resolves to
    // the same declaration; the flat name is the identity,
    // so two nested structs of one name collide.
    var types: [String: StructDecl] = [:]
    var spellings: [String: String] = [:]
    func register(_ decl: StructDecl) throws(TLAError) {
        if let tag = decl.tags.first {
            throw TLAError.semantic(
                line: tag.line,
                message: "tag '@\(tag.name)' cannot annotate "
                    + "nested struct '\(decl.name)'; tags go "
                    + "above an action or a Bool predicate")
        }
        if ["Int", "Bool", "String", "Set", "Array",
            "Optional", "Dictionary", "Any"].contains(decl.name) {
            throw TLAError.semantic(
                line: decl.line,
                message: "nested struct '\(decl.name)' shadows "
                    + "the built-in type of the same name")
        }
        if types[decl.name] != nil {
            throw TLAError.semantic(
                line: decl.line,
                message: "'\(decl.name)' is already declared; "
                    + "a nested struct's flat name is its "
                    + "identity, so rename one of them")
        }
        var seenFields: Set<String> = []
        for field in decl.fields {
            if let tag = field.tags.first {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "tag '@\(tag.name)' cannot annotate "
                        + "field '\(field.name)' of nested "
                        + "struct '\(decl.name)'; tags go above "
                        + "an action or a Bool predicate")
            }
            guard seenFields.insert(field.name).inserted else {
                throw TLAError.semantic(
                    line: field.line,
                    message: "nested struct '\(decl.name)' "
                        + "declares field '\(field.name)' twice")
            }
            if field.annotation == nil, field.initial == nil {
                throw TLAError.semantic(
                    line: field.line,
                    message: "field '\(field.name)' of nested "
                        + "struct '\(decl.name)' needs a type "
                        + "annotation or a default value, as "
                        + "'var \(field.name): Int'")
            }
        }
        types[decl.name] = decl
        spellings[decl.name] = decl.name
        if let parentName = decl.parentName {
            let chain = parentName.split(separator: ".").map(String.init)
            for start in chain.indices {
                let spelling = (Array(chain[start...]) + [decl.name])
                    .joined(separator: ".")
                spellings[spelling] = decl.name
            }
            if chain.count == 1 {
                spellings["Self.\(decl.name)"] = decl.name
            }
        }
        for nested in decl.nested {
            try register(nested)
        }
    }
    for decl in model.structs {
        try register(decl)
    }

    // A struct type name colliding with another declaration
    // would make a constructor call ambiguous with a helper
    // call and a field read ambiguous with a variable.
    let otherNames: [(String, Int)] =
        model.enums.map { ($0.name, $0.line) }
        + model.variables.map { ($0.name, $0.line) }
        + model.constants.map { ($0.name, $0.line) }
        + model.functions.map { ($0.name, $0.line) }
        + model.computed.map { ($0.name, $0.line) }
        + (model.structName.map { [($0, 1)] } ?? [])
    for (name, line) in otherNames where types[name] != nil {
        throw TLAError.semantic(
            line: line,
            message: "'\(name)' is already declared as a "
                + "nested struct type; rename one of them")
    }

    func structType(ofAnnotation annotation: TypeAnnotation?) -> String? {
        guard case .named(let name) = annotation else { return nil }
        return spellings[name]
    }

    /// Whether an annotation mentions a struct type anywhere
    /// but as the whole annotation (a collection, optional,
    /// or dictionary of struct values is not supported).
    func annotationMentionsStruct(_ annotation: TypeAnnotation) -> Bool {
        switch annotation {
        case .named(let name):
            return spellings[name] != nil
        case .dictionary(let key, let value):
            return annotationMentionsStruct(key)
                || annotationMentionsStruct(value)
        case .optional(let wrapped), .array(let wrapped),
             .set(let wrapped):
            return annotationMentionsStruct(wrapped)
        case .tuple(let fields):
            return fields.contains {
                annotationMentionsStruct($0.annotation)
            }
        }
    }

    func rejectStructAnnotation(
        _ annotation: TypeAnnotation?, line: Int, where what: String
    ) throws(TLAError) {
        guard let annotation,
              annotationMentionsStruct(annotation) else { return }
        throw TLAError.semantic(
            line: line,
            message: "a nested struct value cannot be \(what); "
                + "it is held as state through a stored "
                + "property and read field by field")
    }

    /// The constructor call an expression is, when it
    /// constructs a nested struct value: the type's flat
    /// name and the labelled field arguments.
    func constructor(
        _ expr: Expr
    ) -> (type: String, arguments: [CallArgument])? {
        guard case .functionCall(let name, let arguments) = expr.kind,
              let type = spellings[name] else { return nil }
        return (type, arguments)
    }

    /// The leaf fields of a value of `type`, with each
    /// leaf's initial expression from the memberwise
    /// arguments where given and the field default
    /// otherwise. `stack` is the type path being expanded,
    /// so a recursive type is diagnosed instead of
    /// expanding forever.
    func leaves(
        of type: String,
        arguments: [CallArgument]?,
        wholeMutable: Bool,
        line: Int,
        stack: [String]
    ) throws(TLAError) -> [StructLeaf] {
        guard !stack.contains(type) else {
            throw TLAError.semantic(
                line: line,
                message: "nested struct '\(type)' contains "
                    + "itself; a recursive value would expand "
                    + "to infinitely many field variables")
        }
        guard let decl = types[type] else {
            throw TLAError.semantic(
                line: line, message: "unknown nested struct '\(type)'")
        }
        var given: [String: Expr] = [:]
        for argument in arguments ?? [] {
            guard let label = argument.label else {
                throw TLAError.semantic(
                    line: argument.value.line,
                    message: "memberwise initializer arguments "
                        + "are labelled by field, as "
                        + "'\(type)(done: 0)'")
            }
            guard decl.fields.contains(where: { $0.name == label })
            else {
                throw TLAError.semantic(
                    line: argument.value.line,
                    message: "'\(type)' has no field '\(label)'; "
                        + "its fields are "
                        + decl.fields.map(\.name).joined(separator: ", "))
            }
            guard given[label] == nil else {
                throw TLAError.semantic(
                    line: argument.value.line,
                    message: "field '\(label)' of '\(type)' is "
                        + "given twice")
            }
            given[label] = argument.value
        }
        var result: [StructLeaf] = []
        for field in decl.fields {
            let suffix = capitalised(field.name)
            let fieldType = structType(ofAnnotation: field.annotation)
            let givenValue = given[field.name]
            let givenConstructor = givenValue.flatMap(constructor)
            let defaultConstructor = field.initial.flatMap(constructor)
            if let fieldType {
                if let givenValue, givenConstructor == nil {
                    throw TLAError.semantic(
                        line: givenValue.line,
                        message: "field '\(field.name)' of "
                            + "'\(type)' is a '\(fieldType)' "
                            + "value; construct it as "
                            + "'\(field.name): \(fieldType)(...)'")
                }
                if let givenConstructor,
                   givenConstructor.type != fieldType {
                    throw TLAError.semantic(
                        line: givenValue?.line ?? line,
                        message: "field '\(field.name)' of "
                            + "'\(type)' is a '\(fieldType)', "
                            + "not a '\(givenConstructor.type)'")
                }
                if givenValue == nil, field.initial != nil,
                   defaultConstructor == nil {
                    throw TLAError.semantic(
                        line: field.line,
                        message: "field '\(field.name)' of "
                            + "'\(type)' is a '\(fieldType)' "
                            + "value; its default must construct "
                            + "one, as '= \(fieldType)()'")
                }
                let subArguments = givenConstructor?.arguments
                    ?? defaultConstructor?.arguments
                if subArguments == nil {
                    throw TLAError.semantic(
                        line: line,
                        message: "field '\(field.name)' of "
                            + "'\(type)' has no default; give "
                            + "it a value, as "
                            + "'\(field.name): \(fieldType)()'")
                }
                let subLeaves = try leaves(
                    of: fieldType, arguments: subArguments,
                    wholeMutable: wholeMutable,
                    line: givenValue?.line ?? field.line,
                    stack: stack + [type])
                result += subLeaves.map {
                    StructLeaf(
                        suffix: suffix + $0.suffix,
                        annotation: $0.annotation,
                        initial: $0.initial,
                        isMutable: $0.isMutable,
                        line: $0.line)
                }
                continue
            }
            if let annotation = field.annotation,
               annotationMentionsStruct(annotation) {
                throw TLAError.semantic(
                    line: field.line,
                    message: "field '\(field.name)' of "
                        + "'\(type)' cannot hold a collection "
                        + "or optional of nested struct values; "
                        + "declare the value as its own field")
            }
            if givenConstructor != nil {
                throw TLAError.semantic(
                    line: givenValue?.line ?? line,
                    message: "field '\(field.name)' of "
                        + "'\(type)' is not a nested struct "
                        + "value; give it a value of its own type")
            }
            if let defaultConstructor {
                // A field whose type is the constructed
                // struct, inferred from its default.
                if let givenValue,
                   constructor(givenValue) == nil {
                    throw TLAError.semantic(
                        line: givenValue.line,
                        message: "field '\(field.name)' of "
                            + "'\(type)' is a "
                            + "'\(defaultConstructor.type)' "
                            + "value; construct it as "
                            + "'\(field.name): "
                            + "\(defaultConstructor.type)(...)'")
                }
                let subLeaves = try leaves(
                    of: defaultConstructor.type,
                    arguments: givenValue.flatMap(constructor)?.arguments
                        ?? defaultConstructor.arguments,
                    wholeMutable: wholeMutable,
                    line: givenValue?.line ?? field.line,
                    stack: stack + [type])
                result += subLeaves.map {
                    StructLeaf(
                        suffix: suffix + $0.suffix,
                        annotation: $0.annotation,
                        initial: $0.initial,
                        isMutable: $0.isMutable,
                        line: $0.line)
                }
                continue
            }
            guard let initial = givenValue ?? field.initial else {
                throw TLAError.semantic(
                    line: line,
                    message: "field '\(field.name)' of "
                        + "'\(type)' has no default; give it a "
                        + "value, as '\(field.name): 0'")
            }
            result.append(StructLeaf(
                suffix: suffix,
                annotation: field.annotation,
                initial: initial,
                isMutable: wholeMutable && field.isMutable,
                line: field.line))
        }
        return result
    }

    // The struct-typed state properties and constants, by
    // name, with their type and whole-value mutability.
    var structStates: [String: (type: String, isMutable: Bool)] = [:]
    func stateType(
        annotation: TypeAnnotation?, initial: Expr, name: String,
        line: Int
    ) throws(TLAError) -> String? {
        let annotated = structType(ofAnnotation: annotation)
        let constructed = constructor(initial)
        if let annotated {
            guard let constructed else {
                throw TLAError.semantic(
                    line: line,
                    message: "'\(name)' is a '\(annotated)' "
                        + "value; initialise it by constructing "
                        + "one, as '= \(annotated)()'")
            }
            guard constructed.type == annotated else {
                throw TLAError.semantic(
                    line: line,
                    message: "'\(name)' is annotated "
                        + "'\(annotated)' but initialised with "
                        + "a '\(constructed.type)'")
            }
            return annotated
        }
        if let annotation, annotationMentionsStruct(annotation) {
            throw TLAError.semantic(
                line: line,
                message: "'\(name)' cannot hold a collection "
                    + "or optional of nested struct values; "
                    + "declare the value as its own property")
        }
        return constructed?.type
    }
    for variable in model.variables {
        if let type = try stateType(
            annotation: variable.annotation,
            initial: variable.initial,
            name: variable.name, line: variable.line) {
            structStates[variable.name] = (type, true)
        }
    }
    for constant in model.constants {
        if let type = try stateType(
            annotation: constant.annotation,
            initial: constant.value,
            name: constant.name, line: constant.line) {
            structStates[constant.name] = (type, false)
        }
    }

    /// The field path an expression reads from a struct
    /// state property, when it is one: `progress`,
    /// `progress.inner`, `progress.done` as written in any
    /// of the parser's shapes.
    func structPath(of expr: Expr) -> [String]? {
        switch expr.kind {
        case .identifier(let name):
            return structStates[name] == nil ? nil : [name]
        case .memberAccess(let typeName, let caseName):
            guard let typeName else { return nil }
            let path = typeName.split(separator: ".").map(String.init)
                + [caseName]
            return structStates[path[0]] == nil ? nil : path
        case .member(let base, let name):
            guard let path = structPath(of: base) else { return nil }
            return path + [name]
        default:
            return nil
        }
    }

    /// Resolves a field path under a struct state property
    /// to the leaf's flat name, or to the sub-struct node it
    /// names. An unknown field names the fields there are.
    enum ResolvedPath {
        /// A leaf field, plus any member names read off the
        /// leaf value itself (`progress.queue.count`).
        case leaf(flatName: String, isMutable: Bool, remaining: [String])
        case node(type: String, flatPrefix: String)
    }
    func resolvePath(
        _ path: [String], line: Int, column: Int = 0
    ) throws(TLAError) -> ResolvedPath {
        let root = path[0]
        guard let state = structStates[root] else {
            throw TLAError.semantic(
                line: line, column: column > 0 ? column : nil,
                message: "'\(path.joined(separator: "."))' is "
                    + "not a nested-struct state property; a "
                    + "dotted assignment target must be a "
                    + "field of one")
        }
        var type = state.type
        var flatPrefix = root
        var isMutable = state.isMutable
        for (index, component) in path.dropFirst().enumerated() {
            guard let decl = types[type] else { break }
            guard let field = decl.fields.first(
                where: { $0.name == component }) else {
                let prefix = path[..<(index + 1)]
                    .joined(separator: ".")
                throw TLAError.semantic(
                    line: line,
                    message: "'\(prefix)' has no field "
                        + "'\(component)'; the fields of "
                        + "'\(type)' are "
                        + decl.fields.map(\.name).joined(separator: ", "))
            }
            flatPrefix += capitalised(component)
            isMutable = isMutable && field.isMutable
            let fieldType = structType(ofAnnotation: field.annotation)
                ?? field.initial.flatMap(constructor)?.type
            guard let fieldType else {
                return .leaf(
                    flatName: flatPrefix, isMutable: isMutable,
                    remaining: Array(path[(index + 2)...]))
            }
            if index == path.count - 2 {
                return .node(type: fieldType, flatPrefix: flatPrefix)
            }
            type = fieldType
        }
        return .node(type: type, flatPrefix: flatPrefix)
    }

    func wholeReadError(
        _ name: String, type: String, line: Int, column: Int = 0
    ) -> TLAError {
        let fields = types[type]?.fields.map(\.name)
            .joined(separator: ", ") ?? ""
        return TLAError.semantic(
            line: line, column: column > 0 ? column : nil,
            message: "'\(name)' is a '\(type)' value and is "
                + "read field by field, as "
                + "'\(name).\(types[type]?.fields.first?.name ?? "field")'; "
                + "its fields are \(fields)")
    }

    /// The flat-name suffixes of a type's leaf fields, in
    /// declaration order, without needing field values.
    func leafSuffixes(
        of type: String, line: Int, stack: [String]
    ) throws(TLAError) -> [String] {
        guard !stack.contains(type) else {
            throw TLAError.semantic(
                line: line,
                message: "nested struct '\(type)' contains "
                    + "itself; a recursive value would expand "
                    + "to infinitely many field variables")
        }
        guard let decl = types[type] else { return [] }
        var result: [String] = []
        for field in decl.fields {
            let suffix = capitalised(field.name)
            if let fieldType = structType(
                ofAnnotation: field.annotation)
                ?? field.initial.flatMap(constructor)?.type {
                result += try leafSuffixes(
                    of: fieldType, line: line, stack: stack + [type]
                ).map { suffix + $0 }
            } else {
                result.append(suffix)
            }
        }
        return result
    }

    /// The leaf expressions of a whole value: a struct
    /// state property's flat variables, or a constructor's
    /// field values, each with its flat-name suffix.
    func wholeLeaves(
        _ expr: Expr
    ) throws(TLAError) -> (type: String, leaves: [(suffix: String, expr: Expr)])? {
        if case .identifier(let name) = expr.kind,
           let state = structStates[name] {
            let suffixes = try leafSuffixes(
                of: state.type, line: expr.line, stack: [])
            return (state.type, suffixes.map {
                (suffix: $0,
                 expr: Expr(
                    .identifier(name + $0), line: expr.line, column: expr.column))
            })
        }
        if let constructed = constructor(expr) {
            let leaves = try leaves(
                of: constructed.type,
                arguments: constructed.arguments,
                wholeMutable: true, line: expr.line, stack: [])
            var whole: [(suffix: String, expr: Expr)] = []
            for leaf in leaves {
                whole.append((
                    suffix: leaf.suffix,
                    expr: try rewrite(leaf.initial)))
            }
            return (constructed.type, whole)
        }
        return nil
    }

    func rewriteAll(_ exprs: [Expr]) throws(TLAError) -> [Expr] {
        var result: [Expr] = []
        for expr in exprs {
            result.append(try rewrite(expr))
        }
        return result
    }

    func rewrite(_ expr: Expr) throws(TLAError) -> Expr {
        // A field read, in either parser shape.
        if let path = structPath(of: expr), path.count > 1 {
            switch try resolvePath(path, line: expr.line, column: expr.column) {
            case .leaf(let flatName, _, let remaining):
                return remaining.reduce(
                    Expr(.identifier(flatName), line: expr.line, column: expr.column)
                ) {
                    Expr(.member(base: $0, name: $1), line: expr.line, column: expr.column)
                }
            case .node(let type, _):
                throw wholeReadError(
                    path.joined(separator: "."), type: type,
                    line: expr.line, column: expr.column)
            }
        }
        switch expr.kind {
        case .identifier(let name):
            if let state = structStates[name] {
                throw wholeReadError(
                    name, type: state.type, line: expr.line, column: expr.column)
            }
            if types[name] != nil {
                throw TLAError.semantic(
                    line: expr.line, column: expr.column > 0 ? expr.column : nil,
                    message: "'\(name)' is a nested struct "
                        + "type, not a value; construct one as "
                        + "'\(name)()' where a value is held")
            }
            return expr
        case .literal, .memberAccess, .nilLiteral:
            return expr
        case .binary(let op, let left, let right)
            where op == .equal || op == .notEqual:
            if let leftWhole = try wholeLeaves(left),
               let rightWhole = try wholeLeaves(right) {
                guard leftWhole.type == rightWhole.type else {
                    throw TLAError.semantic(
                        line: expr.line, column: expr.column > 0 ? expr.column : nil,
                        message: "cannot compare a "
                            + "'\(leftWhole.type)' value with a "
                            + "'\(rightWhole.type)' value")
                }
                var conjunction: Expr?
                for (leftLeaf, rightLeaf) in zip(
                    leftWhole.leaves, rightWhole.leaves) {
                    let equality = Expr(
                        .binary(.equal, leftLeaf.expr, rightLeaf.expr),
                        line: expr.line, column: expr.column)
                    conjunction = conjunction.map {
                        Expr(.binary(.and, $0, equality), line: expr.line, column: expr.column)
                    } ?? equality
                }
                let equal = conjunction
                    ?? Expr(.literal(.bool(true)), line: expr.line, column: expr.column)
                return op == .equal
                    ? equal
                    : Expr(.unary(.not, equal), line: expr.line, column: expr.column)
            }
            let leftIsWhole = try wholeLeaves(left) != nil
            let rightIsWhole = try wholeLeaves(right) != nil
            if leftIsWhole || rightIsWhole {
                throw TLAError.semantic(
                    line: expr.line, column: expr.column > 0 ? expr.column : nil,
                    message: "a nested struct value compares "
                        + "only with another value of the same "
                        + "type, field by field")
            }
            return Expr(
                .binary(op, try rewrite(left), try rewrite(right)),
                line: expr.line, column: expr.column)
        case .binary(let op, let left, let right):
            return Expr(
                .binary(op, try rewrite(left), try rewrite(right)),
                line: expr.line, column: expr.column)
        case .unary(let op, let inner):
            return Expr(.unary(op, try rewrite(inner)), line: expr.line, column: expr.column)
        case .dictionaryLiteral(let entries):
            var rewritten: [DictionaryLiteralEntry] = []
            for entry in entries {
                rewritten.append(DictionaryLiteralEntry(
                    key: try rewrite(entry.key),
                    value: try rewrite(entry.value)))
            }
            return Expr(
                .dictionaryLiteral(rewritten), line: expr.line, column: expr.column)
        case .index(let base, let key):
            return Expr(
                .index(base: try rewrite(base), key: try rewrite(key)),
                line: expr.line, column: expr.column)
        case .dictionaryUpdate(let base, let key, let value):
            return Expr(.dictionaryUpdate(
                base: try rewrite(base), key: try rewrite(key),
                value: try rewrite(value)), line: expr.line, column: expr.column)
        case .coalesce(let left, let right):
            return Expr(
                .coalesce(try rewrite(left), try rewrite(right)),
                line: expr.line, column: expr.column)
        case .unwrap(let inner):
            return Expr(.unwrap(try rewrite(inner)), line: expr.line, column: expr.column)
        case .arrayLiteral(let elements):
            return Expr(
                .arrayLiteral(try rewriteAll(elements)),
                line: expr.line, column: expr.column)
        case .setLiteral(let elements):
            return Expr(
                .setLiteral(try rewriteAll(elements)),
                line: expr.line, column: expr.column)
        case .tupleLiteral(let elements):
            return Expr(
                .tupleLiteral(try elements.map {
                    (element) throws(TLAError) in
                    CallArgument(
                        label: element.label,
                        value: try rewrite(element.value))
                }),
                line: expr.line, column: expr.column)
        case .member(let base, let name):
            return Expr(
                .member(base: try rewrite(base), name: name),
                line: expr.line, column: expr.column)
        case .call(let base, let method, let arguments):
            return Expr(.call(
                base: try rewrite(base), method: method,
                arguments: try rewriteAll(arguments)),
                line: expr.line, column: expr.column)
        case .allSatisfy(let base, let predicate):
            return Expr(.allSatisfy(
                base: try rewrite(base),
                predicate: try rewrite(predicate)), line: expr.line, column: expr.column)
        case .append(let base, let element):
            return Expr(.append(
                base: try rewrite(base), element: try rewrite(element)),
                line: expr.line, column: expr.column)
        case .tail(let base):
            return Expr(.tail(base: try rewrite(base)), line: expr.line, column: expr.column)
        case .arrayUpdate(let base, let index, let value):
            return Expr(.arrayUpdate(
                base: try rewrite(base), index: try rewrite(index),
                value: try rewrite(value)), line: expr.line, column: expr.column)
        case .setInsert(let base, let element):
            return Expr(.setInsert(
                base: try rewrite(base), element: try rewrite(element)),
                line: expr.line, column: expr.column)
        case .setRemove(let base, let element):
            return Expr(.setRemove(
                base: try rewrite(base), element: try rewrite(element)),
                line: expr.line, column: expr.column)
        case .conditional(let condition, let thenExpr, let elseExpr):
            return Expr(.conditional(
                condition: try rewrite(condition),
                then: try rewrite(thenExpr),
                else: try rewrite(elseExpr)), line: expr.line, column: expr.column)
        case .functionCall(let name, let arguments):
            if let type = spellings[name] {
                throw TLAError.semantic(
                    line: expr.line, column: expr.column > 0 ? expr.column : nil,
                    message: "a '\(type)' value is held as "
                        + "state and read field by field; it "
                        + "cannot be passed, returned, or "
                        + "stored in a collection")
            }
            var rewritten: [CallArgument] = []
            for argument in arguments {
                rewritten.append(CallArgument(
                    label: argument.label,
                    value: try rewrite(argument.value)))
            }
            return Expr(.functionCall(
                name: name, arguments: rewritten), line: expr.line, column: expr.column)
        case .enumCase(let typeName, let caseName, let arguments):
            var rewritten: [CallArgument] = []
            for argument in arguments {
                rewritten.append(CallArgument(
                    label: argument.label,
                    value: try rewrite(argument.value)))
            }
            return Expr(.enumCase(
                typeName: typeName, caseName: caseName,
                arguments: rewritten), line: expr.line, column: expr.column)
        case .enumPayload(let base, let caseName, let index):
            return Expr(.enumPayload(
                base: try rewrite(base), caseName: caseName,
                index: index), line: expr.line, column: expr.column)
        case .enumCaseMatch(let subject, let typeName, let caseName):
            return Expr(.enumCaseMatch(
                subject: try rewrite(subject), typeName: typeName,
                caseName: caseName), line: expr.line, column: expr.column)
        case .quantified, .setBuilder, .functionConstructor,
             .functionSet, .recordSet, .except, .tlaIndex,
             .choose, .letIn, .prime, .unchanged, .always,
             .eventually, .leadsTo, .actionBox, .actionDiamond,
             .fairness, .trap, .lambda, .enabled, .label,
             .subexpression, .subexpressionApply, .actionCompose:
            return expr
        }
    }

    /// The assignments a whole-value assignment expands to:
    /// one per leaf field, in declaration order. A `let`
    /// field changes here, as replacing the whole value
    /// replaces it in Swift.
    func wholeAssignments(
        name: String, state: (type: String, isMutable: Bool),
        value: Expr, line: Int
    ) throws(TLAError) -> [Stmt] {
        guard state.isMutable else {
            throw TLAError.semantic(
                line: line,
                message: "cannot assign to '\(name)'; it is a "
                    + "'let' constant")
        }
        guard let whole = try wholeLeaves(value) else {
            throw TLAError.semantic(
                line: line,
                message: "'\(name)' is a '\(state.type)' "
                    + "value; assign a constructed value, as "
                    + "'\(name) = \(state.type)()', a copy of "
                    + "another '\(state.type)' property, or "
                    + "assign its fields")
        }
        guard whole.type == state.type else {
            throw TLAError.semantic(
                line: line,
                message: "'\(name)' is a '\(state.type)' "
                    + "value, not a '\(whole.type)'")
        }
        return whole.leaves.map {
            Stmt(
                .assign(name: name + $0.suffix, value: $0.expr),
                line: line)
        }
    }

    func rewriteBody(_ statements: [Stmt]) throws(TLAError) -> [Stmt] {
        var result: [Stmt] = []
        for statement in statements {
            switch statement.kind {
            case .assign(let name, let value):
                if name.contains(".") {
                    // A field assignment spelled as one
                    // dotted name (the DSL's unknown-field
                    // handle); the source frontend encodes it
                    // as assignIndex instead.
                    let path = name.split(separator: ".").map(String.init)
                    switch try resolvePath(path, line: statement.line) {
                    case .leaf(let flatName, let isMutable, let remaining)
                        where remaining.isEmpty:
                        guard isMutable else {
                            throw TLAError.semantic(
                                line: statement.line,
                                message: "cannot assign to "
                                    + "'\(name)'; the field is a "
                                    + "'let', so assign the whole "
                                    + "value or declare the field "
                                    + "'var'")
                        }
                        result.append(Stmt(
                            .assign(
                                name: flatName,
                                value: try rewrite(value)),
                            line: statement.line))
                    case .leaf:
                        throw TLAError.semantic(
                            line: statement.line,
                            message: "cannot assign to '\(name)'; "
                                + "it is a member of a field "
                                + "value, not a field")
                    case .node(let type, _):
                        throw TLAError.semantic(
                            line: statement.line,
                            message: "'\(name)' is a '\(type)' "
                                + "value; assign its fields")
                    }
                } else if let state = structStates[name] {
                    result += try wholeAssignments(
                        name: name, state: state, value: value,
                        line: statement.line)
                } else {
                    result.append(Stmt(
                        .assign(name: name, value: try rewrite(value)),
                        line: statement.line))
                }
            case .assignIndex(let name, let key, let value):
                if name.contains("."),
                   structStates[String(
                       name.split(separator: ".").first ?? "")] == nil {
                    // A tuple element assignment
                    // (`pair.count = ...`): the root is not a
                    // nested-struct state property, so the
                    // dotted form passes to analysis, which
                    // reads it against the tuple type (and
                    // diagnoses an undeclared root).
                    result.append(Stmt(
                        .assignIndex(
                            name: name, key: try rewrite(key),
                            value: try rewrite(value)),
                        line: statement.line))
                } else if name.contains(".") || structStates[name] != nil {
                    // A field assignment, encoded by the
                    // parser as the field path plus the last
                    // component as a string key, or a
                    // subscript assignment on a collection
                    // field, encoded as the field path plus
                    // the subscript key. The path's shape
                    // decides: a path resolving to a leaf
                    // field is the plain assignment, a path
                    // resolving to a collection leaf with a
                    // further key is the subscript one.
                    let path = name.split(separator: ".").map(String.init)
                    var plainPath: [String]?
                    if case .literal(.string(let last)) = key.kind,
                       path.last == last,
                       let resolved = try? resolvePath(
                           path, line: statement.line),
                       case .leaf(_, _, let remaining) = resolved,
                       remaining.isEmpty {
                        plainPath = path
                    }
                    if let plainPath,
                       case .leaf(let flatName, let isMutable, _)
                           = try resolvePath(
                               plainPath, line: statement.line) {
                        guard isMutable else {
                            throw TLAError.semantic(
                                line: statement.line,
                                message: "cannot assign to "
                                    + "'\(plainPath.joined(separator: "."))'; "
                                    + "the field is a 'let', so "
                                    + "assign the whole value or "
                                    + "declare the field 'var'")
                        }
                        result.append(Stmt(
                            .assign(
                                name: flatName,
                                value: try rewrite(value)),
                            line: statement.line))
                    } else {
                        // The subscript form: the path names
                        // the collection field.
                        switch try resolvePath(
                            path, line: statement.line) {
                        case .leaf(let flatName, let isMutable, let remaining)
                            where remaining.isEmpty:
                            guard isMutable else {
                                throw TLAError.semantic(
                                    line: statement.line,
                                    message: "cannot assign into "
                                        + "'\(name)'; the field "
                                        + "is a 'let'")
                            }
                            result.append(Stmt(
                                .assignIndex(
                                    name: flatName,
                                    key: try rewrite(key),
                                    value: try rewrite(value)),
                                line: statement.line))
                        case .leaf:
                            throw TLAError.semantic(
                                line: statement.line,
                                message: "cannot assign to "
                                    + "'\(name)'; it is a member "
                                    + "of a field value, not a "
                                    + "field")
                        case .node(let type, _):
                            throw TLAError.semantic(
                                line: statement.line,
                                message: "'\(name)' is a "
                                    + "'\(type)' value; assign "
                                    + "its fields, as "
                                    + "'\(name)."
                                    + "\(types[type]?.fields.first?.name ?? "field")"
                                    + " = ...'")
                        }
                    }
                } else {
                    result.append(Stmt(
                        .assignIndex(
                            name: name, key: try rewrite(key),
                            value: try rewrite(value)),
                        line: statement.line))
                }
            case .ifElse(let condition, let thenBody, let elseBody):
                result.append(Stmt(.ifElse(
                    condition: try rewrite(condition),
                    thenBody: try rewriteBody(thenBody),
                    elseBody: try rewriteBody(elseBody)),
                    line: statement.line))
            case .guardElse(let conditions, let elseBody):
                result.append(Stmt(.guardElse(
                    conditions: try rewriteAll(conditions),
                    elseBody: try rewriteBody(elseBody)),
                    line: statement.line))
            case .ifLet(let name, let value, let thenBody, let elseBody):
                result.append(Stmt(.ifLet(
                    name: name, value: try rewrite(value),
                    thenBody: try rewriteBody(thenBody),
                    elseBody: try rewriteBody(elseBody)),
                    line: statement.line))
            case .guardLet(let name, let value, let elseBody):
                result.append(Stmt(.guardLet(
                    name: name, value: try rewrite(value),
                    elseBody: try rewriteBody(elseBody)),
                    line: statement.line))
            case .switchStmt(let subject, let cases):
                var rewrittenCases: [SwitchCase] = []
                for switchCase in cases {
                    var patterns: [SwitchPattern]?
                    if let given = switchCase.patterns {
                        patterns = []
                        for pattern in given {
                            patterns?.append(SwitchPattern(
                                expr: try rewrite(pattern.expr),
                                bindings: pattern.bindings))
                        }
                    }
                    rewrittenCases.append(SwitchCase(
                        patterns: patterns,
                        body: try rewriteBody(switchCase.body),
                        line: switchCase.line))
                }
                result.append(Stmt(.switchStmt(
                    subject: try rewrite(subject),
                    cases: rewrittenCases), line: statement.line,
                    label: statement.label))
            case .localDecl(let name, let annotation, let value, let isMutable):
                try rejectStructAnnotation(
                    annotation, line: statement.line,
                    where: "a local binding")
                result.append(Stmt(.localDecl(
                    name: name, annotation: annotation,
                    value: try rewrite(value), isMutable: isMutable),
                    line: statement.line))
            case .forIn(let name, let iterable, let body):
                let rewritten: ForIterable
                switch iterable {
                case .expression(let expression):
                    rewritten = .expression(try rewrite(expression))
                case .range(let lower, let upper, let inclusive):
                    rewritten = .range(
                        lower: try rewrite(lower),
                        upper: try rewrite(upper),
                        inclusive: inclusive)
                }
                result.append(Stmt(.forIn(
                    name: name, iterable: rewritten,
                    body: try rewriteBody(body)), line: statement.line,
                    label: statement.label))
            case .whileLoop(let clauses, let body, let repeatFirst):
                let rewrittenClauses = try clauses.map {
                    (clause) throws(TLAError) -> ConditionClause in
                    switch clause {
                    case .expression(let condition):
                        return .expression(try rewrite(condition))
                    case .binding(let name, let value, let clauseLine):
                        return .binding(
                            name: name, value: try rewrite(value),
                            line: clauseLine)
                    }
                }
                result.append(Stmt(.whileLoop(
                    clauses: rewrittenClauses,
                    body: try rewriteBody(body),
                    repeatFirst: repeatFirst), line: statement.line,
                    label: statement.label))
            case .returnVoid, .breakJump, .continueJump:
                result.append(statement)
            case .returnValue(let value):
                result.append(Stmt(
                    .returnValue(try rewrite(value)),
                    line: statement.line))
            case .expression(let value):
                result.append(Stmt(
                    .expression(try rewrite(value)),
                    line: statement.line))
            }
        }
        return result
    }

    var expanded = model
    expanded.structs = []

    // Expand the struct-typed properties in place, one flat
    // variable or constant per leaf field. A `let` field of
    // a `var` value is still a variable (assigning the
    // whole value replaces it); only a direct field
    // assignment is refused, above.
    var variables: [VariableDecl] = []
    for variable in model.variables {
        guard let state = structStates[variable.name] else {
            variables.append(VariableDecl(
                name: variable.name, annotation: variable.annotation,
                initial: try rewrite(variable.initial),
                line: variable.line, tags: variable.tags))
            continue
        }
        let constructed = constructor(variable.initial)!
        for leaf in try leaves(
            of: state.type, arguments: constructed.arguments,
            wholeMutable: true, line: variable.line, stack: []) {
            variables.append(VariableDecl(
                name: variable.name + leaf.suffix,
                annotation: leaf.annotation,
                initial: try rewrite(leaf.initial),
                line: variable.line, tags: variable.tags))
        }
    }
    expanded.variables = variables

    var constants: [ConstantDecl] = []
    for constant in model.constants {
        guard let state = structStates[constant.name] else {
            constants.append(ConstantDecl(
                name: constant.name, annotation: constant.annotation,
                value: try rewrite(constant.value),
                line: constant.line, tags: constant.tags))
            continue
        }
        let constructed = constructor(constant.value)!
        for leaf in try leaves(
            of: state.type, arguments: constructed.arguments,
            wholeMutable: false, line: constant.line, stack: []) {
            constants.append(ConstantDecl(
                name: constant.name + leaf.suffix,
                annotation: leaf.annotation,
                value: try rewrite(leaf.initial),
                line: constant.line, tags: constant.tags))
        }
    }
    expanded.constants = constants

    var computedDecls: [ComputedDecl] = []
    for computed in model.computed {
        try rejectStructAnnotation(
            computed.annotation, line: computed.line,
            where: "a computed property")
        computedDecls.append(ComputedDecl(
            name: computed.name, annotation: computed.annotation,
            body: try rewriteBody(computed.body),
            line: computed.line, tags: computed.tags))
    }
    expanded.computed = computedDecls
    var functionDecls: [FunctionDecl] = []
    for function in model.functions {
        for parameter in function.parameters {
            try rejectStructAnnotation(
                parameter.annotation, line: parameter.line,
                where: "a parameter")
        }
        try rejectStructAnnotation(
            function.returnAnnotation, line: function.line,
            where: "a return value")
        var tags = function.tags
        for index in tags.indices {
            if let expression = tags[index].expression {
                tags[index].expression = try rewrite(expression)
            }
        }
        functionDecls.append(FunctionDecl(
            name: function.name, parameters: function.parameters,
            returnAnnotation: function.returnAnnotation,
            isMutating: function.isMutating,
            inStruct: function.inStruct,
            body: try rewriteBody(function.body),
            line: function.line, tags: tags))
    }
    expanded.functions = functionDecls
    return expanded
}
