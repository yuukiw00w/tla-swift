struct Parser {
    private let tokens: [Token]
    private var index = 0

    init(tokens: [Token]) {
        self.tokens = tokens
    }

    var current: Token {
        tokens[min(index, tokens.count - 1)]
    }

    private func peek(_ offset: Int) -> Token {
        tokens[min(index + offset, tokens.count - 1)]
    }

    private mutating func advance() -> Token {
        defer { index += 1 }
        return current
    }

    private func isSymbol(_ symbol: String, at offset: Int = 0) -> Bool {
        peek(offset).kind == .symbol(symbol)
    }

    private func isKeyword(_ keyword: String, at offset: Int = 0) -> Bool {
        peek(offset).kind == .identifier(keyword)
    }

    private mutating func expectSymbol(_ symbol: String) throws(TLAError) {
        guard isSymbol(symbol) else {
            throw TLAError.parse(
                line: current.line, column: current.column,
                message: "expected '\(symbol)', found \(current.description)"
            )
        }
        index += 1
    }

    private mutating func expectIdentifier(what: String) throws(TLAError) -> (name: String, line: Int) {
        guard case .identifier(let name) = current.kind else {
            throw TLAError.parse(
                line: current.line, column: current.column,
                message: "expected \(what), found \(current.description)"
            )
        }
        let line = current.line
        index += 1
        return (name, line)
    }

    /// Doc-comment tags above a declaration. A tag must sit in a doc
    /// comment immediately above the declaration it annotates, as a
    /// tla-ts JSDoc tag sits above the exported function. Prose doc
    /// comments are discarded; an unknown `@tag` is an error, so a
    /// typo cannot silently become prose.
    private mutating func parseDocTags() throws(TLAError) -> (tags: [DeclTag], lastDocLine: Int?) {
        var tags: [DeclTag] = []
        var lastDocLine: Int?
        while case .docComment(let text) = current.kind {
            let token = advance()
            if let lastDocLine, token.line != lastDocLine + 1 {
                if let tag = tags.first {
                    throw TLAError.semantic(
                        line: tag.line,
                        message: "tag '@\(tag.name)' must be in a doc comment "
                            + "immediately above the declaration it annotates"
                    )
                }
                tags = []
            }
            tags.append(contentsOf: try Self.tags(inDocComment: text, startingLine: token.line))
            lastDocLine = token.endLine
        }
        return (tags, lastDocLine)
    }

    private func checkTagAdjacency(
        tags: [DeclTag], lastDocLine: Int?, declarationLine: Int
    ) throws(TLAError) {
        guard let tag = tags.first, let lastDocLine else { return }
        guard declarationLine == lastDocLine + 1 else {
            throw TLAError.semantic(
                line: tag.line,
                message: "tag '@\(tag.name)' must be in a doc comment "
                    + "immediately above the declaration it annotates"
            )
        }
    }

    private static let supportedTags: Set<String> = [
        "eventually", "alwaysEventually", "eventuallyAlways", "leadsTo",
        "fair", "strongFair", "constraint", "always", "actionConstraint",
        "view", "symmetric", "refines", "variant", "via", "invariant",
        "bounded",
    ]

    /// tla-ts tags this slice does not implement yet; naming them
    /// gives a precise error instead of "unknown".
    private static let unsupportedTags: Set<String> = []

    private static func tags(
        inDocComment text: String, startingLine: Int
    ) throws(TLAError) -> [DeclTag] {
        var tags: [DeclTag] = []
        for (offset, rawLine) in text.split(separator: "\n", omittingEmptySubsequences: false).enumerated() {
            var line = rawLine
            // Block doc comments prefix continuation lines with `*`.
            let trimmed = line.drop(while: { $0 == " " || $0 == "\t" })
            if trimmed.first == "*" {
                line = trimmed.dropFirst()
            }
            let characters = Array(line)
            var index = 0
            while index < characters.count {
                let isTagStart = characters[index] == "@"
                    && (index == 0 || characters[index - 1] == " " || characters[index - 1] == "\t")
                    && index + 1 < characters.count
                    && characters[index + 1].isLetter
                guard isTagStart else {
                    index += 1
                    continue
                }
                var end = index + 1
                while end < characters.count,
                      characters[end].isLetter || characters[end].isNumber {
                    end += 1
                }
                let name = String(characters[(index + 1)..<end])
                let argument = String(characters[end...])
                    .drop(while: { $0 == " " || $0 == "\t" })
                    .reversed().drop(while: { $0 == " " || $0 == "\t" }).reversed()
                let argumentText = String(argument)
                let tagLine = startingLine + offset
                if unsupportedTags.contains(name) {
                    throw TLAError.semantic(
                        line: tagLine,
                        message: "tag '@\(name)' is not supported yet"
                    )
                }
                guard supportedTags.contains(name) else {
                    throw TLAError.semantic(
                        line: tagLine,
                        message: "unknown tag '@\(name)'; supported tags are "
                            + "@eventually, @alwaysEventually, @eventuallyAlways, "
                            + "@leadsTo, @fair, @strongFair, @constraint, "
                            + "@always, @actionConstraint, @view, "
                            + "@symmetric, @refines, @variant, @via, "
                            + "@invariant, and @bounded"
                    )
                }
                if name == "refines" {
                    // `@refines ./AbstractBank.tla [Spec]`, as in
                    // tla-ts: the abstract file, and optionally the
                    // specification operator to refine against.
                    let parts = argumentText.split(separator: " ")
                    guard parts.count == 1 || parts.count == 2 else {
                        throw TLAError.semantic(
                            line: tagLine,
                            message: "@refines must name an abstract .tla "
                                + "or .swift file, optionally followed by "
                                + "a specification name, e.g. "
                                + "'/// @refines ./AbstractBank.tla' or "
                                + "'/// @refines ./AbstractBank.tla Spec'"
                        )
                    }
                    tags.append(DeclTag(
                        name: name, argument: argumentText, line: tagLine))
                } else if name == "leadsTo" {
                    let parts = argumentText.split(separator: " ")
                    guard parts.count == 1 else {
                        throw TLAError.semantic(
                            line: tagLine,
                            message: "@leadsTo must name exactly one function, "
                                + "e.g. '/// @leadsTo isDone'"
                        )
                    }
                    tags.append(DeclTag(name: name, argument: String(parts[0]), line: tagLine))
                } else if name == "variant" || name == "via" {
                    // `@variant a + b` / `@via a == 0`: a
                    // ranking or intermediate-predicate
                    // expression for temporal proof, the rest
                    // of the line, parsed and type-checked in
                    // analysis. `@via` may repeat, in chain
                    // order.
                    guard !argumentText.isEmpty else {
                        throw TLAError.semantic(
                            line: tagLine,
                            message: "@\(name) must give an "
                                + "expression, e.g. "
                                + "'/// @\(name) "
                                + (name == "via"
                                    ? "a == 0' above a "
                                    : "a + b' above a ")
                                + "temporal predicate"
                        )
                    }
                    tags.append(DeclTag(
                        name: name, argument: argumentText, line: tagLine))
                } else if name == "bounded" {
                    // `@bounded amount 1...2` /
                    // `@bounded amount [1, 3]`: a parameter
                    // name and its explicit finite domain, the
                    // rest of the line, parsed and
                    // type-checked in analysis. Repeatable,
                    // once per parameter.
                    guard !argumentText.isEmpty else {
                        throw TLAError.semantic(
                            line: tagLine,
                            message: "@bounded must name a parameter "
                                + "and its domain, e.g. "
                                + "'/// @bounded amount 1...2' or "
                                + "'/// @bounded amount [1, 3]' above "
                                + "an action"
                        )
                    }
                    tags.append(DeclTag(
                        name: name, argument: argumentText, line: tagLine))
                } else {
                    guard argumentText.isEmpty else {
                        throw TLAError.semantic(
                            line: tagLine,
                            message: "tag '@\(name)' takes no argument"
                        )
                    }
                    tags.append(DeclTag(name: name, argument: nil, line: tagLine))
                }
                index = characters.count
            }
        }
        return tags
    }

    mutating func parseModel() throws(TLAError) -> Model {
        var model = Model()
        while current.kind != .endOfFile {
            if isSymbol(";") {
                index += 1
                continue
            }
            let (tags, lastDocLine) = try parseDocTags()
            if current.kind == .endOfFile {
                if let tag = tags.first {
                    throw TLAError.semantic(
                        line: tag.line,
                        message: "tag '@\(tag.name)' must be in a doc comment "
                            + "immediately above the declaration it annotates"
                    )
                }
                break
            }
            try checkTagAdjacency(
                tags: tags, lastDocLine: lastDocLine, declarationLine: current.line
            )
            let attributes = try parseAttributes()
            if isKeyword("import") {
                if let tag = tags.first {
                    throw TLAError.semantic(
                        line: tag.line,
                        message: "tag '@\(tag.name)' cannot annotate "
                            + "an import"
                    )
                }
                try parseImport(attributes: attributes)
                continue
            }
            for attribute in attributes
            where Self.importAttributes.contains(attribute)
                && !Self.inertAttributes.contains(attribute) {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "attribute '@\(attribute)' only "
                        + "annotates an import"
                )
            }
            let modifiers = try parseModifiers()
            if modifiers.isStatic {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "'static' declarations are not supported; "
                        + "declare state and actions at top level or in one struct"
                )
            }
            if isKeyword("struct") {
                if let tag = tags.first {
                    throw TLAError.semantic(
                        line: tag.line,
                        message: "tag '@\(tag.name)' cannot annotate a struct; "
                            + "put it above the action or predicate inside"
                    )
                }
                if modifiers.isMutating {
                    throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "'mutating' does not apply to a struct")
                }
                guard model.structName == nil else {
                    throw TLAError.parse(
                        line: current.line, column: current.column,
                        message: "only one top-level struct is supported; "
                            + "several structs (several model objects) are not supported yet"
                    )
                }
                guard model.variables.isEmpty, model.constants.isEmpty,
                      model.functions.isEmpty, model.computed.isEmpty else {
                    throw TLAError.parse(
                        line: current.line, column: current.column,
                        message: "a struct model cannot be mixed with top-level state, "
                            + "constants, or functions; put them in the struct "
                            + "(enum declarations may stay at top level)"
                    )
                }
                try parseStruct(into: &model)
            } else if isKeyword("enum") {
                if modifiers.isMutating {
                    throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "'mutating' does not apply to an enum")
                }
                var enumDecl = try parseEnum()
                enumDecl.tags = tags
                model.enums.append(enumDecl)
            } else if isKeyword("var") || isKeyword("let") || isKeyword("func") {
                if modifiers.isMutating {
                    throw TLAError.parse(
                        line: current.line, column: current.column,
                        message: "'mutating' is only for methods in a struct model"
                    )
                }
                guard model.structName == nil else {
                    throw TLAError.parse(
                        line: current.line, column: current.column,
                        message: "a struct model cannot be mixed with top-level state, "
                            + "constants, or functions; put them in the struct "
                            + "(enum declarations may stay at top level)"
                    )
                }
                if isKeyword("var") {
                    switch try parseVarDecl() {
                    case .stored(var variable):
                        variable.tags = tags
                        model.variables.append(variable)
                    case .computed(var computed):
                        computed.tags = tags
                        model.computed.append(computed)
                    }
                } else if isKeyword("let") {
                    var constant = try parseConstant()
                    constant.tags = tags
                    model.constants.append(constant)
                } else {
                    var function = try parseFunction(inStruct: false, isMutating: false)
                    function.tags = tags
                    model.functions.append(function)
                }
            } else {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "expected 'import', 'enum', 'var', 'let', 'func', or 'struct' at top level, "
                        + "found \(current.description). Only top-level enums, state, constants, "
                        + "computed properties, actions, invariants, helpers, and one struct "
                        + "model are supported yet."
                )
            }
        }
        return model
    }

    /// Access control and `final` are accepted and ignored (they do not
    /// change the model -- a model is one module, so `private` does
    /// not hide a declaration from another file of the same model);
    /// `mutating` and `static` are recorded because they do.
    /// `private(set)` and friends are access control with a setter
    /// restriction, likewise inert here. Modifiers that would
    /// change meaning (`lazy` defers initialization, `weak` /
    /// `unowned` are reference semantics, `indirect` makes a
    /// recursive -- infinite -- domain) are diagnosed, never
    /// silently dropped.
    private mutating func parseModifiers() throws(TLAError) -> (isMutating: Bool, isStatic: Bool) {
        var isMutating = false
        var isStatic = false
        while case .identifier(let word) = current.kind {
            switch word {
            case "public", "private", "internal", "fileprivate",
                 "open", "package", "final":
                index += 1
                // `private(set)`: the setter restriction.
                if isSymbol("("), isKeyword("set", at: 1),
                   isSymbol(")", at: 2) {
                    index += 3
                }
            case "nonisolated":
                index += 1
                // `nonisolated(unsafe)`.
                if isSymbol("(") {
                    try skipBalancedParentheses()
                }
            case "mutating":
                isMutating = true
                index += 1
            case "static", "class":
                isStatic = true
                index += 1
            case "lazy", "weak", "unowned", "indirect",
                 "override", "required", "convenience":
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "'\(word)' is not supported: it would "
                        + "change the model's meaning, so spell the "
                        + "declaration without it"
                )
            default:
                return (isMutating, isStatic)
            }
        }
        return (isMutating, isStatic)
    }

    /// Attributes that do not change the model, accepted and
    /// ignored so a model file can carry the annotations real
    /// app code carries. Anything else -- a property wrapper
    /// (`@State`), a macro attribute (`@Model`), an unknown
    /// attribute -- is diagnosed: dropping it silently could
    /// change what the declaration means.
    private static let inertAttributes: Set<String> = [
        "available", "MainActor", "discardableResult", "objc",
        "nonobjc", "frozen", "inlinable", "usableFromInline",
        "Sendable", "preconcurrency",
    ]

    /// Attributes that only annotate an `import`.
    private static let importAttributes: Set<String> = [
        "_exported", "_implementationOnly", "testable",
        "preconcurrency",
    ]

    /// Parses a run of `@name` / `@name(...)` attributes.
    /// Returns their names; the caller decides whether an
    /// import-only attribute is in place.
    private mutating func parseAttributes() throws(TLAError) -> [String] {
        var names: [String] = []
        while isSymbol("@") {
            let line = advance().line
            let (name, _) = try expectIdentifier(
                what: "an attribute name after '@'")
            var argumentWords: [String] = []
            if isSymbol("(") {
                var depth = 0
                while current.kind != .endOfFile {
                    if isSymbol("(") { depth += 1 }
                    if isSymbol(")") {
                        depth -= 1
                        index += 1
                        if depth == 0 { break }
                        continue
                    }
                    if case .identifier(let word) = current.kind {
                        argumentWords.append(word)
                    }
                    index += 1
                }
                guard depth == 0 else {
                    throw TLAError.parse(
                        line: line,
                        message: "unterminated '@\(name)(...)' attribute")
                }
            }
            if name == "available",
               argumentWords.contains("unavailable") {
                throw TLAError.parse(
                    line: line,
                    message: "'@available(..., unavailable)' is not "
                        + "supported: the declaration would not exist "
                        + "for the model, so remove it or the attribute"
                )
            }
            guard Self.inertAttributes.contains(name)
                || Self.importAttributes.contains(name) else {
                throw TLAError.parse(
                    line: line,
                    message: "attribute '@\(name)' is not supported: "
                        + "only attributes that do not change the "
                        + "model are accepted (@available, @MainActor, "
                        + "@discardableResult, @frozen, ...); a "
                        + "property wrapper or macro attribute changes "
                        + "meaning, so spell the model without it"
                )
            }
            names.append(name)
        }
        return names
    }

    /// System modules a model file may import. The model
    /// subset needs nothing from any of them, so the import
    /// is accepted and ignored; a name the model uses from
    /// such a module still fails as an unknown name, which
    /// is the honest error. Any other module is an error:
    /// tla-swift does not load modules, and silently
    /// dropping the import would turn every name from it
    /// into a misleading unknown-name error. Pass the
    /// model's own files together instead.
    private static let knownModules: Set<String> = [
        "Foundation", "FoundationNetworking", "FoundationXML",
        "SwiftUI", "UIKit", "AppKit", "WatchKit", "Observation",
        "Combine", "Dispatch", "XCTest", "Testing", "SwiftData",
        "CoreData", "OSLog", "os", "Glibc", "Darwin", "Swift",
        "_Concurrency", "TLASwift", "TLASwiftMacros", "CryptoKit",
        "Security", "Network", "AVFoundation", "CoreLocation",
        "MapKit", "WidgetKit", "AppIntents", "Charts",
        "RealityKit", "SceneKit", "SpriteKit", "Metal",
        "MetalKit", "CoreGraphics", "QuartzCore",
        "UserNotifications", "BackgroundTasks", "StoreKit",
        "GameKit", "HealthKit", "CoreMotion", "Photos",
        "PhotosUI", "UniformTypeIdentifiers", "RegexBuilder",
        "Distributed", "Synchronization", "CoreImage",
        "CoreText", "CoreAnimation", "Accessibility",
        "AuthenticationServices", "CloudKit", "Contacts",
        "EventKit", "FileProvider", "Intents", "LinkPresentation",
        "LocalAuthentication", "MessageUI", "MultipeerConnectivity",
        "NaturalLanguage", "PassKit", "PDFKit", "PencilKit",
        "QuickLook", "SafariServices", "SensorKit", "ShazamKit",
        "SoundAnalysis", "Speech", "Symbols", "Vision",
        "VisionKit", "WeatherKit", "WebKit", "simd",
        "Accelerate", "ARKit", "AudioToolbox", "CoreBluetooth",
        "CoreHaptics", "CoreML", "CoreNFC", "CoreSpotlight",
        "CreateML", "DeviceCheck", "GameController", "IOKit",
        "IOSurface", "Kernel", "ManagedSettings", "MediaPlayer",
        "MetricKit", "ModelIO", "PushKit", "ReplayKit",
        "ScreenCaptureKit", "Social", "Spatial", "StoreKit",
        "SystemConfiguration", "ThreadNetwork", "TVUIKit",
        "VideoToolbox", "Virtualization", "WatchConnectivity",
    ]

    /// `import Foundation`, `import struct Foundation.Date`,
    /// `@_exported import Dispatch`: accepted and ignored for
    /// a known module, diagnosed for any other.
    private mutating func parseImport(
        attributes: [String]
    ) throws(TLAError) {
        let line = advance().line // import
        for attribute in attributes
        where !Self.importAttributes.contains(attribute) {
            throw TLAError.parse(
                line: line,
                message: "attribute '@\(attribute)' cannot annotate "
                    + "an import"
            )
        }
        // A declaration-kind import: `import struct Foundation.Date`.
        if case .identifier(let kind) = current.kind,
           ["struct", "class", "enum", "protocol", "typealias",
            "func", "var", "let"].contains(kind),
           case .identifier = peek(1).kind {
            index += 1
        }
        var parts: [String] = []
        while true {
            let (part, _) = try expectIdentifier(
                what: "a module name after 'import'")
            parts.append(part)
            if isSymbol(".") { index += 1 } else { break }
        }
        let module = parts[0]
        guard Self.knownModules.contains(module) else {
            throw TLAError.missingModule(
                name: module, line: line,
                message: "unknown module '\(module)' in import: "
                    + "tla-swift does not load modules, so pass the "
                    + "model's files together (tla Model.swift "
                    + "Types.swift) or remove the import. Imports "
                    + "of known system modules (Foundation, SwiftUI, "
                    + "...) are accepted and ignored"
            )
        }
    }

    /// One struct model desugars to the same declarations as the
    /// top-level spelling: stored properties are state, `mutating`
    /// methods are actions, computed properties are derived operators,
    /// `-> Bool` methods are invariants, other returning methods are
    /// pure helpers.
    private mutating func parseStruct(into model: inout Model) throws(TLAError) {
        model.structLine = advance().line // struct
        let (name, _) = try expectIdentifier(what: "a struct name")
        model.structName = name
        if isSymbol(":") {
            // Protocol conformances do not change the model.
            index += 1
            while true {
                _ = try expectIdentifier(what: "a protocol name")
                if isSymbol(",") { index += 1 } else { break }
            }
        }
        try expectSymbol("{")
        while !isSymbol("}"), current.kind != .endOfFile {
            if isSymbol(";") {
                index += 1
                continue
            }
            let (tags, lastDocLine) = try parseDocTags()
            try checkTagAdjacency(
                tags: tags, lastDocLine: lastDocLine, declarationLine: current.line
            )
            _ = try parseAttributes()
            let modifiers = try parseModifiers()
            if modifiers.isStatic {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "'static' members are not supported in a struct model"
                )
            }
            if isKeyword("struct") {
                if modifiers.isMutating {
                    throw TLAError.parse(
                        line: current.line, column: current.column,
                        message: "'mutating' does not apply to a struct")
                }
                var structDecl = try parseNestedStruct(parentChain: [name])
                structDecl.tags = tags
                model.structs.append(structDecl)
                continue
            }
            if isKeyword("enum") {
                if modifiers.isMutating {
                    throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "'mutating' does not apply to an enum")
                }
                var enumDecl = try parseEnum()
                enumDecl.tags = tags
                enumDecl.parentName = name
                model.enums.append(enumDecl)
                continue
            }
            if isKeyword("init") {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "'init' is not supported in a struct model; "
                        + "stored property initial values are the model's Init"
                )
            }
            if isKeyword("var") {
                if modifiers.isMutating {
                    throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "'mutating' does not apply to a property")
                }
                switch try parseVarDecl() {
                case .stored(var variable):
                    variable.tags = tags
                    model.variables.append(variable)
                case .computed(var computed):
                    computed.tags = tags
                    model.computed.append(computed)
                }
            } else if isKeyword("let") {
                if modifiers.isMutating {
                    throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "'mutating' does not apply to a property")
                }
                var constant = try parseConstant()
                constant.tags = tags
                model.constants.append(constant)
            } else if isKeyword("func") {
                var function = try parseFunction(
                    inStruct: true, isMutating: modifiers.isMutating
                )
                function.tags = tags
                model.functions.append(function)
            } else {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "expected a stored or computed property, a constant, "
                        + "or a method in struct '\(name)', found \(current.description)"
                )
            }
        }
        try expectSymbol("}")
    }

    /// A nested struct type: stored fields only, held as
    /// state through a stored property of this type.
    /// Analysis desugars that property to one flat state
    /// variable per field. A method or computed property
    /// inside is not state, so it is diagnosed rather than
    /// dropped; a nested enum belongs in the model struct,
    /// where its qualified spelling resolves.
    private mutating func parseNestedStruct(
        parentChain: [String]
    ) throws(TLAError) -> StructDecl {
        let line = advance().line // struct
        let (name, _) = try expectIdentifier(what: "a struct name")
        if isSymbol("<") {
            throw TLAError.parse(
                line: current.line, column: current.column,
                message: "a generic nested struct is not supported; "
                    + "'\(name)' must name concrete field types")
        }
        if isSymbol(":") {
            // Protocol conformances do not change the model.
            index += 1
            while true {
                _ = try expectIdentifier(what: "a protocol name")
                if isSymbol(",") { index += 1 } else { break }
            }
        }
        try expectSymbol("{")
        var decl = StructDecl(
            name: name, line: line,
            parentName: parentChain.joined(separator: "."))
        while !isSymbol("}"), current.kind != .endOfFile {
            if isSymbol(";") {
                index += 1
                continue
            }
            let (tags, lastDocLine) = try parseDocTags()
            try checkTagAdjacency(
                tags: tags, lastDocLine: lastDocLine,
                declarationLine: current.line)
            _ = try parseAttributes()
            let modifiers = try parseModifiers()
            if modifiers.isStatic {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "'static' members are not supported "
                        + "in a nested struct")
            }
            if isKeyword("struct") {
                if modifiers.isMutating {
                    throw TLAError.parse(
                        line: current.line, column: current.column,
                        message: "'mutating' does not apply to a struct")
                }
                var nested = try parseNestedStruct(
                    parentChain: parentChain + [name])
                nested.tags = tags
                decl.nested.append(nested)
                continue
            }
            if isKeyword("enum") {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "an enum inside nested struct "
                        + "'\(name)' is not supported; declare it "
                        + "in the model struct, where its qualified "
                        + "spelling resolves")
            }
            if isKeyword("func") || isKeyword("init") {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "a nested struct holds stored fields "
                        + "only; methods and initializers on "
                        + "'\(name)' are not part of the model, so "
                        + "declare the action or predicate in the "
                        + "model struct")
            }
            guard isKeyword("var") || isKeyword("let") else {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "expected a stored field or a nested "
                        + "struct in '\(name)', found "
                        + "\(current.description)")
            }
            if modifiers.isMutating {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "'mutating' does not apply to a property")
            }
            let isMutable = isKeyword("var")
            let fieldLine = advance().line // var / let
            let (fieldName, _) = try expectIdentifier(
                what: "a field name")
            let annotation = try parseAnnotation()
            if isSymbol("{") {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "computed property '\(fieldName)' "
                        + "inside nested struct '\(name)' is not "
                        + "supported; declare it in the model "
                        + "struct, reading the field")
            }
            var initial: Expr?
            if isSymbol("=") {
                index += 1
                initial = try parseExpression()
            }
            decl.fields.append(StructFieldDecl(
                name: fieldName, annotation: annotation,
                initial: initial, isMutable: isMutable,
                line: fieldLine, tags: tags))
        }
        try expectSymbol("}")
        return decl
    }

    private enum VarDecl {
        case stored(VariableDecl)
        case computed(ComputedDecl)
    }

    /// `var count = 0` (state) or `var total: Int { ... }` (computed).
    /// A computed property needs its type annotation: references to it
    /// are typed before its body is analysed.
    private mutating func parseVarDecl() throws(TLAError) -> VarDecl {
        let line = advance().line // var
        let (name, _) = try expectIdentifier(what: "a variable name")
        let annotation = try parseAnnotation()
        if isSymbol("{") {
            guard let annotation else {
                throw TLAError.parse(
                    line: line,
                    message: "computed property '\(name)' needs a type annotation, "
                        + "e.g. 'var \(name): Int { ... }'"
                )
            }
            index += 1
            if isKeyword("get") {
                index += 1
                try expectSymbol("{")
                let body = try parseStatements()
                try expectSymbol("}")
                try expectSymbol("}")
                return .computed(ComputedDecl(
                    name: name, annotation: annotation, body: body, line: line
                ))
            }
            let body = try parseStatements()
            try expectSymbol("}")
            return .computed(ComputedDecl(
                name: name, annotation: annotation, body: body, line: line
            ))
        }
        guard isSymbol("=") else {
            throw TLAError.parse(
                line: current.line, column: current.column,
                message: "state variable '\(name)' needs an initial value "
                    + "(it is the model's Init), found \(current.description)"
            )
        }
        index += 1
        let initial = try parseExpression()
        return .stored(VariableDecl(
            name: name, annotation: annotation, initial: initial, line: line
        ))
    }

    /// The annotation as written. Whether it names Int / Bool / String or
    /// a model enum is decided during analysis, so declarations may appear
    /// in any order.
    private mutating func parseAnnotation() throws(TLAError) -> TypeAnnotation? {
        guard isSymbol(":") else { return nil }
        index += 1
        return try parseType()
    }

    /// `Int`, `Account`, `Int?`, `[Account: Int]`, `[Int]`,
    /// `Set<Account>`, `Optional<Int>`, and tuple types
    /// `(count: Int, ready: Bool)` / `(Int, Bool)` (the
    /// labelled form is also a step predicate's `before`
    /// parameter). A single unlabelled field in parentheses
    /// is grouping, as in Swift.
    private mutating func parseType() throws(TLAError) -> TypeAnnotation {
        let base: TypeAnnotation
        if isSymbol("(") {
            index += 1
            var fields: [TupleField] = []
            while !isSymbol(")"), current.kind != .endOfFile {
                var label: String?
                let fieldLine = current.line
                if case .identifier(let candidate) = current.kind,
                   isSymbol(":", at: 1) {
                    label = candidate
                    index += 2
                }
                let annotation = try parseType()
                fields.append(TupleField(
                    label: label, annotation: annotation, line: fieldLine
                ))
                if isSymbol(",") {
                    index += 1
                } else {
                    break
                }
            }
            try expectSymbol(")")
            guard !fields.isEmpty else {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "an empty tuple type '()' is Void; "
                        + "a model value needs a type, e.g. "
                        + "'(count: Int, ready: Bool)'"
                )
            }
            if fields.count == 1, fields[0].label == nil {
                base = fields[0].annotation
            } else {
                base = .tuple(fields)
            }
        } else if isSymbol("[") {
            index += 1
            let first = try parseType()
            if isSymbol(":") {
                index += 1
                let value = try parseType()
                try expectSymbol("]")
                base = .dictionary(key: first, value: value)
            } else {
                try expectSymbol("]")
                base = .array(element: first)
            }
        } else {
            var (name, _) = try expectIdentifier(what: "a type name")
            // A nested enum's qualified spelling: `Job.Phase`.
            // Analysis resolves it against the enum's parent;
            // any other qualifier is an unknown type there.
            if isSymbol("."), case .identifier = peek(1).kind {
                index += 1
                let (member, _) = try expectIdentifier(what: "a type name after '.'")
                name = "\(name).\(member)"
            }
            if isSymbol("<"), ["Optional", "Array", "Set"].contains(name) {
                index += 1
                let wrapped = try parseType()
                try expectSymbol(">")
                switch name {
                case "Optional": base = .optional(wrapped)
                case "Array": base = .array(element: wrapped)
                default: base = .set(element: wrapped)
                }
            } else {
                base = .named(name)
            }
        }
        if isSymbol("?") {
            index += 1
            return .optional(base)
        }
        return base
    }

    /// `enum Account { case alice, bob }`, several `case` lines
    /// allowed. Associated values (`case deposit(amount: Int)`)
    /// are payloads; the domain is every case/payload
    /// combination over the payload types' bounds. An `Int`
    /// or `String` raw type (`enum E: String`) with raw
    /// values (`case a = "a"`) is a raw enum: the domain is
    /// still the cases, and analysis fills implicit raw
    /// values as Swift does. Any other raw type is recorded
    /// in `unsupported` so analysis rejects it as a semantic
    /// error. `CaseIterable` conformance is accepted and
    /// ignored: the domain is the cases either way.
    private mutating func parseEnum() throws(TLAError) -> EnumDecl {
        let line = advance().line // enum
        let (name, _) = try expectIdentifier(what: "an enum name")
        var unsupported: String?
        var rawType: String?
        if isSymbol(":") {
            index += 1
            while true {
                let (inherited, _) = try expectIdentifier(what: "an inherited type")
                if inherited == "Int" || inherited == "String" {
                    if rawType != nil, unsupported == nil {
                        unsupported = "enum '\(name)' declares two "
                            + "raw types; an enum has one raw type"
                    }
                    rawType = inherited
                } else if inherited != "CaseIterable", unsupported == nil {
                    unsupported = "enum '\(name)' has raw type '\(inherited)'; "
                        + "only Int and String raw values are supported"
                }
                if isSymbol(",") { index += 1 } else { break }
            }
        }
        try expectSymbol("{")
        var cases: [EnumCaseDecl] = []
        while !isSymbol("}"), current.kind != .endOfFile {
            if isSymbol(";") {
                index += 1
                continue
            }
            let (caseTags, _) = try parseDocTags()
            if let tag = caseTags.first {
                throw TLAError.semantic(
                    line: tag.line,
                    message: "tag '@\(tag.name)' cannot annotate an enum case; "
                        + "tags go above an action or a Bool predicate"
                )
            }
            _ = try parseAttributes()
            guard isKeyword("case") else {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "only 'case' declarations are supported in an enum, "
                        + "found \(current.description)"
                )
            }
            index += 1
            while true {
                let (caseName, caseLine) = try expectIdentifier(what: "a case name")
                var payloads: [EnumPayloadDecl] = []
                if isSymbol("(") {
                    index += 1
                    while !isSymbol(")"), current.kind != .endOfFile {
                        var label: String?
                        if case .identifier(let candidate) = current.kind,
                           isSymbol(":", at: 1) {
                            label = candidate
                            index += 2
                        }
                        payloads.append(EnumPayloadDecl(
                            label: label,
                            annotation: try parseType()))
                        if isSymbol(",") {
                            index += 1
                        } else {
                            break
                        }
                    }
                    try expectSymbol(")")
                }
                var rawValue: Value?
                if isSymbol("=") {
                    index += 1
                    let written = try parseUnary()
                    switch written.kind {
                    case .literal(let value):
                        rawValue = value
                    case .unary(.negate, let inner):
                        if case .literal(.int(let value)) = inner.kind {
                            rawValue = .int(-value)
                        }
                    default:
                        break
                    }
                    if rawValue == nil, unsupported == nil {
                        unsupported = "enum case '\(caseName)' has a raw "
                            + "value that is not an Int or String "
                            + "literal; only Int and String raw "
                            + "values are supported"
                    }
                    if rawType == nil, unsupported == nil {
                        unsupported = "enum case '\(caseName)' has a raw "
                            + "value but enum '\(name)' declares no "
                            + "raw type; write 'enum \(name): Int' "
                            + "or 'enum \(name): String'"
                    }
                }
                cases.append(EnumCaseDecl(
                    name: caseName, payloads: payloads, line: caseLine,
                    rawValue: rawValue))
                if isSymbol(",") { index += 1 } else { break }
            }
        }
        try expectSymbol("}")
        return EnumDecl(
            name: name, cases: cases, unsupported: unsupported,
            rawType: rawType, line: line)
    }

    private mutating func skipBalancedParentheses() throws(TLAError) {
        var depth = 0
        while current.kind != .endOfFile {
            if isSymbol("(") { depth += 1 }
            if isSymbol(")") {
                depth -= 1
                index += 1
                if depth == 0 { return }
                continue
            }
            index += 1
        }
        throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "unterminated '('")
    }

    private mutating func parseConstant() throws(TLAError) -> ConstantDecl {
        let line = advance().line // let
        let (name, _) = try expectIdentifier(what: "a constant name")
        let annotation = try parseAnnotation()
        try expectSymbol("=")
        let value = try parseExpression()
        return ConstantDecl(name: name, annotation: annotation, value: value, line: line)
    }

    private mutating func parseFunction(
        inStruct: Bool, isMutating: Bool
    ) throws(TLAError) -> FunctionDecl {
        let line = advance().line // func
        let (name, _) = try expectIdentifier(what: "a function name")
        try expectSymbol("(")
        let parameters = try parseParameters()
        try expectSymbol(")")
        var returnAnnotation: TypeAnnotation?
        if isSymbol("->") {
            index += 1
            returnAnnotation = try parseType()
        }
        try expectSymbol("{")
        let body = try parseStatements()
        try expectSymbol("}")
        return FunctionDecl(
            name: name,
            parameters: parameters,
            returnAnnotation: returnAnnotation,
            isMutating: isMutating,
            inStruct: inStruct,
            body: body,
            line: line
        )
    }

    /// `amount: Int`, `_ amount: Int`, and `by amount: Int`. The type
    /// annotation is required: a parameter's finite domain comes from its
    /// type. Default values are rejected for the same reason.
    private mutating func parseParameters() throws(TLAError) -> [ParameterDecl] {
        var parameters: [ParameterDecl] = []
        while !isSymbol(")"), current.kind != .endOfFile {
            let (first, line) = try expectIdentifier(what: "a parameter name")
            var label: String? = first == "_" ? nil : first
            var name = first
            if !isSymbol(":") {
                // Two names: external label (or `_`) then internal name.
                let (internalName, _) = try expectIdentifier(what: "a parameter name")
                name = internalName
                if first != "_" { label = first }
            } else if first == "_" {
                throw TLAError.parse(
                    line: line,
                    message: "'_' alone is not a parameter name; write '_ amount: Int'"
                )
            }
            guard isSymbol(":") else {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "parameter '\(name)' needs a type annotation "
                        + "(Int, Bool, String, or an enum); its domain comes from the type"
                )
            }
            index += 1
            let annotation = try parseType()
            if isSymbol("=") {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "default parameter values are not supported; "
                        + "the type already says which values a caller may pass"
                )
            }
            parameters.append(ParameterDecl(label: label, name: name, annotation: annotation, line: line))
            if isSymbol(",") {
                index += 1
            } else {
                break
            }
        }
        return parameters
    }

    private mutating func parseStatements(
        stopAtCaseLabels: Bool = false
    ) throws(TLAError) -> [Stmt] {
        var statements: [Stmt] = []
        while !isSymbol("}"), current.kind != .endOfFile {
            if stopAtCaseLabels, isKeyword("case") || isKeyword("default") {
                break
            }
            if isSymbol(";") {
                index += 1
            } else if case .docComment = current.kind {
                let (tags, _) = try parseDocTags()
                if let tag = tags.first {
                    throw TLAError.semantic(
                        line: tag.line,
                        message: "tag '@\(tag.name)' can only annotate a declaration; "
                            + "put it in a doc comment immediately above the "
                            + "action or predicate"
                    )
                }
            } else {
                statements.append(contentsOf: try parseStatement())
            }
        }
        return statements
    }

    /// The condition list after `if` / `guard` / `while`, up to the `{`
    /// or `else` that follows it: `open, let value = pending,
    /// value > 0`. A binding's value stops at the comma, as an
    /// expression does; commas inside a call or literal are
    /// the expression parser's.
    private mutating func parseConditionClauses(
        keyword: String
    ) throws(TLAError) -> [ConditionClause] {
        var clauses: [ConditionClause] = []
        while true {
            let line = current.line
            if isKeyword("let") {
                index += 1
                let (name, _) = try expectIdentifier(
                    what: "a binding name after '\(keyword) let'")
                guard isSymbol("=") else {
                    throw TLAError.parse(
                        line: current.line, column: current.column,
                        message: "'\(keyword) let \(name)' shorthand is "
                            + "not supported; write "
                            + "'\(keyword) let value = \(name)'"
                            + (keyword == "guard" ? " else { return }" : "")
                    )
                }
                index += 1
                let value = try parseExpression()
                clauses.append(.binding(name: name, value: value, line: line))
            } else if isKeyword("var") {
                throw TLAError.parse(
                    line: line,
                    message: "'\(keyword) var' is not supported; use "
                        + "'\(keyword) let'"
                        + (keyword == "if"
                            ? " and a local 'var' inside the block" : "")
                )
            } else {
                clauses.append(.expression(try parseExpression()))
            }
            guard isSymbol(",") else { break }
            index += 1
        }
        return clauses
    }

    /// A statement as a list: a mixed `guard` is several
    /// sequential guards, everything else is one statement.
    private mutating func parseStatement() throws(TLAError) -> [Stmt] {
        if isKeyword("guard") {
            return try parseGuard()
        }
        return [try parseSingleStatement()]
    }

    /// `guard open, let value = pending, value > 0 else
    /// { return }`, as the sequential guards it means: each
    /// clause guards the rest of the block, in order, so a
    /// later clause reads an earlier binding and is only
    /// evaluated where the earlier clauses held.
    private mutating func parseGuard() throws(TLAError) -> [Stmt] {
        let line = current.line
        index += 1 // guard
        let clauses = try parseConditionClauses(keyword: "guard")
        guard isKeyword("else") else {
            throw TLAError.parse(
                line: current.line, column: current.column,
                message: "expected 'else' after 'guard' condition, "
                    + "found \(current.description)"
            )
        }
        index += 1
        try expectSymbol("{")
        let elseBody = try parseStatements()
        try expectSymbol("}")
        return clauses.map { clause in
            switch clause {
            case .expression(let condition):
                return Stmt(
                    .guardElse(conditions: [condition], elseBody: elseBody),
                    line: line)
            case .binding(let name, let value, _):
                return Stmt(
                    .guardLet(name: name, value: value, elseBody: elseBody),
                    line: line)
            }
        }
    }

    private mutating func parseSingleStatement() throws(TLAError) -> Stmt {
        let line = current.line
        // A statement label: `search: for ...`,
        // `pick: switch ...`. Only a loop or switch can be
        // named, as those are the jump targets.
        if case .identifier(let name) = current.kind,
           isSymbol(":", at: 1),
           !["for", "while", "repeat", "switch", "if", "guard",
             "break", "continue", "return", "case", "default",
             "let", "var", "else"].contains(name) {
            guard isKeyword("for", at: 2) || isKeyword("while", at: 2)
                || isKeyword("repeat", at: 2) || isKeyword("switch", at: 2)
            else {
                throw TLAError.parse(
                    line: line, column: current.column,
                    message: "label '\(name)' does not name a loop or "
                        + "switch; only those can be 'break' / "
                        + "'continue' targets"
                )
            }
            index += 2
            let statement = try parseSingleStatement()
            return Stmt(
                statement.kind, line: statement.line,
                column: statement.column, label: name)
        }
        if isKeyword("let") || isKeyword("var") {
            let isMutable = isKeyword("var")
            index += 1
            let (name, _) = try expectIdentifier(what: "a local binding name")
            let annotation = try parseAnnotation()
            guard isSymbol("=") else {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "local binding '\(name)' needs a value, found \(current.description)"
                )
            }
            index += 1
            let value = try parseExpression()
            return Stmt(
                .localDecl(name: name, annotation: annotation, value: value, isMutable: isMutable),
                line: line
            )
        }
        if isKeyword("for") {
            index += 1
            let (name, _) = try expectIdentifier(what: "a loop variable name")
            guard isKeyword("in") else {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "expected 'in' after the loop variable, found \(current.description)"
                )
            }
            index += 1
            let first = try parseExpression()
            let iterable: ForIterable
            if isSymbol("...") || isSymbol("..<") {
                let inclusive = isSymbol("...")
                index += 1
                let upper = try parseExpression()
                iterable = .range(lower: first, upper: upper, inclusive: inclusive)
            } else {
                iterable = .expression(first)
            }
            if isKeyword("where") {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "'where' clauses in for loops are not supported yet; "
                        + "use a 'guard' or 'if' inside the loop instead"
                )
            }
            try expectSymbol("{")
            let body = try parseStatements()
            try expectSymbol("}")
            return Stmt(.forIn(name: name, iterable: iterable, body: body), line: line)
        }
        if isKeyword("while") {
            index += 1
            let clauses = try parseConditionClauses(keyword: "while")
            try expectSymbol("{")
            let body = try parseStatements()
            try expectSymbol("}")
            return Stmt(
                .whileLoop(clauses: clauses, body: body, repeatFirst: false),
                line: line)
        }
        if isKeyword("repeat") {
            index += 1
            try expectSymbol("{")
            let body = try parseStatements()
            try expectSymbol("}")
            guard isKeyword("while") else {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "expected 'while' after the 'repeat' "
                        + "body, found \(current.description); "
                        + "'repeat' only starts a repeat-while loop"
                )
            }
            index += 1
            // A repeat-while condition is one Bool expression:
            // Swift has no bindings or clause list here.
            let condition = try parseExpression()
            return Stmt(
                .whileLoop(
                    clauses: [.expression(condition)], body: body,
                    repeatFirst: true),
                line: line)
        }
        if isKeyword("if") {
            index += 1
            let clauses = try parseConditionClauses(keyword: "if")
            try expectSymbol("{")
            let thenBody = try parseStatements()
            try expectSymbol("}")
            var elseBody: [Stmt] = []
            if isKeyword("else") {
                index += 1
                if isKeyword("if") {
                    elseBody = try parseStatement()
                } else {
                    try expectSymbol("{")
                    elseBody = try parseStatements()
                    try expectSymbol("}")
                }
            }
            // Several conditions are the nested `if` they mean:
            // each clause is only evaluated where the earlier
            // ones held (so it may read an earlier binding),
            // and the else body rides each failing path.
            var body = thenBody
            for clause in clauses.reversed() {
                switch clause {
                case .expression(let condition):
                    body = [Stmt(
                        .ifElse(
                            condition: condition, thenBody: body,
                            elseBody: elseBody),
                        line: line)]
                case .binding(let name, let value, _):
                    body = [Stmt(
                        .ifLet(
                            name: name, value: value, thenBody: body,
                            elseBody: elseBody),
                        line: line)]
                }
            }
            return body[0]
        }
        if isKeyword("switch") {
            return try parseSwitch()
        }
        if isKeyword("fallthrough") {
            throw TLAError.parse(
                line: line,
                message: "'fallthrough' is not supported; repeat the statements "
                    + "or combine the cases ('case .alice, .bob:')"
            )
        }
        if isKeyword("break") || isKeyword("continue") {
            let keyword = isKeyword("break") ? "break" : "continue"
            index += 1
            // An optional label on the same line:
            // `break search`. Analysis checks it names an
            // enclosing loop or switch.
            var label: String?
            if case .identifier(let name) = current.kind,
               current.line == line,
               !["for", "while", "repeat", "switch", "if", "guard",
                 "break", "continue", "return", "case", "default",
                 "let", "var", "else"].contains(name) {
                label = name
                index += 1
            }
            return Stmt(
                keyword == "break"
                    ? .breakJump(label: label)
                    : .continueJump(label: label),
                line: line)
        }
        if isKeyword("return") {
            index += 1
            // A bare `return` ends the statement: `}`/`;`/end of file, or
            // the next statement on a following line.
            if isSymbol("}") || isSymbol(";") || current.kind == .endOfFile
                || current.line != line {
                return Stmt(.returnVoid, line: line)
            }
            let value = try parseExpression()
            return Stmt(.returnValue(value), line: line)
        }
        if isKeyword("self"), isSymbol(".", at: 1),
           case .identifier = peek(2).kind,
           isAssignmentOperator(at: 3)
               || isSymbol("[", at: 3) {
            index += 2 // self.
        }
        // A field assignment on a nested-struct state
        // property: `progress.done += 1`,
        // `progress.detail.done = 0`,
        // `queue.balances[.busy] += 1` (also `self.`-prefixed).
        // Encoded as an `assignIndex` whose name is the field
        // path, which analysis desugars to the flat field
        // variable; a dotted path that is not a nested-struct
        // state property is diagnosed there.
        if let dotted = dottedAssignment() {
            let operatorSymbol: String
            if case .symbol(let symbol) = peek(dotted.operatorOffset).kind {
                operatorSymbol = symbol
            } else {
                operatorSymbol = "="
            }
            let key: Expr
            let read: Expr
            if let keyOffset = dotted.keyOffset {
                index += keyOffset + 1 // path and '['
                key = try parseExpression()
                try expectSymbol("]")
                index += 1 // assignment operator
                read = Expr(
                    .index(
                        base: Expr(
                            .memberAccess(
                                typeName: dotted.path.dropLast()
                                    .joined(separator: "."),
                                caseName: dotted.path[dotted.path.count - 1]),
                            line: line),
                        key: key),
                    line: line)
            } else {
                key = Expr(
                    .literal(.string(dotted.path[dotted.path.count - 1])),
                    line: line)
                index += dotted.operatorOffset + 1
                read = Expr(
                    .memberAccess(
                        typeName: dotted.path.dropLast()
                            .joined(separator: "."),
                        caseName: dotted.path[dotted.path.count - 1]),
                    line: line)
            }
            let value = try parseExpression()
            let assigned: Expr
            if let compound = Self.compoundOperator(operatorSymbol) {
                assigned = Expr(
                    .binary(compound, read, value), line: line)
            } else {
                assigned = value
            }
            let name = dotted.path.joined(separator: ".")
            return Stmt(
                .assignIndex(name: name, key: key, value: assigned),
                line: line)
        }
        if case .identifier(let name) = current.kind, isSymbol("[", at: 1),
           let operatorOffset = subscriptAssignmentOperatorOffset() {
            let operatorSymbol: String
            if case .symbol(let symbol) = peek(operatorOffset).kind {
                operatorSymbol = symbol
            } else {
                operatorSymbol = "="
            }
            index += 2 // name and '['
            let key = try parseExpression()
            try expectSymbol("]")
            index += 1 // assignment operator
            let value = try parseExpression()
            let assigned: Expr
            if let compound = Self.compoundOperator(operatorSymbol) {
                assigned = Expr(
                    .binary(
                        compound,
                        Expr(.index(base: Expr(.identifier(name), line: line), key: key), line: line),
                        value
                    ),
                    line: line
                )
            } else {
                assigned = value
            }
            return Stmt(.assignIndex(name: name, key: key, value: assigned), line: line)
        }
        if case .identifier(let name) = current.kind,
           isAssignmentOperator(at: 1) {
            let operatorSymbol: String
            if case .symbol(let symbol) = peek(1).kind {
                operatorSymbol = symbol
            } else {
                operatorSymbol = "="
            }
            index += 2
            let value = try parseExpression()
            let assigned: Expr
            if let compound = Self.compoundOperator(operatorSymbol) {
                assigned = Expr(
                    .binary(compound, Expr(.identifier(name), line: line), value),
                    line: line
                )
            } else {
                assigned = value
            }
            return Stmt(.assign(name: name, value: assigned), line: line)
        }
        let expression = try parseExpression()
        return Stmt(.expression(expression), line: line)
    }

    private func isAssignmentOperator(at offset: Int) -> Bool {
        guard case .symbol(let symbol) = peek(offset).kind else { return false }
        return symbol == "=" || Self.compoundOperator(symbol) != nil
    }

    /// `+=` -> `.add`, and so on; nil for plain `=`.
    private static func compoundOperator(_ symbol: String) -> BinaryOperator? {
        switch symbol {
        case "+=": return .add
        case "-=": return .subtract
        case "*=": return .multiply
        case "/=": return .divide
        case "%=": return .remainder
        default: return nil
        }
    }

    /// A dotted assignment target at the statement start:
    /// `progress.done`, `progress.detail.done`, or
    /// `queue.balances[key]`, each optionally `self.`-prefixed,
    /// followed by an assignment operator. The path excludes
    /// `self`; `keyOffset` is the `[` token's offset for the
    /// subscript form, nil for a plain field assignment.
    private func dottedAssignment()
        -> (path: [String], operatorOffset: Int, keyOffset: Int?)?
    {
        var offset = 0
        if isKeyword("self"), isSymbol(".", at: 1) {
            offset = 2
        }
        var path: [String] = []
        guard case .identifier(let first) = peek(offset).kind else {
            return nil
        }
        path.append(first)
        offset += 1
        while isSymbol(".", at: offset) {
            if case .identifier(let component) = peek(offset + 1).kind {
                path.append(component)
            } else if case .intLiteral(let component) = peek(offset + 1).kind {
                // `pair.0 = ...`: a tuple field by position.
                path.append(String(component))
            } else {
                break
            }
            offset += 2
        }
        guard path.count >= 2 else { return nil }
        if isAssignmentOperator(at: offset) {
            return (path, offset, nil)
        }
        guard isSymbol("[", at: offset) else { return nil }
        var depth = 0
        var scan = offset
        while true {
            let token = peek(scan)
            if token.kind == .endOfFile { return nil }
            if token.kind == .symbol("[") { depth += 1 }
            if token.kind == .symbol("]") {
                depth -= 1
                if depth == 0 {
                    guard isAssignmentOperator(at: scan + 1) else {
                        return nil
                    }
                    return (path, scan + 1, offset)
                }
            }
            scan += 1
        }
    }

    /// If the statement is `name[key] = ...` (or a compound `+=` etc.), the offset
    /// of the assignment operator token; nil otherwise. Scans to the
    /// matching `]` so a subscript read is not mistaken for a write.
    private func subscriptAssignmentOperatorOffset() -> Int? {
        var depth = 0
        var offset = 1
        while true {
            let token = peek(offset)
            if token.kind == .endOfFile { return nil }
            if token.kind == .symbol("[") { depth += 1 }
            if token.kind == .symbol("]") {
                depth -= 1
                if depth == 0 {
                    let next = peek(offset + 1)
                    if case .symbol(let symbol) = next.kind,
                       Self.compoundOperator(symbol) != nil || symbol == "=" {
                        return offset + 1
                    }
                    return nil
                }
            }
            offset += 1
        }
    }

    /// `switch subject { case pattern, pattern: ... default: ... }`.
    /// Patterns are expressions here; analysis restricts them to literals,
    /// enum cases, and constants, and checks exhaustiveness.
    private mutating func parseSwitch() throws(TLAError) -> Stmt {
        let line = advance().line // switch
        let subject = try parseExpression()
        try expectSymbol("{")
        var cases: [SwitchCase] = []
        while !isSymbol("}"), current.kind != .endOfFile {
            if isSymbol(";") {
                index += 1
            } else if isKeyword("case") {
                let caseLine = advance().line
                var patterns = [try parseSwitchPattern()]
                while isSymbol(",") {
                    index += 1
                    patterns.append(try parseSwitchPattern())
                }
                if isKeyword("where") {
                    throw TLAError.parse(
                        line: current.line, column: current.column,
                        message: "'where' clauses in switch cases are not supported yet; "
                            + "use a 'guard' inside the case instead"
                    )
                }
                try expectSymbol(":")
                let body = try parseStatements(stopAtCaseLabels: true)
                cases.append(SwitchCase(patterns: patterns, body: body, line: caseLine))
            } else if isKeyword("default") {
                let caseLine = advance().line
                try expectSymbol(":")
                let body = try parseStatements(stopAtCaseLabels: true)
                cases.append(SwitchCase(patterns: nil, body: body, line: caseLine))
            } else {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "expected 'case' or 'default' in switch, found \(current.description)"
                )
            }
        }
        try expectSymbol("}")
        guard !cases.isEmpty else {
            throw TLAError.parse(line: line, message: "'switch' must have at least one case")
        }
        return Stmt(.switchStmt(subject: subject, cases: cases), line: line)
    }

    /// One switch pattern: an expression, or an enum case with
    /// payload bindings — `.failed(let code)`,
    /// `.failed(code: let code)`, `case let .failed(code)`,
    /// `.failed(_)` — and literal payloads `.failed(3)`.
    private mutating func parseSwitchPattern() throws(TLAError) -> SwitchPattern {
        var bareBindings = false
        if isKeyword("let") || isKeyword("var") {
            let line = advance().line
            bareBindings = true
            guard enumCasePatternAhead() else {
                throw TLAError.parse(
                    line: line,
                    message: "value-binding switch patterns "
                        + "('case let value') are not supported; "
                        + "bind an enum payload instead, as in "
                        + "'case .failed(let code)'")
            }
        }
        guard enumCasePatternAhead() else {
            return SwitchPattern(expr: try parseExpression())
        }
        let line = current.line
        var typeName: String?
        let caseName: String
        if isSymbol(".") {
            index += 1
            (caseName, _) = try expectIdentifier(
                what: "a case name after '.'")
        } else {
            var components: [String] = []
            while true {
                let (component, _) = try expectIdentifier(
                    what: "a case name")
                components.append(component)
                if isSymbol("."), case .identifier = peek(1).kind,
                   !isSymbol("(", at: 2) {
                    index += 1
                    continue
                }
                break
            }
            // The last component is the case; everything before
            // it qualifies the type. `Status.failed(` reaches
            // here with one component consumed and `.failed(`
            // still ahead.
            if isSymbol("."), case .identifier(let last) = peek(1).kind {
                index += 2
                caseName = last
                typeName = components.joined(separator: ".")
            } else {
                caseName = components[components.count - 1]
                typeName = components.dropLast().isEmpty
                    ? nil : components.dropLast().joined(separator: ".")
            }
        }
        let arguments = try parsePatternArguments(
            bareBindings: bareBindings)
        return SwitchPattern(
            expr: Expr(
                .enumCase(
                    typeName: typeName, caseName: caseName,
                    arguments: arguments.map(\.argument)),
                line: line),
            bindings: arguments.compactMap(\.binding))
    }

    /// Whether the tokens ahead spell an enum case pattern
    /// with payload parentheses: `.failed(`, `Status.failed(`,
    /// `Job.Phase.failed(`. A value member call
    /// (`queue.append(`) is not: its base is lowercase.
    private func enumCasePatternAhead() -> Bool {
        if isSymbol("."),
           case .identifier = peek(1).kind,
           isSymbol("(", at: 2) {
            return true
        }
        guard case .identifier(let first) = current.kind,
              first.first?.isUppercase == true else { return false }
        var offset = 1
        var components = 1
        while isSymbol(".", at: offset),
              case .identifier = peek(offset + 1).kind,
              components < 3 {
            components += 1
            offset += 2
        }
        return components >= 2 && isSymbol("(", at: offset)
    }

    private mutating func parsePatternArguments(
        bareBindings: Bool
    ) throws(TLAError) -> [(argument: CallArgument, binding: SwitchBinding?)] {
        try expectSymbol("(")
        var result: [(argument: CallArgument, binding: SwitchBinding?)] = []
        if !isSymbol(")") {
            while true {
                var label: String?
                if case .identifier(let candidate) = current.kind,
                   candidate != "let", candidate != "var",
                   isSymbol(":", at: 1) {
                    label = candidate
                    index += 2
                }
                let position = result.count
                if isKeyword("let") || isKeyword("var") {
                    index += 1
                    let (name, nameLine) = try expectIdentifier(
                        what: "a binding name after 'let'")
                    result.append((
                        argument: CallArgument(
                            label: label,
                            value: Expr(
                                .literal(.int(0)), line: nameLine)),
                        binding: SwitchBinding(
                            name: name, index: position)))
                } else if isSymbol("_") {
                    let line = advance().line
                    result.append((
                        argument: CallArgument(
                            label: label,
                            value: Expr(.literal(.int(0)), line: line)),
                        binding: SwitchBinding(
                            name: "_", index: position)))
                } else if bareBindings,
                          case .identifier(let name) = current.kind,
                          !["true", "false", "nil"].contains(name),
                          isSymbol(",", at: 1) || isSymbol(")", at: 1) {
                    let line = advance().line
                    result.append((
                        argument: CallArgument(
                            label: label,
                            value: Expr(.literal(.int(0)), line: line)),
                        binding: SwitchBinding(
                            name: name, index: position)))
                } else {
                    result.append((
                        argument: CallArgument(
                            label: label, value: try parseExpression()),
                        binding: nil))
                }
                if isSymbol(",") {
                    index += 1
                } else {
                    break
                }
            }
        }
        try expectSymbol(")")
        return result
    }

    mutating func parseExpression() throws(TLAError) -> Expr {
        var left = try parseBinary(minimumPrecedence: 1)
        if isSymbol("??") {
            let line = current.line
            index += 1
            let right = try parseExpression()
            left = Expr(.coalesce(left, right), line: line)
        }
        if isSymbol("?") {
            let line = current.line
            // Note: `cond ? .bob : .alice` and optional chaining
            // `pending?.count` are token-identical at the '?'; the
            // ternary reading wins, and optional chaining then fails
            // at the missing ':' with a parse error.
            index += 1
            let thenExpr = try parseExpression()
            try expectSymbol(":")
            let elseExpr = try parseExpression()
            return Expr(
                .conditional(condition: left, then: thenExpr, else: elseExpr),
                line: line
            )
        }
        return left
    }

    private mutating func parseBinary(minimumPrecedence: Int) throws(TLAError) -> Expr {
        var left = try parseUnary()
        while let binaryOperator = currentBinaryOperator(),
              binaryOperator.precedence >= minimumPrecedence {
            let line = current.line
            index += 1
            let right = try parseBinary(minimumPrecedence: binaryOperator.precedence + 1)
            left = Expr(.binary(binaryOperator, left, right), line: line)
        }
        return left
    }

    private func currentBinaryOperator() -> BinaryOperator? {
        guard case .symbol(let symbol) = current.kind else { return nil }
        switch symbol {
        case "+": return .add
        case "-": return .subtract
        case "*": return .multiply
        case "/": return .divide
        case "%": return .remainder
        case "<": return .less
        case "<=": return .lessOrEqual
        case ">": return .greater
        case ">=": return .greaterOrEqual
        case "==": return .equal
        case "!=": return .notEqual
        case "&&": return .and
        case "||": return .or
        default: return nil
        }
    }

    private mutating func parseUnary() throws(TLAError) -> Expr {
        let line = current.line
        if isSymbol("!") {
            index += 1
            return Expr(.unary(.not, try parseUnary()), line: line)
        }
        if isSymbol("-") {
            index += 1
            return Expr(.unary(.negate, try parseUnary()), line: line)
        }
        return try parsePrimary()
    }

    private mutating func parsePrimary() throws(TLAError) -> Expr {
        let token = advance()
        switch token.kind {
        case .intLiteral(let value):
            return Expr(.literal(.int(value)), line: token.line, column: token.column)
        case .stringLiteral(let value):
            return Expr(.literal(.string(value)), line: token.line, column: token.column)
        case .interpolatedString(let segments):
            // `"n=\(n)"` is concatenation with each
            // interpolated expression converted by the
            // `stringify` call analysis types (Int, Bool,
            // String, and plain enum cases convert; the
            // rest is a diagnostic there).
            var parts: [Expr] = []
            for segment in segments {
                switch segment {
                case .literal(let text):
                    parts.append(Expr(
                        .literal(.string(text)), line: token.line, column: token.column))
                case .expression(let source):
                    var subLexer = Lexer(source: source)
                    var subParser = Parser(
                        tokens: try subLexer.tokenize())
                    let inner = try subParser.parseExpression()
                    guard subParser.current.kind == .endOfFile else {
                        throw TLAError.parse(
                            line: token.line,
                            message: "unexpected "
                                + "\(subParser.current.description) "
                                + "in string interpolation")
                    }
                    parts.append(Expr(
                        .call(
                            base: inner, method: "stringify",
                            arguments: []),
                        line: token.line, column: token.column))
                }
            }
            guard var combined = parts.first else {
                return Expr(.literal(.string("")), line: token.line, column: token.column)
            }
            for part in parts.dropFirst() {
                combined = Expr(
                    .binary(.add, combined, part), line: token.line, column: token.column)
            }
            return combined
        case .identifier("nil"):
            return Expr(.nilLiteral, line: token.line, column: token.column)
        case .identifier("true"):
            return Expr(.literal(.bool(true)), line: token.line, column: token.column)
        case .identifier("false"):
            return Expr(.literal(.bool(false)), line: token.line, column: token.column)
        case .identifier(let name):
            if name == "self", isSymbol(".") {
                index += 1
                let (member, _) = try expectIdentifier(what: "a member name after 'self.'")
                if isSymbol("(") {
                    let arguments = try parseCallArguments()
                    return try parsePostfix(Expr(
                        .functionCall(name: member, arguments: arguments),
                        line: token.line, column: token.column
                    ))
                }
                return try parsePostfix(Expr(.identifier(member), line: token.line,
                        column: token.column))
            }
            if isSymbol("(") {
                let arguments = try parseCallArguments()
                // `String(label.prefix(2))` is the identity
                // on a string term (the slice methods read
                // as String here, where Swift spells them
                // Substring), and `String(describing: x)`
                // is interpolation's conversion.
                if name == "String", arguments.count == 1,
                   let only = arguments.first {
                    if only.label == nil {
                        return try parsePostfix(only.value)
                    }
                    if only.label == "describing" {
                        return try parsePostfix(Expr(
                            .call(
                                base: only.value,
                                method: "stringify", arguments: []),
                            line: token.line, column: token.column))
                    }
                }
                return try parsePostfix(Expr(
                    .functionCall(name: name, arguments: arguments),
                    line: token.line, column: token.column
                ))
            }
            if isSymbol(".") {
                // `Account.alice` is an enum case, and so is a
                // nested enum's `Job.Phase.running` (the type
                // name keeps its qualifier for analysis to
                // resolve); `queue.count`, `queue.append(x)`
                // are members of a value. The member names and
                // call shape decide, since the parser does not
                // know which identifiers are enum types.
                // `Phase.allCases.count` stops at `allCases`:
                // the count is a member of the array value.
                var components = [name]
                var offset = 0
                while isSymbol(".", at: offset),
                      case .identifier(let component) = peek(offset + 1).kind,
                      components.count < 3 {
                    if components.count == 2,
                       components[1] == "allCases" {
                        break
                    }
                    components.append(component)
                    offset += 2
                }
                // `allSatisfy` takes a trailing closure, so
                // no '(' follows it to mark it a value
                // member the way `contains(` does. The last
                // component decides too: `before.queue.count`
                // reads a field's count, so a nested case
                // named like a collection member stays
                // unwritable qualified, as it already is
                // plainly (`Phase.count`).
                // A qualified nested-struct constructor:
                // `Job.Progress(done: 1)`, `Job.Progress()`.
                // A labelled first argument, or no argument
                // under a capitalised type name, tells it from
                // a value member call (`queue.append(x)`).
                // A qualified enum case with payloads:
                // `Status.failed(code: 3)`, `Job.Phase.failed(3)`.
                // The case name is lowercase and the type name
                // capitalised, which tells it from a value
                // member call (`queue.append(x)`) and from a
                // struct constructor (`Job.Progress(done: 1)`,
                // capitalised last component).
                if components.count >= 2, isSymbol("(", at: offset),
                   components[0].first?.isUppercase == true,
                   components[components.count - 1].first?.isLowercase == true {
                    index += offset
                    let arguments = try parseCallArguments()
                    return try parsePostfix(Expr(
                        .enumCase(
                            typeName: components.dropLast()
                                .joined(separator: "."),
                            caseName: components[components.count - 1],
                            arguments: arguments),
                        line: token.line, column: token.column
                    ))
                }
                if components.count == 2, isSymbol("(", at: offset) {
                    let labelled: Bool
                    if case .identifier = peek(offset + 1).kind,
                       isSymbol(":", at: offset + 2) {
                        labelled = true
                    } else {
                        labelled = false
                    }
                    let emptyCapitalised = isSymbol(")", at: offset + 1)
                        && components[1].first?.isUppercase == true
                    if labelled || emptyCapitalised {
                        index += offset
                        let arguments = try parseCallArguments()
                        return try parsePostfix(Expr(
                            .functionCall(
                                name: components.joined(separator: "."),
                                arguments: arguments),
                            line: token.line, column: token.column
                        ))
                    }
                }
                let valueMembers = [
                    "count", "isEmpty", "first", "values",
                    "allSatisfy",
                ]
                let isValueMember = components.count >= 2
                    && (valueMembers.contains(components[1])
                        || valueMembers.contains(
                            components[components.count - 1]))
                if components.count >= 2, !isValueMember,
                   !isSymbol("(", at: offset) {
                    index += offset
                    return try parsePostfix(Expr(
                        .memberAccess(
                            typeName: components.dropLast()
                                .joined(separator: "."),
                            caseName: components[components.count - 1]),
                        line: token.line, column: token.column
                    ))
                }
            }
            return try parsePostfix(Expr(.identifier(name), line: token.line,
                        column: token.column))
        case .symbol("."):
            let (caseName, _) = try expectIdentifier(what: "a case name after '.'")
            if isSymbol("(") {
                let arguments = try parseCallArguments()
                return try parsePostfix(Expr(
                    .enumCase(
                        typeName: nil, caseName: caseName,
                        arguments: arguments),
                    line: token.line, column: token.column))
            }
            return try parsePostfix(Expr(
                .memberAccess(typeName: nil, caseName: caseName),
                line: token.line, column: token.column))
        case .symbol("("):
            // `(count: 1, ready: true)` / `(1, true)` is a
            // tuple literal; one unlabelled element is
            // grouping, as in Swift.
            var elements: [CallArgument] = []
            if !isSymbol(")") {
                while true {
                    var label: String?
                    if case .identifier(let candidate) = current.kind,
                       isSymbol(":", at: 1) {
                        label = candidate
                        index += 2
                    }
                    elements.append(CallArgument(
                        label: label, value: try parseExpression()))
                    if isSymbol(",") {
                        index += 1
                    } else {
                        break
                    }
                }
            }
            try expectSymbol(")")
            if elements.count == 1, elements[0].label == nil {
                return try parsePostfix(elements[0].value)
            }
            return try parsePostfix(Expr(
                .tupleLiteral(elements), line: token.line, column: token.column))
        case .symbol("["):
            return try parseBracketLiteral(line: token.line, column: token.column)
        default:
            throw TLAError.parse(
                line: token.line,
                message: "expected an expression, found \(token.description)"
            )
        }
    }

    /// `(amount: 1, 2)` after a helper name. A label is an identifier
    /// directly followed by ':'; labels are checked against the
    /// helper's parameters during analysis.
    private mutating func parseCallArguments() throws(TLAError) -> [CallArgument] {
        try expectSymbol("(")
        var arguments: [CallArgument] = []
        if !isSymbol(")") {
            while true {
                var label: String?
                if case .identifier(let candidate) = current.kind, isSymbol(":", at: 1) {
                    label = candidate
                    index += 2
                }
                arguments.append(CallArgument(label: label, value: try parseExpression()))
                if isSymbol(",") {
                    index += 1
                } else {
                    break
                }
            }
        }
        try expectSymbol(")")
        return arguments
    }

    /// Subscript reads and collection members after a primary:
    /// `balances[from]`, `queue.count`, `seen.contains(x)`. A postfix `!`
    /// is force unwrap, which a model must not do (it would crash).
    private mutating func parsePostfix(_ base: Expr) throws(TLAError) -> Expr {
        var result = base
        while true {
            if isSymbol("[") {
                let line = current.line
                index += 1
                let key = try parseExpression()
                try expectSymbol("]")
                result = Expr(.index(base: result, key: key), line: line)
            } else if isSymbol(".") {
                let line = current.line
                index += 1
                if case .intLiteral(let position) = current.kind {
                    // `pair.0`: a tuple field by position.
                    index += 1
                    result = Expr(
                        .member(base: result, name: String(position)),
                        line: line)
                    continue
                }
                let (member, _) = try expectIdentifier(what: "a member name after '.'")
                if member == "allSatisfy" {
                    // `queue.allSatisfy { $0 >= 0 }`, also
                    // parenthesised and with a named closure
                    // parameter; the predicate is stored
                    // reading the element as `$0`.
                    if isSymbol("(") {
                        index += 1
                        let predicate = try parseAllSatisfyClosure()
                        try expectSymbol(")")
                        result = Expr(
                            .allSatisfy(
                                base: result, predicate: predicate),
                            line: line)
                    } else if isSymbol("{") {
                        let predicate = try parseAllSatisfyClosure()
                        result = Expr(
                            .allSatisfy(
                                base: result, predicate: predicate),
                            line: line)
                    } else {
                        throw TLAError.parse(
                            line: current.line, column: current.column,
                            message: "'allSatisfy' takes a closure, "
                                + "as in 'queue.allSatisfy "
                                + "{ $0 >= 0 }'")
                    }
                } else if isSymbol("(") {
                    index += 1
                    var arguments: [Expr] = []
                    if member == "reduce" {
                        // `queue.reduce(0, +)` is the element
                        // sum; the operator argument is syntax,
                        // not an expression, so it is consumed
                        // here and the call keeps only the
                        // initial value. Other initial values
                        // and combining operators are refused
                        // in analysis with a named message.
                        arguments.append(try parseExpression())
                        try expectSymbol(",")
                        guard isSymbol("+") else {
                            throw TLAError.parse(
                                line: current.line, column: current.column,
                                message: "only 'reduce(0, +)' is "
                                    + "supported (the element sum); "
                                    + "found '\(current.description)' "
                                    + "as the combining operator"
                            )
                        }
                        index += 1
                    } else if !isSymbol(")") {
                        arguments.append(try parseExpression())
                        while isSymbol(",") {
                            index += 1
                            arguments.append(try parseExpression())
                        }
                    }
                    try expectSymbol(")")
                    result = Expr(
                        .call(base: result, method: member, arguments: arguments),
                        line: line
                    )
                } else {
                    result = Expr(.member(base: result, name: member), line: line)
                }
            } else if isSymbol("!") {
                throw TLAError.parse(
                    line: current.line, column: current.column,
                    message: "force unwrap '!' is not supported; a model must not crash. "
                        + "Use 'if let' / 'guard let' or '??' instead"
                )
            } else {
                return result
            }
        }
    }

    /// `{ $0 >= 0 }` / `{ amount in amount >= 0 }` after
    /// `allSatisfy`: one expression, with a named parameter
    /// normalised to `$0` so every later stage reads the
    /// element under one name. A nested closure's parameter
    /// is already `$0` by the time this runs, so renaming
    /// the outer name cannot capture it.
    private mutating func parseAllSatisfyClosure() throws(TLAError) -> Expr {
        try expectSymbol("{")
        var parameter: String?
        if case .identifier(let candidate) = current.kind,
           candidate != "$0",
           case .identifier("in") = peek(1).kind {
            parameter = candidate
            index += 2
        }
        let predicate = try parseExpression()
        try expectSymbol("}")
        guard let parameter else { return predicate }
        return substituting(
            predicate, replacementFreeNames: [],
            replace: { name in
                name == parameter
                    ? Expr(.identifier("$0"), line: predicate.line)
                    : nil
            }) ?? predicate
    }

    /// `[.alice: 2, .bob: 2]` / `[:]` (dictionary) or `[1, 2]` / `[]`
    /// (array; also a set literal where a set is expected).
    private mutating func parseBracketLiteral(line: Int, column: Int) throws(TLAError) -> Expr {
        if isSymbol(":") {
            index += 1
            try expectSymbol("]")
            return Expr(.dictionaryLiteral([]), line: line, column: column)
        }
        if isSymbol("]") {
            index += 1
            return try parsePostfix(Expr(.arrayLiteral([]), line: line, column: column))
        }
        let first = try parseExpression()
        if isSymbol(":") {
            var entries: [DictionaryLiteralEntry] = []
            var key = first
            while true {
                try expectSymbol(":")
                let value = try parseExpression()
                entries.append(DictionaryLiteralEntry(key: key, value: value))
                if isSymbol(",") {
                    index += 1
                    if isSymbol("]") { break }
                    key = try parseExpression()
                } else {
                    break
                }
            }
            try expectSymbol("]")
            return try parsePostfix(Expr(.dictionaryLiteral(entries), line: line, column: column))
        }
        var elements = [first]
        while isSymbol(",") {
            index += 1
            if isSymbol("]") { break }
            elements.append(try parseExpression())
        }
        try expectSymbol("]")
        return try parsePostfix(Expr(.arrayLiteral(elements), line: line, column: column))
    }
}

/// Parses one expression from tag or API text (`@variant
/// a + b`, `proveTemporal(variant:)`), in the source
/// frontend's expression syntax, reporting errors at the
/// given line. Trailing tokens are an error, so a typo
/// cannot silently truncate the expression.
func parseStandaloneExpression(
    _ text: String, line: Int
) throws(TLAError) -> Expr {
    var lexer = Lexer(
        source: String(repeating: "\n", count: max(0, line - 1))
            + text)
    let tokens = try lexer.tokenize()
    var parser = Parser(tokens: tokens)
    let expression = try parser.parseExpression()
    guard parser.current.kind == .endOfFile else {
        throw TLAError.parse(
            line: parser.current.line,
            message: "unexpected \(parser.current.description) "
                + "after the expression '\(text)'")
    }
    return expression
}
