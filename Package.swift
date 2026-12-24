// swift-tools-version: 6.4
import CompilerPluginSupport
import PackageDescription

let swiftSettings: [SwiftSetting] = [
    .swiftLanguageMode(.v6),
    .treatAllWarnings(as: .error),
]

let package = Package(
    name: "tla-swift",
    // macOS 27 and later only (user decision, 2026-12-21):
    // no availability workarounds for older macOS releases.
    platforms: [.macOS(.v27)],
    products: [
        // The core library: source frontend, DSL, checker,
        // prover, codegen. No macro plugin in its dependency
        // graph, so source/DSL/CLI/Wasm users never build
        // SwiftSyntax.
        .library(name: "TLASwift", targets: ["TLASwift"]),
        // The macro declarations (`@Model` and the tag
        // attributes), re-exporting the core. Importing this
        // product is what pulls the macro plugin into a build.
        .library(name: "TLASwiftMacros", targets: ["TLASwiftMacros"]),
        .executable(name: "tla", targets: ["tla"]),
        // The playground checker as a stdin/stdout filter,
        // Foundation-free so the wasm32-unknown-wasip1 build
        // stays small (website/build-playground-wasm.sh).
        .executable(name: "tla-wasm", targets: ["tla-wasm"]),
    ],
    dependencies: [
        // The macros frontend's implementation. Pinned to the
        // toolchain's major version (604 is Swift 6.4's
        // SwiftSyntax); only the macro plugin is built from
        // it, and only for targets that import the macro
        // declarations.
        .package(
            url: "https://github.com/swiftlang/swift-syntax.git",
            from: "604.0.0"
        ),
    ],
    targets: [
        .macro(
            name: "TLASwiftMacrosPlugin",
            dependencies: [
                .product(name: "SwiftSyntaxMacros", package: "swift-syntax"),
                .product(name: "SwiftCompilerPlugin", package: "swift-syntax"),
                // Parses the @Variant ranking expression out
                // of its string spelling (a peer macro's
                // argument is type-checked in place, where
                // state names are instance members).
                .product(name: "SwiftParser", package: "swift-syntax"),
            ],
            swiftSettings: swiftSettings
        ),
        .target(name: "TLASwift", swiftSettings: swiftSettings),
        .target(
            name: "TLASwiftMacros",
            dependencies: ["TLASwift", "TLASwiftMacrosPlugin"],
            swiftSettings: swiftSettings
        ),
        .executableTarget(name: "tla", dependencies: ["TLASwift"], swiftSettings: swiftSettings),
        .executableTarget(name: "tla-wasm", dependencies: ["TLASwift"], swiftSettings: swiftSettings),
        .testTarget(
            name: "TLASwiftTests",
            dependencies: [
                "TLASwift",
                "TLASwiftMacros",
                "TLASwiftMacrosPlugin",
                .product(name: "SwiftSyntaxMacrosTestSupport", package: "swift-syntax"),
            ],
            swiftSettings: swiftSettings
        ),
    ]
)
