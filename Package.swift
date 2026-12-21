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
        .library(name: "TLASwift", targets: ["TLASwift"]),
        .executable(name: "tla", targets: ["tla"]),
    ],
    dependencies: [
        // The macros frontend's implementation. Pinned to the
        // toolchain's major version (604 is Swift 6.4's
        // SwiftSyntax); the library and CLI targets do not link
        // it, only the macro plugin is built from it.
        .package(
            url: "https://github.com/swiftlang/swift-syntax.git",
            from: "604.0.0"
        ),
    ],
    targets: [
        .macro(
            name: "TLASwiftMacros",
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
        .target(
            name: "TLASwift", dependencies: ["TLASwiftMacros"],
            swiftSettings: swiftSettings
        ),
        .executableTarget(name: "tla", dependencies: ["TLASwift"], swiftSettings: swiftSettings),
        .testTarget(
            name: "TLASwiftTests",
            dependencies: [
                "TLASwift",
                "TLASwiftMacros",
                .product(name: "SwiftSyntaxMacrosTestSupport", package: "swift-syntax"),
            ],
            swiftSettings: swiftSettings
        ),
    ]
)
