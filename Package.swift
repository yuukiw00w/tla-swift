// swift-tools-version: 6.4
import PackageDescription

let swiftSettings: [SwiftSetting] = [
    .swiftLanguageMode(.v6),
    .treatAllWarnings(as: .error),
]

let package = Package(
    name: "tla-swift",
    products: [
        .library(name: "TLASwift", targets: ["TLASwift"]),
        .executable(name: "tla", targets: ["tla"]),
    ],
    targets: [
        .target(name: "TLASwift", swiftSettings: swiftSettings),
        .executableTarget(name: "tla", dependencies: ["TLASwift"], swiftSettings: swiftSettings),
        .testTarget(name: "TLASwiftTests", dependencies: ["TLASwift"], swiftSettings: swiftSettings),
    ]
)
