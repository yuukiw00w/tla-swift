import Foundation

// The shared vocabulary of the multi-file example: a type, a
// constant, and a helper, in their own file. The model file
// (Model.swift) uses all three; pass both files to the CLI:
//
//     swift run tla Examples/multi-file/Model.swift \
//         Examples/multi-file/Types.swift
//
// File order does not matter for types, helpers, or constants.

public enum Phase: CaseIterable {
    case idle
    case running
    case done
}

public let stepLimit = 3

public func withinLimit(_ value: Int) -> Bool {
    value <= stepLimit
}
