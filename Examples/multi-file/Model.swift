import Foundation

// The model half of the multi-file example. `Phase`,
// `stepLimit`, and `withinLimit` live in Types.swift beside
// this file; neither file checks alone.

@available(macOS 27, *)
public private(set) var phase: Phase = .idle
public var steps = 0

@MainActor
public func advance() {
    if phase == .idle {
        phase = .running
    } else if phase == .running, steps < stepLimit {
        steps += 1
        if steps == stepLimit {
            phase = .done
        }
    }
}

public func bounded() -> Bool {
    withinLimit(steps)
}
