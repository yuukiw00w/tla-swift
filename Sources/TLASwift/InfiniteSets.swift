/// TLC's overridden values (Nat, Int, STRING, Seq(S)) compare only
/// with their own kind: Nat # Int is false without error, but
/// Seq({1}) = Nat, Seq({1}) = {}, and Nat = 1 are evaluation
/// failures. Function/record/subset sets over infinite parts compare
/// by their parts.
func checkInfiniteComparison(_ left: Value, _ right: Value) throws(TLAError) {
    let leftInfinite: InfiniteSet?
    let rightInfinite: InfiniteSet?
    if case .infiniteSet(let set) = left { leftInfinite = set } else { leftInfinite = nil }
    if case .infiniteSet(let set) = right { rightInfinite = set } else { rightInfinite = nil }
    guard leftInfinite != nil || rightInfinite != nil else { return }
    if let leftInfinite, let rightInfinite {
        switch (leftInfinite, rightInfinite) {
        case (.nat, .nat), (.int, .int), (.string, .string),
             (.nat, .int), (.int, .nat),
             (.seq, .seq), (.subset, .subset),
             (.functionSet, .functionSet), (.recordSet, .recordSet),
             (.product, .product), (.union, .union),
             (.intersection, .intersection), (.difference, .difference),
             (.interval, .interval):
            return
        default:
            throw TLAError.evaluation(
                message: "Attempted to compare \(left) with the value \(right)"
            )
        }
    }
    // An interval is a finite set held by its bounds, and an
    // overridden set compared with a model value is simply
    // unequal (Int # mv, Nat # mv), as in TLC.
    if case .interval = leftInfinite ?? rightInfinite { return }
    if case .modelValue = leftInfinite != nil ? right : left { return }
    throw TLAError.evaluation(
        message: "Attempted to compare overridden value "
            + "\(leftInfinite != nil ? left : right) with non-overridden value: "
            + "\(leftInfinite != nil ? right : left)"
    )
}

/// Membership of a value in an infinite set value, decided without
/// enumeration.
func infiniteSetMembership(
    _ element: Value, in set: InfiniteSet
) throws(TLAError) -> Bool {
    switch set {
    case .any:
        return true
    case .interval(let low, let high):
        guard case .int(let value) = element else {
            throw TLAError.evaluation(
                message: "Attempted to check if the value \(element) "
                    + "is an element of \(low)..\(high)")
        }
        return value >= low && value <= high
    case .nat:
        if case .int(let value) = element { return value >= 0 }
        if case .modelValue(let modelName) = element,
           !isTypedModelValue(modelName) { return false }
        throw TLAError.evaluation(
            message: "Attempted to check if the value \(element) "
                + "is an element of Nat"
        )
    case .int:
        if case .int = element { return true }
        if case .modelValue(let modelName) = element,
           !isTypedModelValue(modelName) { return false }
        throw TLAError.evaluation(
            message: "Attempted to check if the value \(element) "
                + "is an element of Int"
        )
    case .string:
        if case .string = element { return true }
        if case .modelValue(let modelName) = element,
           !isTypedModelValue(modelName) { return false }
        throw TLAError.evaluation(
            message: "Attempted to check if the value \(element) "
                + "is an element of STRING"
        )
    case .seq(let range):
        if case .string = element {
            throw TLAError.evaluation(
                message: "a string is not a member of Seq(S) in TLC"
            )
        }
        guard let sequence = sequenceElements(of: element) else {
            return false
        }
        for item in sequence {
            if try !valueMembership(item, in: range) { return false }
        }
        return true
    case .subset(let base):
        guard case .set(let members) = element else {
            throw TLAError.evaluation(
                message: "Attempted to check if non-set \(element) "
                    + "is an element of SUBSET")
        }
        for member in members {
            if try !valueMembership(member, in: base) { return false }
        }
        return true
    case .functionSet(let domain, let codomain):
        let entries: [DictionaryEntry]
        if case .dictionary(let dictionaryEntries) = element {
            entries = dictionaryEntries
        } else if let sequence = sequenceElements(of: element) {
            entries = sequence.enumerated().map {
                DictionaryEntry(key: .int($0.offset + 1), value: $0.element)
            }
        } else {
            return false
        }
        // Domain must match exactly; an infinite domain means no
        // finite function is a member.
        if case .infiniteSet = domain { return false }
        let domainValues = try setElements(of: domain, context: "function-set domain")
        guard entries.count == domainValues.count else { return false }
        guard domainValues.allSatisfy({ key in
            entries.contains { valuesEqual($0.key, key) }
        }) else { return false }
        for entry in entries {
            if try !valueMembership(entry.value, in: codomain) {
                return false
            }
        }
        return true
    case .recordSet(let fields):
        guard case .dictionary(let entries) = element,
              entries.count == fields.count else { return false }
        for field in fields {
            guard let entry = entries.first(where: {
                valuesEqual($0.key, field.key)
            }) else { return false }
            if try !valueMembership(entry.value, in: field.value) {
                return false
            }
        }
        return true
    case .product(let parts):
        guard case .array(let components) = element,
              components.count == parts.count else { return false }
        for (component, part) in zip(components, parts) {
            if try !valueMembership(component, in: part) { return false }
        }
        return true
    case .union(let parts):
        // TLC consults an enumerated side before a non-reducible
        // one, so 1 \in Nat \cup {"a"} fails on the string.
        let ordered = parts.filter {
            if case .set = $0 { return true }
            return false
        } + parts.filter {
            if case .set = $0 { return false }
            return true
        }
        for part in ordered {
            if try valueMembership(element, in: part) { return true }
        }
        return false
    case .intersection(let parts):
        for part in parts {
            if try !valueMembership(element, in: part) { return false }
        }
        return true
    case .difference(let left, let right):
        let inLeft = try valueMembership(element, in: left)
        let inRight = try valueMembership(element, in: right)
        return inLeft && !inRight
    }
}

/// Membership in any set value, finite or infinite.
func valueMembership(_ element: Value, in set: Value) throws(TLAError) -> Bool {
    if case .infiniteSet(let infinite) = set {
        return try infiniteSetMembership(element, in: infinite)
    }
    for candidate in try setElements(of: set, context: "'\\in' right operand") {
        // Searching a normalized set compares the probe with each
        // element in TLC: an incomparable probe is an evaluation
        // failure, not FALSE. A model value probe is the exception
        // (it compares unequal to strings and integers alike,
        // unless typed, which checkComparable rejects).
        if !areTriviallyComparable(candidate, element) {
            try checkComparable(candidate, element)
        }
        if valuesEqual(candidate, element) { return true }
    }
    return false
}

/// Inclusion between set values where at least one side is
/// infinite. Decided for the named and structural cases TLC
/// decides; anything else is reported as not included rather than
/// guessed (a documented deviation risk, pinned by corpus tests).
func infiniteSubsetValues(_ left: Value, _ right: Value) throws(TLAError) -> Bool {
    if valuesEqual(left, right) { return true }
    if right == .infiniteSet(.any) { return true }
    if left == .infiniteSet(.any) { return false }
    if case .set(let elements) = left {
        for element in elements {
            if try !valueMembership(element, in: right) { return false }
        }
        return true
    }
    guard case .infiniteSet(let leftSet) = left else { return false }
    if case .interval(let low, let high) = leftSet {
        if case .infiniteSet(.interval(let rightLow, let rightHigh)) = right {
            return low >= rightLow && high <= rightHigh
        }
        if right == .infiniteSet(.int) { return true }
        if right == .infiniteSet(.nat) { return low >= 0 }
        return false
    }
    switch leftSet {
    case .nat:
        return right == .infiniteSet(.int)
    case .union(let parts):
        for part in parts {
            if try !infiniteSubsetValues(part, right) { return false }
        }
        return true
    case .intersection(let parts):
        // An intersection is included if any part is.
        for part in parts {
            if try infiniteSubsetValues(part, right) { return true }
        }
        return false
    case .difference(let base, _):
        return try infiniteSubsetValues(base, right)
    case .subset(let base):
        if case .infiniteSet(.subset(let rightBase)) = right {
            return try infiniteSubsetValues(base, rightBase)
        }
        return false
    case .seq(let range):
        if case .infiniteSet(.seq(let rightRange)) = right {
            return try infiniteSubsetValues(range, rightRange)
        }
        return false
    case .product(let parts):
        if case .infiniteSet(.product(let rightParts)) = right,
           parts.count == rightParts.count {
            for (part, rightPart) in zip(parts, rightParts) {
                if try !infiniteSubsetValues(part, rightPart) {
                    return false
                }
            }
            return true
        }
        return false
    case .functionSet(let domain, let codomain):
        if case .infiniteSet(.functionSet(let rightDomain, let rightCodomain)) = right {
            guard valuesEqual(domain, rightDomain) else { return false }
            return try infiniteSubsetValues(codomain, rightCodomain)
        }
        return false
    case .int, .string, .recordSet, .interval, .any:
        return false
    }
}

/// Elements of a finite set that are (or are not) members of
/// another set value, for intersect/difference with an infinite
/// side.
func filterMembers(
    _ elements: [Value], in set: Value, keepMembers: Bool
) throws(TLAError) -> [Value] {
    var kept: [Value] = []
    for element in elements {
        if try valueMembership(element, in: set) == keepMembers {
            kept.append(element)
        }
    }
    return kept
}

private func isModelValue(_ value: Value) -> Bool {
    if case .modelValue = value { return true }
    return false
}
