import Testing
@testable import TLASwift

// Arrays are TLA+ sequences (Append / Head / Tail / Len, as in the tla-ts
// queue benchmark) and sets are TLA+ sets. A trap -- an out-of-bounds
// subscript, removeFirst() on an empty array -- is a crash result with a
// trace, not a silently disabled action: tla-ts likewise fails a run on
// an engine-raised error and shows how it was reached.

@Test func compileArrayQueueShape() throws {
    let tla = try compile(source: """
    var queue: [Int] = []
    var received: [Int] = []
    func produce(item: Int) {
        guard queue.count < 2 else { return }
        queue.append(item)
    }
    func consume() {
        guard !queue.isEmpty else { return }
        if let head = queue.first {
            received.append(head)
        }
        queue.removeFirst()
    }
    func bounded() -> Bool {
        queue.count <= 2
    }
    """, moduleName: "Queue")
    #expect(tla.contains("/\\ queue = <<>>"))
    #expect(tla.contains("Len(queue) < 2"))
    #expect(tla.contains("queue' = Append(queue, item)"))
    #expect(tla.contains("~(queue = <<>>)"))
    #expect(tla.contains("queue' = Tail(queue)"))
    #expect(tla.contains("received' = Append(received, Head(queue))"))
    #expect(tla.contains("bounded == Len(queue) <= 2"))
    // queue.first is an Optional, so nil (Null) is mentioned.
    #expect(tla.contains("CONSTANTS Null"))
    #expect(tla.contains("IF Len(queue) = 0 THEN Null ELSE Head(queue)"))
}

@Test func checkArrayAppendAndConsume() throws {
    let result = try check(source: """
    var queue: [Int] = [1]
    var last = 0
    func consume() {
        if let head = queue.first {
            last = head
        }
        queue.removeFirst()
    }
    func neverConsumed() -> Bool {
        last == 0
    }
    """, moduleName: "Queue", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["consume"])
    #expect(violation.trace.last?.state == [
        VariableValue(name: "queue", value: .array([])),
        VariableValue(name: "last", value: .int(1)),
    ])
    #expect(violation.trace.last?.state.first?.value.description == "[]")
}

@Test func arraySubscriptReadWriteAndEquality() throws {
    let tla = try compile(source: """
    var queue: [Int] = [1, 2]
    func bump(index: Int) {
        guard index >= 0 && index < queue.count else { return }
        queue[index] += 10
    }
    func headIsOne() -> Bool {
        queue[0] == 1
    }
    func unchanged() -> Bool {
        queue == [1, 2]
    }
    """, moduleName: "Queue")
    #expect(tla.contains("Init == queue = <<1, 2>>"))
    #expect(tla.contains("queue' = [queue EXCEPT ![index + 1] = queue[index + 1] + 10]"))
    #expect(tla.contains("headIsOne == queue[1] = 1"))
    #expect(tla.contains("unchanged == queue = <<1, 2>>"))
}

@Test func outOfBoundsSubscriptIsACrashWithTrace() throws {
    let result = try check(source: """
    var queue: [Int] = []
    func read() {
        queue.append(queue[0])
    }
    func ok() -> Bool {
        queue.count >= 0
    }
    """, moduleName: "Queue", maxStates: 100)
    guard case .crashed(let crash) = result else {
        Issue.record("expected crash, got \(result)")
        return
    }
    #expect(crash.message.contains("out of bounds"))
    #expect(crash.actions == ["read"])
    #expect(crash.trace.count == 2)
    #expect(crash.trace.last?.state.first?.value == .array([]))
}

@Test func removeFirstOnEmptyIsACrash() throws {
    let result = try check(source: """
    var queue: [Int] = [1]
    func consume() {
        queue.removeFirst()
    }
    func ok() -> Bool {
        queue.count >= 0
    }
    """, moduleName: "Queue", maxStates: 100)
    guard case .crashed(let crash) = result else {
        Issue.record("expected crash, got \(result)")
        return
    }
    // First consume empties the queue; the second traps.
    #expect(crash.actions == ["consume", "consume"])
    #expect(crash.message.contains("empty"))
}

@Test func guardedSubscriptDoesNotCrash() throws {
    // Short-circuit &&: the subscript is only read when in bounds.
    let result = try check(source: """
    var queue: [Int] = []
    var seen = 0
    func read() {
        if !queue.isEmpty && queue[0] == 1 {
            seen = 1
        } else {
            seen = 2
        }
    }
    func ok() -> Bool {
        seen <= 2
    }
    """, moduleName: "Queue", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 2))
}

@Test func arrayParameterDomainIsEveryArrayUpToThree() throws {
    let tla = try compile(source: """
    var seen = 0
    func take(xs: [Bool]) {
        seen = xs.count
    }
    func ok() -> Bool {
        seen <= 3
    }
    """, moduleName: "Domains")
    #expect(tla.contains(
        "Next == \\E xs \\in UNION {[1..length_xs -> (BOOLEAN)] : length_xs \\in 0..3} : take(xs)"
    ))
    let result = try check(source: """
    var seen = 0
    func take(xs: [Bool]) {
        seen = xs.count
    }
    func ok() -> Bool {
        seen <= 3
    }
    """, moduleName: "Domains", maxStates: 100)
    // Lengths 0...3 are reachable; every longer invariant would hold too.
    #expect(result == .noViolationExhausted(exploredStates: 4))
}

@Test func arrayParameterTraceShowsTheArray() throws {
    let result = try check(source: """
    var total = 0
    func take(xs: [Bool]) {
        if xs.count == 3 {
            total = 3
        }
    }
    func small() -> Bool {
        total < 3
    }
    """, moduleName: "Domains", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    // Domain order is by length, then element order (true before false).
    #expect(violation.actions == ["take(xs: [true, true, true])"])
}

@Test func compileSetShape() throws {
    let tla = try compile(source: """
    enum Message { case a, b }
    var delivered: Set<Message> = []
    var processed = 0
    func deliver(message: Message) {
        guard !delivered.contains(message) else { return }
        delivered.insert(message)
        processed += 1
    }
    func reset() {
        delivered.remove(.a)
    }
    func atMostTwo() -> Bool {
        processed <= 2 && delivered.count <= 2
    }
    """, moduleName: "Delivery")
    #expect(tla.contains("delivered = {}"))
    #expect(tla.contains("~(message \\in delivered)"))
    #expect(tla.contains("delivered' = delivered \\cup {message}"))
    #expect(tla.contains("delivered' = delivered \\ {\"a\"}"))
    #expect(tla.contains("Cardinality(delivered) <= 2"))
}

@Test func checkSetPreventsDuplicateDelivery() throws {
    let result = try check(source: """
    enum Message { case a, b }
    var delivered: Set<Message> = []
    var processed = 0
    func deliver(message: Message) {
        guard !delivered.contains(message) else { return }
        delivered.insert(message)
        processed += 1
    }
    func atMostTwo() -> Bool {
        processed <= 2
    }
    """, moduleName: "Delivery", maxStates: 100)
    // {}, {a}, {b}, {a, b} with processed = count: four states.
    #expect(result == .noViolationExhausted(exploredStates: 4))
}

@Test func unguardedDuplicateDeliveryViolates() throws {
    let result = try check(source: """
    enum Message { case a, b }
    var delivered: Set<Message> = []
    var processed = 0
    func deliver(message: Message) {
        delivered.insert(message)
        processed += 1
    }
    func atMostTwo() -> Bool {
        processed <= 2
    }
    """, moduleName: "Delivery", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions.count == 3)
    #expect(violation.trace.last?.state.last?.value == .int(3))
}

@Test func setLiteralAndEquality() throws {
    let result = try check(source: """
    enum Message { case a, b }
    var delivered: Set<Message> = [.b]
    func complete() {
        delivered = [.a, .b]
    }
    func incomplete() -> Bool {
        delivered != [.b, .a]
    }
    """, moduleName: "Delivery", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["complete"])
    // Canonical order in traces, however the literal was written.
    #expect(violation.trace.last?.state.first?.value.description == "[.a, .b]")
}

@Test func setParameterDomainIsEverySubset() throws {
    let tla = try compile(source: """
    enum Message { case a, b }
    var seen = 0
    func take(messages: Set<Message>) {
        seen = messages.count
    }
    func ok() -> Bool {
        seen <= 2
    }
    """, moduleName: "Domains")
    #expect(tla.contains("Next == \\E messages \\in SUBSET {\"a\", \"b\"} : take(messages)"))
    let result = try check(source: """
    enum Message { case a, b }
    var seen = 0
    func take(messages: Set<Message>) {
        seen = messages.count
    }
    func ok() -> Bool {
        seen <= 2
    }
    """, moduleName: "Domains", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 3))
}

@Test func collectionErrorsAreClear() {
    // Nested collections are not supported yet.
    #expect(throws: TLAError.self) {
        try compile(source: "var grid: [[Int]] = []", moduleName: "M")
    }
    // removeFirst()'s return value: read .first instead.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var queue: [Int] = [1]
        var last = 0
        func consume() { last = queue.removeFirst() }
        """, moduleName: "M")
    }
    // append on a set, insert on an array.
    #expect(throws: TLAError.self) {
        try compile(source: """
        var seen: Set<Int> = []
        func add() { seen.append(1) }
        """, moduleName: "M")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
        var queue: [Int] = []
        func add() { queue.insert(1) }
        """, moduleName: "M")
    }
    // Element type mismatch.
    #expect(throws: TLAError.self) {
        try compile(source: "var queue: [Int] = [true]", moduleName: "M")
    }
    // A set parameter over a large enum domain would explode.
    #expect(throws: TLAError.self) {
        try compile(source: """
        enum Big { case a, b, c, d, e, f, g, h, i, j, k }
        var seen = 0
        func take(values: Set<Big>) { seen = values.count }
        """, moduleName: "M")
    }
}
