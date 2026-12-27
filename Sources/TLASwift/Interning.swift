#if canImport(Glibc)
import Glibc
#elseif canImport(Darwin)
import Darwin
#elseif canImport(WASILibc)
import WASILibc
#endif
#if canImport(Synchronization) && !os(WASI)
import Synchronization
#endif

/// Name interning for the evaluator hot path (thirty-second
/// slice). Profiling the philosophers benchmark showed string
/// hashing and dictionary finds at roughly a fifth of CPU:
/// every identifier read hashed its name into a
/// `[String: Value]` environment and every operator call
/// hashed into `[String: AnalyzedOperator]`, with Swift's
/// seeded SipHash. A name is interned once to a small integer
/// id; an identifier or function-call `Expr` carries its id
/// from construction, so evaluation never hashes a name it
/// reads. Writes that only know a name (binders, parameters,
/// state variables) intern it here — one table lookup per
/// write, against many reads.
///
/// The table is process-global and monotonic: ids are never
/// reused or removed, so an id minted while parsing one model
/// stays valid for every later model in the process. That is
/// what lets `Expr` cache its id at construction without
/// knowing which model it will be checked in. The cost is a
/// table that grows with the distinct names a process ever
/// sees, which for a checker process is bounded by the models
/// it loads.
///
/// Scope is deliberately the hot path only. Boundaries that
/// are not per-state work — predicate-solver assignments and
/// solutions, refinement mappings, constant tables, code
/// generation, lint — keep string-keyed dictionaries and
/// convert where they enter evaluation.
enum NameInterner {
    private final class Table: @unchecked Sendable {
        let lock = CoreLock()
        var ids: [String: Int] = [:]
        var names: [String] = []
    }

    private static let table = Table()

    static func id(for name: String) -> Int {
        table.lock.lock()
        defer { table.lock.unlock() }
        if let existing = table.ids[name] {
            return existing
        }
        let id = table.names.count
        table.ids[name] = id
        table.names.append(name)
        return id
    }

    static func name(for id: Int) -> String {
        table.lock.lock()
        defer { table.lock.unlock() }
        return table.names[id]
    }
}

/// The evaluation environment: the names in scope (state
/// variables, constants, action/operator parameters, binders)
/// and their values, keyed by interned name id.
///
/// Environments are small — a handful of entries — so entries
/// live in a flat list scanned linearly by integer id rather
/// than a hash table: no string hashing, no bucket array, and
/// copying an environment (binder and operator-call scopes do
/// this per element/call) copies a short array. Overwriting a
/// name replaces its entry in place, so a binder loop that
/// rebinds the same names does not grow the list; assigning
/// nil removes the entry, matching dictionary semantics.
struct Environment: Equatable, Sendable {
    struct Entry: Equatable, Sendable {
        let id: Int
        var value: Value
    }

    private(set) var entries: [Entry] = []

    init() {}

    init(_ dictionary: [String: Value]) {
        entries = dictionary.map {
            Entry(id: NameInterner.id(for: $0.key), value: $0.value)
        }
    }

    var isEmpty: Bool { entries.isEmpty }

    /// The string-keyed view, for boundaries that still speak
    /// dictionaries (solver assignments, trace records).
    var dictionary: [String: Value] {
        Dictionary(uniqueKeysWithValues: entries.map {
            (NameInterner.name(for: $0.id), $0.value)
        })
    }

    /// Where `id` sits in the entries, or nil. Ids are
    /// unique in the list (`set` replaces), so scan
    /// order is not semantic; the most recent bindings
    /// (binders, parameters) sit at the end and are the
    /// reads successor generation repeats (slice 128).
    /// The scan reads ids through the buffer pointer:
    /// copying each scanned `Entry` retains its value
    /// (slice 130), and the bounds check per entry was
    /// part of MCCRDT's Environment-read profile
    /// (slice 139). Callers that then read the value
    /// by index borrow it in place instead of copying
    /// it out (the indexed-identifier path).
    func index(ofID id: Int) -> Int? {
        entries.withUnsafeBufferPointer { buffer in
            var index = buffer.count - 1
            while index >= 0 {
                if buffer[index].id == id {
                    return index
                }
                index -= 1
            }
            return nil
        }
    }

    func value(forID id: Int) -> Value? {
        guard let index = index(ofID: id) else {
            return nil
        }
        return entries[index].value
    }

    // The value is borrowed (slice 157): binder
    // and call paths install a domain element or
    // argument they already hold, and copying it
    // into the parameter retained its buffers
    // only for the entry store to retain them
    // again and the parameter copy to release.
    mutating func set(
        _ value: borrowing Value?, forID id: Int
    ) {
        switch value {
        case .some(let wrapped):
            if let index = index(ofID: id) {
                // Through the mutable buffer: the
                // bounds and exclusivity checks per
                // binder/parameter write were part
                // of the remaining-timeout
                // profiles (slice 161).
                entries.withUnsafeMutableBufferPointer {
                    $0[index].value = copy wrapped
                }
            } else {
                entries.append(
                    Entry(id: id, value: copy wrapped))
            }
        case .none:
            if let index = index(ofID: id) {
                entries.remove(at: index)
            }
        }
    }

    /// Trail-based scoping (thirty-third slice): the
    /// evaluator threads one environment by `inout` and
    /// restores bindings on scope exit instead of copying
    /// the environment per operator call / binder scope —
    /// a copy retains every entry's value, and the first
    /// write copy-on-writes the entry array. `savedValues`
    /// snapshots the current bindings for `ids` (nil where
    /// unbound); `restore` puts them back, removing names
    /// that were unbound. Callers pair them with `defer` so
    /// a throw restores too.
    func savedValues(forIDs ids: [Int]) -> [(id: Int, value: Value?)] {
        ids.map { (id: $0, value: value(forID: $0)) }
    }

    /// `savedValues` for bindings about to be installed,
    /// without mapping them to an id array first: an
    /// operator call built two such arrays per call
    /// (slice 128).
    func savedValues(
        forBindings bindings: [(id: Int, value: Value)]
    ) -> [(id: Int, value: Value?)] {
        bindings.map { (id: $0.id, value: value(forID: $0.id)) }
    }

    mutating func restore(_ saved: [(id: Int, value: Value?)]) {
        for index in saved.indices {
            set(saved[index].value, forID: saved[index].id)
        }
    }

    /// One scoped binding, located once: a binder loop
    /// rebinds through the token instead of rescanning
    /// the entries per element, and an operator call
    /// installs its bindings in the same pass that
    /// saves the previous ones instead of scanning
    /// three times (save, install, restore) per
    /// binding (slice 132). `index` is where the entry
    /// sits, or where it will be appended; a scope
    /// that reshapes the entries underneath falls back
    /// to the by-id scan, so the token is an
    /// optimisation, never a semantic commitment.
    struct Binding {
        let id: Int
        let index: Int
        let previous: Value?
    }

    func binding(forID id: Int) -> Binding {
        if let index = index(ofID: id) {
            return Binding(
                id: id, index: index,
                previous: entries[index].value)
        }
        return Binding(
            id: id, index: entries.count, previous: nil)
    }

    mutating func set(
        _ value: borrowing Value?, for binding: Binding
    ) {
        switch value {
        case .some(let wrapped):
            if binding.index < entries.count,
               entries[binding.index].id == binding.id {
                entries.withUnsafeMutableBufferPointer {
                    $0[binding.index].value = copy wrapped
                }
                return
            }
            if binding.index == entries.count,
               !entries.contains(
                   where: { $0.id == binding.id }) {
                entries.append(Entry(
                    id: binding.id, value: copy wrapped))
                return
            }
            set(copy wrapped, forID: binding.id)
        case .none:
            if binding.index < entries.count,
               entries[binding.index].id == binding.id {
                entries.remove(at: binding.index)
                return
            }
            set(nil, forID: binding.id)
        }
    }

    mutating func restore(_ binding: Binding) {
        set(binding.previous, for: binding)
    }

    /// Installs bindings left to right (a later
    /// binding of the same name wins, as sequential
    /// `set` did), returning the tokens that restore
    /// the previous state.
    mutating func install(
        _ bindings: [(id: Int, value: Value)]
    ) -> [Binding] {
        var installed: [Binding] = []
        installed.reserveCapacity(bindings.count)
        for index in bindings.indices {
            installed.append(installOne(
                id: bindings[index].id,
                value: bindings[index].value))
        }
        return installed
    }

    /// One install step in a single scan: the token
    /// was just located, so a present entry is
    /// replaced at its index and an absent one
    /// appended, without `set(_:for:)` rescanning
    /// to confirm the absence (slice 141). The
    /// small-arity direct call path installs its
    /// one or two parameters through here without
    /// building token/value arrays (slice 147).
    mutating func installOne(
        id: Int, value: borrowing Value
    ) -> Binding {
        let token = binding(forID: id)
        if token.previous != nil {
            entries.withUnsafeMutableBufferPointer {
                $0[token.index].value = copy value
            }
        } else {
            entries.append(
                Entry(id: id, value: copy value))
        }
        return token
    }

    /// `install` for captured bindings directly:
    /// mapping them to tuples first allocated two
    /// arrays per captured-operator application
    /// (GameOfLife's sc[p] per cell; slice 141).
    mutating func install(
        _ captured: [CapturedValue]
    ) -> [Binding] {
        var installed: [Binding] = []
        installed.reserveCapacity(captured.count)
        for index in captured.indices {
            installed.append(installOne(
                id: captured[index].id,
                value: captured[index].value))
        }
        return installed
    }

    mutating func restoreInstalled(_ bindings: [Binding]) {
        // Reverse order: a duplicated name's earlier
        // token holds the value from before the whole
        // install, the later token the intermediate.
        for binding in bindings.reversed() {
            restore(binding)
        }
    }

    /// Tokens for a binder's names, located once for
    /// the whole loop over its domain.
    func bindings(forIDs ids: [Int]) -> [Binding] {
        ids.map { binding(forID: $0) }
    }

    mutating func restoreBindings(_ bindings: [Binding]) {
        for binding in bindings.reversed() {
            restore(binding)
        }
    }

    /// This environment with a state's variables bound, built
    /// in one entry-array pass: the checker builds one per
    /// successor evaluation, and going through `set` per
    /// variable rescanned the entries and copy-on-wrote the
    /// shared constant buffer on the first append. A variable
    /// shadowing a constant replaces its entry, as `set` did.
    func withState(
        _ state: borrowing [Value], variableIDs: borrowing [Int]
    ) -> Environment {
        var entries = entries
        entries.reserveCapacity(entries.count + state.count)
        for position in state.indices {
            let id = variableIDs[position]
            if let index = entries.indices.first(
                where: { entries[$0].id == id }) {
                entries[index].value = state[position]
            } else {
                entries.append(Entry(id: id, value: state[position]))
            }
        }
        var environment = Environment()
        environment.entries = entries
        return environment
    }

    subscript(name: String) -> Value? {
        get { value(forID: NameInterner.id(for: name)) }
        set { set(newValue, forID: NameInterner.id(for: name)) }
    }
}

extension Environment: ExpressibleByDictionaryLiteral {
    init(dictionaryLiteral elements: (String, Value)...) {
        self.init()
        for (name, value) in elements {
            self[name] = value
        }
    }
}

/// The operators in scope during evaluation, keyed by interned
/// name id. Unlike the environment this is a dictionary:
/// a model can declare many operators, and a call site reads
/// exactly one by the id its expression already carries.
/// Operator arguments (`f(_)`) bind by name during a call, so
/// the table is mutable; copying it for a call shares the
/// dictionary buffer until a binding is added, as before.
/// One operator, boxed so the evaluator's per-call lookup
/// retains a single reference instead of copying the
/// `AnalyzedOperator` (its strings, parameter array, and
/// expression tree) out of the table. The value is
/// immutable; a table copy shares boxes, and rebinding a
/// name installs a fresh box, so copies never alias a
/// mutation.
final class OperatorBox: @unchecked Sendable {
    let value: AnalyzedOperator
    /// Operator-parameter arities by interned id: the
    /// call path asked `operatorParameters[name]` per
    /// parameter, hashing the name into a dictionary
    /// that is usually empty (slice 132). The boxed
    /// value is immutable, so this is decided once.
    let operatorParameterArities: [Int: Int]
    /// Parameter count, decided once: the mention walk
    /// asked `value.parameters.count` per definition
    /// node, copying the operator out of the table
    /// (slice 135).
    let parameterCount: Int
    /// Whether the definition body is a function
    /// constructor, decided once: the call path asks
    /// this of every identifier/call argument (a lazy
    /// constructor argument stays unevaluated), and
    /// answering it copied the whole operator out of
    /// the table after re-interning the argument's
    /// name (slice 139).
    let isFunctionConstructorDefinition: Bool
    /// Whether the definition body is a lazy
    /// function form, decided once for the
    /// slot shape below (slice 148).
    let isLazyFunctionForm: Bool
    /// This box binds a lazy function-constructor
    /// argument, with the captures from where the
    /// constructor was written already inside: the
    /// call path passes such a box onward as-is
    /// instead of re-capturing in the passing scope
    /// (slice 141). A LET binding's box is not one:
    /// its captures deliberately leave the LET
    /// names dynamic, so passing it as an argument
    /// still captures them at the passing scope.
    let isLazyConstructorArgument: Bool
    /// Call-path fields decided once: reading them
    /// through `value` copies the operator struct
    /// (its strings, parameter array, and expression
    /// tree) at every call, and the remaining-timeout
    /// profiles put that copy traffic beside
    /// retain/release (slice 143). The boxed value
    /// is immutable, so these never go stale.
    let expression: Expr
    let returnType: ValueType
    /// Whether `normalized(_:as:)` returns a
    /// result of this return type unchanged
    /// (the scalar types), decided once: every
    /// operator call normalised through the
    /// declared type, copying the result value
    /// and the type per call (slice 153).
    let returnTypeIsScalar: Bool
    /// Whether every parameter type is scalar,
    /// decided once for the same reason: the
    /// direct call path normalised each
    /// argument through its declared type per
    /// call (slice 154).
    let parameterTypesAreScalar: Bool
    let parameterIDs: [Int]
    let parameterTypes: [ValueType]
    let hasCaptures: Bool
    /// The remaining call-path fields, cached for
    /// the same reason (slice 144): the general
    /// call path mapped `box.value`'s captured
    /// bindings and zipped its parameters per
    /// call, the lazy-constructor application
    /// installed `box.value`'s captures per
    /// neighbour point, and identifier reads
    /// asked `box.value.cacheFirstValue` -- each
    /// copying the whole operator struct (its
    /// strings, arrays, and expression tree) out
    /// of the box, which the GameOfLife profile
    /// put among the retain callers.
    let parameters: [AnalyzedParameter]
    let capturedEnvironment: [CapturedValue]
    let capturedOperators: [CapturedOperator]
    let cacheFirstValue: Bool
    /// Memoised value of a closed constant operator
    /// (EWD998ChanID's RingOfNodes, a CHOOSE over 3,125
    /// functions, read repeatedly while solving Init):
    /// eligibility is decided once by the evaluator
    /// (pure, closed over constants), then the first
    /// successful evaluation is kept. Guarded by the
    /// lock because parallel workers share boxes.
    /// The memoisation lock, inline in the box:
    /// a separate lock object allocated per box,
    /// and LET / lazy-constructor boxes are built
    /// per successor in the timeout models
    /// (slice 145). WASI has one thread, so there
    /// it is a no-op, as in `CoreLock`.
    #if !os(WASI)
    private var mutex = pthread_mutex_t()
    #endif
    private var cachedConstantValue: Value?
    private var constantEligibility: Bool?
    /// Memoised pure operator calls by argument values
    /// (TransitiveClosure's TC1(R), read repeatedly for
    /// one R), with eligibility decided once.
    private var callCache: [[Value]: Value] = [:]
    private var callEligibility: Bool?
    /// Adaptive memoisation (slice 143): a cache
    /// whose lookups only miss costs its key
    /// hashing / fingerprinting on every call and
    /// saves nothing -- GameOfLife's `score(p)`
    /// runs once per cell per state, so its state
    /// memo fingerprinted the whole grid per call
    /// and never hit. After a run of misses with
    /// no hit the box disables that cache for
    /// good; a hit resets the run, so the temporal
    /// pattern the caches were built for (the
    /// second call in the same state) never
    /// accumulates one. Correctness never depends
    /// on either cache, so disabling is always
    /// safe.
    private var callMissesSinceHit = 0
    private var stateMemoMissesSinceHit = 0
    private static let memoMissLimit = 512
    /// Both memoisation caches are known disabled
    /// (call eligibility false and the state-memo
    /// plan ineligible), readable without the box
    /// lock: `memoEligibility()` is asked at every
    /// operator call, and once adaptive
    /// memoisation has disabled both caches -- the
    /// steady state of GameOfLife's `score(p)` and
    /// MCCRDT's `Max`/`Min` -- the lock round trip
    /// per call bought nothing (slice 147). The
    /// flag is only an optimisation hint: a stale
    /// false takes the locked path, and true is
    /// stored under the lock only after both
    /// fields say disabled, so a reader that sees
    /// true needs no field. WASI has one thread,
    /// so there it is a plain Bool.
    #if canImport(Synchronization) && !os(WASI)
    private let memoDisabled = Atomic<Bool>(false)
    #else
    private var memoDisabled = false
    #endif

    /// A cached constant value has been
    /// stored, readable without the box lock
    /// (slice 148): `cachedValue()` is asked
    /// at every parameterless identifier read,
    /// and a definition that never caches
    /// (its value depends on state) paid the
    /// lock round trip per read for a nil.
    /// The flag is only a hint: a stale false
    /// reads as no cache and the caller
    /// evaluates and stores again, as a
    /// parallel first read already could.
    #if canImport(Synchronization) && !os(WASI)
    private let hasCachedValue = Atomic<Bool>(false)
    #else
    private var hasCachedValue = false
    #endif

    private func memoIsDisabled() -> Bool {
        #if canImport(Synchronization) && !os(WASI)
        memoDisabled.load(ordering: .relaxed)
        #else
        memoDisabled
        #endif
    }

    private func markMemoDisabled() {
        #if canImport(Synchronization) && !os(WASI)
        memoDisabled.store(true, ordering: .relaxed)
        #else
        memoDisabled = true
        #endif
    }
    /// Free names the memoised value depends on, with
    /// the constant value each must read as (nil for a
    /// definition name, which must be unbound in the
    /// environment). The evaluator resolves a definition
    /// body's free names in the caller's environment, so
    /// a binder shadowing a constant the body reads
    /// would poison the cache if the first evaluation
    /// happened under it, and a cached value would
    /// wrongly override the binder on later reads. The
    /// cache is only read or stored when the
    /// environment is clean for these names.
    private var constantRelevantNames: [(id: Int, constant: Value?)]?
    private var callRelevantNames: [(id: Int, constant: Value?)]?
    /// State-dependent memoisation (slice 136): a
    /// parameterised pure operator whose body reads
    /// state memoises by argument values
    /// plus the environment values of every free name
    /// the body transitively reads. The plan is those
    /// names with the definition box each resolved to
    /// when the plan was made; a call whose table
    /// resolves one differently (a LET shadow) does not
    /// use the cache. A stored nil plan marks an
    /// ineligible operator. The cache itself is keyed
    /// by the 128-bit memo fingerprint and cleared
    /// whole at a cap: hits are temporal (the second
    /// call in the same state), so a generation clear
    /// keeps them while bounding memory over a long
    /// search.
    private var stateMemoPlan:
        [(id: Int, box: ObjectIdentifier?)]??
    private var stateMemoCache: [StateFingerprint: Value] = [:]

    init(
        _ value: AnalyzedOperator,
        isLazyConstructorArgument: Bool = false
    ) {
        self.value = value
        self.isLazyConstructorArgument =
            isLazyConstructorArgument
        parameterCount = value.parameters.count
        if case .functionConstructor = value.expression.kind {
            isFunctionConstructorDefinition = true
        } else {
            isFunctionConstructorDefinition = false
        }
        isLazyFunctionForm =
            value.expression.kind.isLazyFunctionForm
        operatorParameterArities =
            value.operatorParameters.isEmpty
            ? [:]
            : Dictionary(
                uniqueKeysWithValues:
                    value.operatorParameters.map {
                        (NameInterner.id(for: $0.key), $0.value)
                    })
        expression = value.expression
        returnType = value.returnType
        returnTypeIsScalar = value.returnType.isScalar
        parameterTypesAreScalar = value.parameters
            .allSatisfy { $0.type.isScalar }
        parameterIDs = value.parameters.isEmpty
            ? [] : value.parameters.map(\.nameID)
        parameterTypes = value.parameters.isEmpty
            ? [] : value.parameters.map(\.type)
        hasCaptures = !value.capturedOperators.isEmpty
            || !value.capturedEnvironment.isEmpty
        parameters = value.parameters
        capturedEnvironment = value.capturedEnvironment
        capturedOperators = value.capturedOperators
        cacheFirstValue = value.cacheFirstValue
        #if !os(WASI)
        pthread_mutex_init(&mutex, nil)
        #endif
    }

    private func lockBox() {
        #if !os(WASI)
        pthread_mutex_lock(&mutex)
        #endif
    }

    private func unlockBox() {
        #if !os(WASI)
        pthread_mutex_unlock(&mutex)
        #endif
    }

    deinit {
        #if !os(WASI)
        pthread_mutex_destroy(&mutex)
        #endif
    }

    func cachedValue() -> Value? {
        #if canImport(Synchronization) && !os(WASI)
        guard hasCachedValue.load(ordering: .relaxed)
        else { return nil }
        #else
        guard hasCachedValue else { return nil }
        #endif
        lockBox()
        defer { unlockBox() }
        return cachedConstantValue
    }

    func storeCachedValue(_ value: Value) {
        lockBox()
        cachedConstantValue = value
        #if canImport(Synchronization) && !os(WASI)
        hasCachedValue.store(true, ordering: .relaxed)
        #else
        hasCachedValue = true
        #endif
        unlockBox()
    }

    func eligibility() -> Bool? {
        lockBox()
        defer { unlockBox() }
        return constantEligibility
    }

    func storeEligibility(_ eligible: Bool) {
        lockBox()
        defer { unlockBox() }
        constantEligibility = eligible
    }

    func cachedCallValue(arguments: [Value]) -> Value? {
        lockBox()
        defer { unlockBox() }
        if let cached = callCache[arguments] {
            callMissesSinceHit = 0
            return cached
        }
        callMissesSinceHit += 1
        if callMissesSinceHit >= OperatorBox.memoMissLimit {
            callEligibility = false
            callCache.removeAll()
        }
        return nil
    }

    func storeCallValue(arguments: [Value], value: Value) {
        lockBox()
        defer { unlockBox() }
        if callEligibility == false { return }
        if callCache.count < 100_000 {
            callCache[arguments] = value
        }
    }

    /// Both memoisation eligibility answers under one
    /// lock acquisition: the call path asked them
    /// separately, two lock round trips per operator
    /// call (slice 139).
    func memoEligibility()
        -> (call: Bool?, stateMemoIneligible: Bool)
    {
        if memoIsDisabled() {
            return (false, true)
        }
        lockBox()
        defer { unlockBox() }
        let ineligible: Bool =
            if case .some(nil) = stateMemoPlan {
                true
            } else {
                false
            }
        if callEligibility == false, ineligible {
            markMemoDisabled()
        }
        return (callEligibility, ineligible)
    }

    func callEligibilityValue() -> Bool? {
        lockBox()
        defer { unlockBox() }
        return callEligibility
    }

    func storeCallEligibility(_ eligible: Bool) {
        lockBox()
        defer { unlockBox() }
        callEligibility = eligible
    }

    func relevantNames(
        call: Bool
    ) -> [(id: Int, constant: Value?)]? {
        lockBox()
        defer { unlockBox() }
        return call ? callRelevantNames : constantRelevantNames
    }

    func storeRelevantNames(
        _ names: [(id: Int, constant: Value?)], call: Bool
    ) {
        lockBox()
        defer { unlockBox() }
        if call {
            callRelevantNames = names
        } else {
            constantRelevantNames = names
        }
    }

    /// The stored state-memo plan: outer nil when not
    /// yet decided, inner nil when ineligible.
    func storedStateMemoPlan()
        -> [(id: Int, box: ObjectIdentifier?)]??
    {
        lockBox()
        defer { unlockBox() }
        return stateMemoPlan
    }

    func storeStateMemoPlan(
        _ plan: [(id: Int, box: ObjectIdentifier?)]?
    ) {
        lockBox()
        defer { unlockBox() }
        stateMemoPlan = plan
    }

    func cachedStateMemoValue(
        fingerprint: StateFingerprint
    ) -> Value? {
        lockBox()
        defer { unlockBox() }
        if let cached = stateMemoCache[fingerprint] {
            stateMemoMissesSinceHit = 0
            return cached
        }
        stateMemoMissesSinceHit += 1
        if stateMemoMissesSinceHit
            >= OperatorBox.memoMissLimit
        {
            stateMemoPlan = .some(nil)
            stateMemoCache.removeAll()
        }
        return nil
    }

    func storeStateMemoValue(
        fingerprint: StateFingerprint, value: Value
    ) {
        lockBox()
        defer { unlockBox() }
        if case .some(nil) = stateMemoPlan { return }
        if stateMemoCache.count >= 16_384 {
            stateMemoCache.removeAll(keepingCapacity: true)
        }
        stateMemoCache[fingerprint] = value
    }
}

/// A box's address as a word, for the
/// fingerprint and cache hashes that key on
/// box identity within the process:
/// `ObjectIdentifier.hashValue` runs the
/// seeded identity hash per install/restore
/// and per LET-box lookup, and both profiles
/// put that beside retain/release
/// (slice 146). The address is only ever
/// mixed, never dereferenced, and entries
/// retain their boxes, so a live entry's
/// word cannot be recycled by another box.
func boxAddressWord(_ box: OperatorBox) -> UInt64 {
    UInt64(bitPattern: Int64(Int(bitPattern:
        Unmanaged.passUnretained(box).toOpaque())))
}

struct OperatorTable: Sendable {
    /// Open-addressing slots keyed by interned id: a
    /// dictionary lookup SipHashes the id on every
    /// operator call, and Hasher seeding/finalising was
    /// a visible slice of every remaining-timeout
    /// profile (slice 131). Ids are small non-negative
    /// integers, so a multiplicative scramble and
    /// linear probing over a power-of-two slot array
    /// decide the same lookups without hashing.
    /// Slot id -1 is empty, -2 a removal tombstone.
    /// Each slot also carries the box's shape
    /// fields (slice 148): the call-argument
    /// and index paths asked them of every
    /// identifier/call argument, retaining the
    /// box (and, for a plain identifier,
    /// copying its environment value) only to
    /// decide the argument was not a lazy
    /// constructor. Reading the shape through
    /// the buffer retains nothing.
    private var slots: [(
        id: Int, box: OperatorBox?, shape: Int
    )] = []

    /// The packed slot shape: parameter count
    /// above three flag bits.
    private static func shape(of box: OperatorBox) -> Int {
        (box.parameterCount << 3)
            | (box.isFunctionConstructorDefinition
                ? 4 : 0)
            | (box.isLazyConstructorArgument ? 2 : 0)
            | (box.isLazyFunctionForm ? 1 : 0)
    }
    private var count = 0
    private var usedSlots = 0
    /// Names bound to constant values in the evaluation
    /// environment, for closed-constant memoisation.
    /// Nil where the table's creator did not say, which
    /// disables memoisation.
    var constantNames: Set<String>? {
        didSet { hasConstantNames = constantNames != nil }
    }
    /// `constantNames != nil` without retaining the
    /// set at every evaluation (slice 142).
    private(set) var hasConstantNames = false
    /// The constant values behind `constantNames`, so
    /// memoisation can tell a constant read from a
    /// binder shadowing the constant's name.
    var constantValues: [String: TLASwift.Value]?
    /// The predicate solver's mention cache, shared by
    /// every copy of this table: a solver is built per
    /// successor, and its per-solver cache recomputed
    /// every definition's target mentions from scratch
    /// in every state (slice 135). Entries are keyed
    /// by definition box, variables, primed mode, and
    /// this table's fingerprint, so a copy whose
    /// bindings diverge (LET registration, captured
    /// operators) never reads another copy's entries.
    let mentionsCache = PredicateSolver.MentionsCache()

    /// A 128-bit mix of the bound names and their
    /// operator boxes: two tables with the same
    /// fingerprint resolve every definition reference
    /// to the same box, up to the same collision risk
    /// the state fingerprint store documents.
    /// Maintained incrementally (slice 138): the
    /// solver asked for it at every solve and the
    /// rescan of every slot was a visible slice of
    /// the remaining-timeout profiles. Each binding
    /// contributes an entry mix XORed in on install
    /// and out on removal or replacement, so the
    /// value depends only on the bindings -- not on
    /// insertion order, slot layout, or growth --
    /// and trail restore returns to the saved value.
    private var fingerprintFirst: UInt64 = 0xcbf2_9ce4_8422_2325
    private var fingerprintSecond: UInt64 = 0x8422_2325_cbf2_9ce4

    func fingerprint() -> (UInt64, UInt64) {
        (fingerprintFirst, fingerprintSecond)
    }

    private static func entryMix(
        id: Int, box: OperatorBox
    ) -> (UInt64, UInt64) {
        // splitmix64 finalisers over the id and the
        // box identity, in two independent lanes.
        var first = UInt64(bitPattern: Int64(id))
            &+ 0x9e37_79b9_7f4a_7c15
        first = (first ^ (first >> 30))
            &* 0xbf58_476d_1ce4_e5b9
        first = (first ^ (first >> 27))
            &* 0x94d0_49bb_1331_11eb
        first ^= first >> 31
        // The box lane is seeded with the id lane
        // before finalising, so a binding's mix
        // depends on the name and the box
        // together: crossing the lanes after two
        // independent finalisers left the XOR over
        // bindings unchanged when two names
        // swapped boxes, which Slice146Tests
        // caught -- the mentions cache keyed on
        // this fingerprint could have served one
        // binding arrangement's entries to the
        // swapped one (slice 146).
        var second = (boxAddressWord(box) ^ first)
            &+ 0x9e37_79b9_7f4a_7c15
        second = (second ^ (second >> 30))
            &* 0xbf58_476d_1ce4_e5b9
        second = (second ^ (second >> 27))
            &* 0x94d0_49bb_1331_11eb
        second ^= second >> 31
        return (
            first ^ (second &<< 17 | second &>> 47),
            second ^ (first &<< 29 | first &>> 35))
    }

    private mutating func toggleFingerprint(
        id: Int, box: OperatorBox
    ) {
        let mix = OperatorTable.entryMix(id: id, box: box)
        fingerprintFirst ^= mix.0
        fingerprintSecond ^= mix.1
    }

    init() {}

    init(_ operators: [AnalyzedOperator]) {
        reserveCapacity(forCount: operators.count)
        for analyzedOperator in operators {
            setBox(
                OperatorBox(analyzedOperator),
                forID: NameInterner.id(for: analyzedOperator.name))
        }
    }

    init(_ dictionary: [String: AnalyzedOperator]) {
        reserveCapacity(forCount: dictionary.count)
        for (name, analyzedOperator) in dictionary {
            setBox(
                OperatorBox(analyzedOperator),
                forID: NameInterner.id(for: name))
        }
    }

    private mutating func reserveCapacity(forCount expected: Int) {
        var capacity = 16
        while expected * 10 > capacity * 7 {
            capacity *= 2
        }
        slots = Array(
            repeating: (id: -1, box: nil, shape: 0),
            count: capacity)
    }

    private func slotIndex(forID id: Int) -> Int? {
        guard !slots.isEmpty else { return nil }
        // Through the buffer pointer: the bounds
        // check and tuple projection per probe
        // were part of every operator call's
        // lookup (slice 146), as on
        // `Environment.index` (slice 139).
        return slots.withUnsafeBufferPointer { buffer in
            let mask = buffer.count - 1
            var index = Int(
                (UInt64(bitPattern: Int64(id))
                    &* 0x9e37_79b9_7f4a_7c15) >> 32) & mask
            while true {
                let slotID = buffer[index].id
                if slotID == id { return index }
                if slotID == -1 { return nil }
                index = (index + 1) & mask
            }
        }
    }

    mutating func setBox(
        _ box: OperatorBox?, forID id: Int
    ) {
        _ = replaceBox(box, forID: id)
    }

    /// `setBox` returning the previous binding, so
    /// install saves and installs in one slot scan
    /// instead of looking the name up twice
    /// (slice 141).
    @discardableResult
    mutating func replaceBox(
        _ box: OperatorBox?, forID id: Int
    ) -> OperatorBox? {
        if slots.isEmpty {
            reserveCapacity(forCount: 1)
        }
        if let index = slotIndex(forID: id) {
            let previous = slots[index].box
            if let previous {
                toggleFingerprint(id: id, box: previous)
            }
            if box == nil {
                slots.withUnsafeMutableBufferPointer {
                    $0[index] = (
                        id: -2, box: nil, shape: 0)
                }
                count -= 1
            } else {
                // Through the mutable buffer, as
                // on Environment's token write:
                // LET/captured install and restore
                // rewrite a slot per application
                // (slice 161).
                let shape = OperatorTable.shape(of: box!)
                slots.withUnsafeMutableBufferPointer {
                    $0[index].box = box
                    $0[index].shape = shape
                }
                toggleFingerprint(id: id, box: box!)
            }
            return previous
        }
        guard let box else { return nil }
        if (usedSlots + 1) * 10 > slots.count * 7 {
            grow()
        }
        let mask = slots.count - 1
        var index = Int(
            (UInt64(bitPattern: Int64(id))
                &* 0x9e37_79b9_7f4a_7c15) >> 32) & mask
        while slots[index].id >= 0 {
            index = (index + 1) & mask
        }
        if slots[index].id == -1 {
            usedSlots += 1
        }
        slots[index] = (
            id: id, box: box,
            shape: OperatorTable.shape(of: box))
        toggleFingerprint(id: id, box: box)
        count += 1
        return nil
    }

    private mutating func grow() {
        let old = slots
        slots = Array(
            repeating: (id: -1, box: nil, shape: 0),
            count: max(16, old.count * 2))
        usedSlots = 0
        count = 0
        // Reinsertion toggles each binding back in;
        // reset to the seeds so growth alone does not
        // change the fingerprint.
        fingerprintFirst = 0xcbf2_9ce4_8422_2325
        fingerprintSecond = 0x8422_2325_cbf2_9ce4
        for slot in old where slot.id >= 0 {
            setBox(slot.box, forID: slot.id)
        }
    }

    /// A bloom of the bound operator names, for the
    /// predicate solver's mention-walk pruning: a
    /// subtree reading no target, tracked, or operator
    /// name cannot mention a target or expand a
    /// definition (slice 133).
    var nameBloom: UInt64 {
        var bloom: UInt64 = 0
        for slot in slots where slot.id >= 0 {
            bloom |= Expr.nameBloomBit(forID: slot.id)
        }
        return bloom
    }

    /// Presence without copying the operator out of the table:
    /// the identifier path asks this per read, and an
    /// `AnalyzedOperator` copy retains its strings, parameter
    /// array, and expression tree.
    func contains(id: Int) -> Bool { slotIndex(forID: id) != nil }

    func contains(name: String) -> Bool {
        contains(id: NameInterner.id(for: name))
    }

    /// The boxed operator for `id`: one retain, no field
    /// copies. The evaluator's call and identifier paths use
    /// this; colder code reads through the subscript.
    func box(id: Int) -> OperatorBox? {
        guard let index = slotIndex(forID: id) else { return nil }
        return slots[index].box
    }

    func box(name: String) -> OperatorBox? {
        box(id: NameInterner.id(for: name))
    }

    /// The shape fields of the box bound to
    /// `id`, without retaining it (slice 148):
    /// nil where no operator is bound.
    func boxShape(id: Int) -> (
        parameterCount: Int,
        isFunctionConstructorDefinition: Bool,
        isLazyConstructorArgument: Bool,
        isLazyFunctionForm: Bool
    )? {
        guard let index = slotIndex(forID: id)
        else { return nil }
        return slots.withUnsafeBufferPointer { buffer in
            let shape = buffer[index].shape
            return (
                parameterCount: shape >> 3,
                isFunctionConstructorDefinition:
                    shape & 4 != 0,
                isLazyConstructorArgument:
                    shape & 2 != 0,
                isLazyFunctionForm: shape & 1 != 0)
        }
    }

    subscript(id: Int) -> AnalyzedOperator? {
        get { box(id: id)?.value }
        set { setBox(newValue.map { OperatorBox($0) }, forID: id) }
    }

    /// Trail-based scoping, as on `Environment`: snapshot
    /// the bindings for `ids`, restore them on scope exit.
    func savedOperators(
        forIDs ids: [Int]
    ) -> [(id: Int, value: OperatorBox?)] {
        ids.map { (id: $0, value: box(id: $0)) }
    }

    /// `savedOperators` for bindings about to be
    /// installed, as `Environment.savedValues(forBindings:)`.
    func savedOperators(
        forBindings bindings: [(id: Int, value: AnalyzedOperator)]
    ) -> [(id: Int, value: OperatorBox?)] {
        bindings.map { (id: $0.id, value: box(id: $0.id)) }
    }

    mutating func restore(
        _ saved: [(id: Int, value: OperatorBox?)]
    ) {
        for entry in saved {
            setBox(entry.value, forID: entry.id)
        }
    }

    /// Installs boxes left to right in the pass that
    /// saves the previous bindings, as
    /// `Environment.install` does (slice 132).
    /// Captured operators install their existing box,
    /// so no fresh box is allocated per call and its
    /// memoised value survives.
    struct Binding {
        let id: Int
        let previous: OperatorBox?
    }

    mutating func install(
        _ bindings: [(id: Int, box: OperatorBox)]
    ) -> [Binding] {
        var installed: [Binding] = []
        installed.reserveCapacity(bindings.count)
        for binding in bindings {
            installed.append(Binding(
                id: binding.id,
                previous: replaceBox(
                    binding.box, forID: binding.id)))
        }
        return installed
    }

    /// `install` for captured bindings directly, as
    /// on `Environment` (slice 141).
    mutating func install(
        _ captured: [CapturedOperator]
    ) -> [Binding] {
        var installed: [Binding] = []
        installed.reserveCapacity(captured.count)
        for entry in captured {
            installed.append(Binding(
                id: entry.id,
                previous: replaceBox(
                    entry.box, forID: entry.id)))
        }
        return installed
    }

    mutating func restoreInstalled(_ bindings: [Binding]) {
        for binding in bindings.reversed() {
            setBox(binding.previous, forID: binding.id)
        }
    }

    subscript(name: String) -> AnalyzedOperator? {
        get { box(name: name)?.value }
        set {
            setBox(
                newValue.map { OperatorBox($0) },
                forID: NameInterner.id(for: name))
        }
    }
}

extension OperatorTable: ExpressibleByDictionaryLiteral {
    init(
        dictionaryLiteral elements: (String, AnalyzedOperator)...
    ) {
        self.init()
        for (name, analyzedOperator) in elements {
            self[name] = analyzedOperator
        }
    }
}
