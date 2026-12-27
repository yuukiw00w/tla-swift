# TODO

tla-swift is a Swift port of the idea behind
[tla-ts](https://github.com/aidenybai/tla-ts): write a model in the host
language (here Swift instead of TypeScript), transpile it to TLA+, and model
check it. The long-term goal is parity with tla-ts, which is itself a
transpiler plus a reimplementation of TLC and TLAPM. That is a very large
surface (the original core is roughly 474k LOC), so this list is the map and
we walk it in small, test-first steps.

## How we work (t_wada style)

- Keep this TODO list current. Pick the smallest next item.
- Turn it into a test list, write a failing test first (Red), make it pass
  with the simplest implementation (Green, fake it if that is honest), then
  refactor. Triangulate with more examples before generalising.
- Check items off here as they land. Undecided specifications stay as TODO
  items instead of being guessed.
- Commit in small, meaningful units, only when tests pass.

## First vertical slice (this round)

- [x] Package skeleton: swift-tools 6.4, library `TLASwift`, executable
      `tla`, Swift Testing tests, no external dependencies
- [x] Test list for the counter example from the tla-ts README
- [x] `compile(source:moduleName:)` for the Swift subset below, emitting a
      TLA+ module in the same shape as the tla-ts README example
      (MODULE / EXTENDS / VARIABLES / vars / Init / actions with UNCHANGED /
      Next / Spec / invariants)
  - [x] State: top-level `var count = 0` with Int / Bool / String literal
        initial values, optional type annotation
  - [x] Constants: top-level `let limit = 3`
  - [x] Actions: `func increment() { count += 1 }`, `-=`, `=`, several
        statements (sequential semantics via substitution)
  - [x] `if` / `else` in actions as enabling conditions (guards), including
        the guard-only form `if count < 3 { count += 1 }`
  - [x] Invariants: `func small() -> Bool { count < 3 }`, also with `return`
  - [x] Expressions: identifiers, Int / Bool / String literals, `+ - *`,
        `< <= > >= == !=`, `&& || !`, parentheses, unary minus
  - [x] Comments (`//` and nested `/* */`) and optional semicolons
- [x] `check(source:moduleName:maxStates:)` BFS model checker
  - [x] Violation result: invariant name, counterexample trace (action names
        and states), explored state count
  - [x] Honest bounded result: reaching `maxStates` is reported as
        "no violation within the bound", distinct from an exhausted
        (fully explored) state space
  - [x] Typed errors (`TLAError`) with line numbers for parse errors
- [x] CLI `tla counter.swift`: prints the TLA+ module and the check result
  - [x] Exit codes: 0 = no violation (within bound or exhausted),
        1 = violation, 2 = usage / parse / IO error
  - [x] `--help`, `--max-states N`
  - [x] Module name from file name (`counter.swift` -> `Counter`,
        `counter.tla.swift` -> `Counter`)
- [x] `Examples/counter.swift` plus a guarded, non-violating example
- [x] README (honest supported / unsupported scope, credit to tla-ts) and
      MIT LICENSE
- [x] Verify on Linux (VM) and macOS (Mac mini): `swift test` green on both,
      CLI run shows the `increment` x3 counterexample with exit code 1

## Second slice: parameters, bounds, guards

Test list, from the tla-ts "types and bounds" and "state and actions" docs:

- [x] `docs/modeling.md`: the common IR is canonical, with a source
      frontend (top-level declarations, implemented) and a result-builder
      DSL frontend (designed); bounds table, guard semantics
- [x] Action parameters `func deposit(amount: Int)`, also `_ amount` and
      `by amount` label forms; type annotation required, no defaults
  - [x] Compile: `deposit(amount) == balance' = balance + amount`,
        `Next == \E amount \in -3..3 : deposit(amount)`
  - [x] Domains: Int -3..3, Bool `BOOLEAN`, String `{"", "a", "b"}`;
        several parameters enumerate every combination
  - [x] Check: nondeterministic calls over the domain; trace shows the call
        with argument values, e.g. `deposit(amount: -3)`
  - [x] Name collisions: parameter vs. state variable / constant / function
        / sibling parameter is a semantic error; the same parameter name in
        different actions is kept as-is; assigning to a parameter errors;
        invariants take no parameters
- [x] Guards and early `return` as enabling conditions (disabled, not
      stuttering): `guard amount > 0 else { return }`,
      `if amount <= 0 { return }`, several guards compose, `return` after
      an assignment ends that path
- [x] Bank-transfer example (the tla-ts signboard case): unguarded
      `transfer(amount: Int)` violates `noOverdraft` in one step with
      `amount = -3`; the guarded version exhausts with no violation
- [x] README supported-scope update; verify on Linux and macOS
      (52 tests green on both; bank-transfer CLI exit 1 / guarded exit 0)

## Third slice: enums and switch (source frontend)

User decision (2026-12-20): source-frontend parity first; the DSL and
macros below stay future frontends over the same IR. Test list:

- [x] Enum declarations: top-level `enum Account { case alice, bob }`
      (several `case` lines allowed). Raw values and associated values are
      a clear semantic error, not a silent miscompilation
  - [x] State `var owner: Account = .alice`, constants, and assignment
        `owner = .bob`; `.alice` and `Account.alice` spellings, equality
  - [x] Parameter `func transfer(from: Account, amount: Int)`: the domain
        is every case — the Swift analogue of a tla-ts literal union, and
        how a domain is narrowed in the source frontend
  - [x] TLA+ representation follows tla-ts's literal-union output: cases
        are strings, the domain is `{"alice", "bob"}` in `Next`, and a
        case literal prints as `"alice"`. Traces stay Swift-like:
        `transfer(from: .alice, amount: -3)`
  - [x] Errors: unknown case, case of the wrong enum, `.alice` with no
        expected type, duplicate case, empty enum, name collisions
- [x] `switch` in actions, on the existing ActionPath machinery: each case
      is a path with an enabling condition
  - [x] Enum cases, Int / Bool / String literal patterns, several patterns
        per case, `default`
  - [x] Exhaustiveness like the Swift compiler: an enum (or Bool) switch
        missing cases without `default` is a semantic error; Int / String
        switches require `default`
  - [x] `fallthrough` is a clear error; `where` clauses and value-binding
        patterns are not supported yet
- [x] Bank transfer in the tla-ts shape: `enum Account`, `from` / `to`
      parameters, `switch` dispatching to the two balances (dictionaries
      are not supported yet). Unguarded violates `noOverdraft` with a
      negative amount; guarded exhausts. Fixed in ExampleTests
- [x] README / modeling updates (enum narrowing); verify on Linux and
      macOS (68 tests green on both; account bank-transfer CLI exit 1,
      guarded exit 0)

## Fourth slice: dictionaries and optionals (source frontend)

Test list, from the tla-ts bank transfer in its original shape
(`balances[from]`) and its `number | null` pending pattern:

- [x] Dictionary state `var balances: [Account: Int] = [.alice: 2, .bob: 2]`
      (enum keys; String keys too), read `balances[from]` /
      `balances[.alice]`, write `balances[from] -= amount` / `= expr`.
      TLA+ is a function: Init is a record `[alice |-> 2, bob |-> 2]` as
      tla-ts prints an object, update is `EXCEPT ![from] = ...`. Traces
      show Swift-like `[.alice: 5, .bob: -1]`
  - [x] Key domain is total: an enum-keyed dictionary must initialise
        every case exactly once; a String-keyed one's domain is its
        initial keys. Unknown literal keys, and dynamic String keys
        (whose domain is not a subset), are semantic errors. Deviation
        from Swift, documented: the model dictionary is total over its
        key domain, so subscript reads the value type, not an Optional
        (real Swift would need `balances[from, default: 0] -= amount`)
  - [x] Dictionary equality; whole-dictionary assignment. Dictionary
        parameters are not supported (domain explosion) and error
        clearly; nested dictionaries likewise for now
- [x] Optionals: `var pending: Int? = nil`, assignment `= 3` / `= nil`,
      `== nil` / `!= nil`, parameter `amount: Int?` ranging over nil
      plus the Int bounds (tla-ts: a union with null adds null). TLA+
      nil is the model value `Null`, as in tla-ts, declared
      `CONSTANTS Null`
  - [x] `if let value = pending` / `guard let value = pending else
        { return }` bind the unwrapped value; `pending ?? 0` coalesces.
        Force unwrap `!` is a clear error: a model must not crash
- [x] Bank transfer in the full tla-ts shape with `balances[from]`:
      unguarded violates `noOverdraft` with a negative amount, guarded
      exhausts. Fixed in ExampleTests; earlier examples stay
- [x] README / modeling updates; verify on Linux and macOS
      (82 tests green on both; dictionary bank-transfer CLI exit 1,
      guarded exit 0)

## Fifth slice: arrays and sets (source frontend)

Test list, from the tla-ts bounds table (`T[]` is every array up to 3
long), its queue benchmark (`Append` / `Head` / `Tail` / `Len`), and its
error model (an engine-raised error fails the run with a trace):

- [x] Array state `var queue: [Int] = []` / `[1, 2]`: `append(x)`,
      `removeFirst()` as a statement (its return value is not supported;
      read `queue.first` first), subscript read/write `queue[i]`,
      `queue.count`, `queue.isEmpty`, `queue.first` (Optional), equality.
      TLA+ is a sequence: `<<1, 2>>`, `Append`, `Tail`, `Head`, `Len`,
      subscript `queue[i + 1]`
  - [x] A trap is a crash, not a disabled action: out-of-bounds subscript
        and `removeFirst()` on an empty array fail the check with the
        trace to the crashing call, as tla-ts fails a run on an
        engine-raised error. Guarding with `queue.count` / `isEmpty`
        (short-circuit `&&`) is the way to write the safe version
  - [x] Array parameters range over every array up to 3 long (15 for
        `[Bool]`, 400 for `[Int]`), with the tla-ts domain in `Next`:
        `UNION {[1..length -> (BOOLEAN)] : length \in 0..3}`. An action
        whose argument combinations exceed 1,000,000 is a semantic error
        (tla-ts skips the function and reports it; matching that report
        is a TODO item)
- [x] Set state `var seen: Set<Account> = []`: `insert(x)`, `remove(x)`,
      `contains(x)`, `seen.count`, `seen.isEmpty`, equality. TLA+ is a
      set: `seen \cup {x}`, `seen \ {x}`, `x \in seen`, `Cardinality`.
      Set parameters range over every subset when the element domain is
      small (at most 1024 subsets); larger is a clear semantic error
- [x] Examples: a bounded queue (produce/consume, the tla-ts benchmark
      in miniature) and duplicate delivery prevented by a set, each with
      a violating and a guarded version fixed in ExampleTests
- [x] README / modeling updates (bounds table gains array/set rows);
      verify on Linux and macOS (100 tests green on both; bounded-queue
      and duplicate-delivery CLI exit 1, guarded twins exit 0, and a
      crashing model exits 1 with its trace)

## Sixth slice: locals, helpers, computed properties, for-in, struct sugar

Test list, from ordinary Swift model code (a fee computed from an
argument, a total derived from state, "for every account", and the
struct spelling of the counter). Decisions recorded up front:

- A local name must not shadow a top-level declaration, a parameter, or
  an earlier local (the same rule as `if let` bindings and parameters):
  the IR substitutes locals away, so there is no scope for a shadow to
  live in, and silently picking one would miscompile.
- Helpers and computed properties are emitted as TLA+ operators, not
  inlined (tla-ts runs a non-exported helper only when called; the
  meaning is the same, the module stays readable). A helper is pure:
  arguments and constants only, no state. Recursion (direct or mutual)
  is a semantic error. A `-> Bool` function with parameters is a
  helper; without parameters it stays an invariant, as before.
- A computed property is a derived operator, not an invariant, even
  when it returns Bool; an invariant function references it to assert
  it. That keeps `var small: Bool { ... }` from silently becoming a
  proof obligation the Swift code never stated.
- `for` unrolls over a statically enumerable sequence. A dynamic set
  iterates over its element domain in every order (Swift leaves set
  iteration order unspecified, so checking one order could miss a
  violation; permutations are paths, capped). A dynamic array
  unrolls by index against its entry length, capped like a
  `while` loop (ninety-third slice, below).
- One top-level `struct` (plus enum declarations) desugars to the IR:
  stored properties are state, `mutating` methods are actions,
  computed properties and `-> Bool` methods are as above. A struct
  nested in it (or in another nested struct) is held as state
  through a property of the type, desugaring to flat field
  variables (eighty-fifth slice). Several top-level structs and
  mixing a struct with top-level state/actions are clear errors.

- [x] Local `let` / `var` bindings in actions, invariants, helpers, and
      computed properties, substituted so sequential semantics hold;
      assigning to a `let`, a loop variable, or an `if let` binding is
      an error; a binding declared in a branch is out of scope after it
- [x] Pure helper functions called from expressions, with argument
      labels checked; mutual (non-recursive) calls; emitted as TLA+
      operators in dependency order
- [x] Computed properties `var total: Int { ... }` reading state,
      referenced from actions and invariants; cycles are an error
- [x] Ternary `condition ? a : b` (the pure branching spelling helpers
      need), printed as TLA+ `IF ... THEN ... ELSE ...`
- [x] `for x in Account.allCases`, array/set literals, and static
      ranges unroll sequentially; a dynamic set branches over element
      orders; a dynamic array unrolls by index (ninety-third
      slice); a dictionary is a clear error
- [x] Struct sugar: one struct desugars to the IR, `self.` accepted,
      `mutating` required for actions; identical TLA+ to the
      top-level spelling of the same model (equivalence test)
- [x] Example: struct counter with a computed property and invariant,
      fixed in ExampleTests; README / modeling updates; verify on
      Linux and macOS (121 tests green on both; struct-counter CLI
      exit 1)

## Seventh slice: temporal properties and liveness

Test list, from the tla-ts temporal-properties doc (the job, the
flapping server, the signal). Decisions recorded up front:

- Tags are doc comments (`/// @eventually`) immediately above the
  declaration, mirroring tla-ts's JSDoc tags; the attribute spelling
  belongs to the macros frontend. Unknown, misplaced, or detached
  tags are semantic errors. The remaining tla-ts tags (`@always`,
  `@actionConstraint`, `@view`, `@symmetric`, `@refines`) error as
  not supported yet.
- Fairness is per argument instance, as tla-ts prints it, and only
  variable-changing steps count as enabled/taken (`WF_vars`).
- Deadlock follows tla-ts for a source file: not reported by
  default, `-checkDeadlock` / `checkDeadlock: true` opts in, so
  intentional termination needs no marker. Reporting order: safety
  (invariant/crash) during the search, then deadlock, then temporal
  properties in tag order. CLI exit code 1 for both, in this CLI's
  small scheme; TLC's distinct codes are a CLI-parity item below.
- A bound that cuts the search off leaves liveness undecided, as its
  own result case, never a proof.

- [x] `@eventually` / `@alwaysEventually` / `@eventuallyAlways` /
      `@leadsTo other` on a parameterless Bool predicate (function or
      computed property); `@fair` / `@strongFair` on an action;
      `@constraint` cuts the search (initial state explored, not
      expanded past a failing constraint)
- [x] Liveness over the explored graph with stuttering: fair-cycle
      detection by SCC pruning (strong fairness removes enabled
      nodes taken nowhere in the component; weak fairness removes a
      component enabled everywhere and taken nowhere), lasso traces
      (`Back to state N`, or `Stuttering`)
- [x] Triangulation: job stalls / fair job finishes / one fair
      action still stalls; flap weak-fair violates, strong-fair
      passes; signal repeats but never settles; leadsTo both ways;
      fairness ignores no-change steps; fairness is per argument
      instance; constraint boundary is not a deadlock
- [x] Deadlock detection behind `-checkDeadlock`, with the trace;
      temporal-undecided result when the bound cuts the search
- [x] TLA+ generation: `WF_vars` / `SF_vars` in `Spec` (quantified
      per argument), `<>P` / `[]<>P` / `<>[]P` / `P ~> Q` property
      definitions, `@constraint` as a `\* CONSTRAINT` comment until
      `.cfg` support lands
- [x] Examples: job / job-fair, flap / flap-strong-fair, signal,
      fixed in ExampleTests; README / modeling updates; verify on
      Linux and macOS (156 tests green on both; job/flap/signal CLI
      exit 1, fair twins exit 0, `-checkDeadlock` on job-fair exit 1)


## Eighth slice: `@always`, `@actionConstraint`, division

Test list, from the tla-ts temporal-properties doc (neverDecreases,
smallStep) and Swift's truncating division. Decisions recorded up
front:

- The state before the step is one parameter whose type is a labelled
  tuple of state variables, mirroring tla-ts's
  `(before: { count: number }) => count >= before.count`:
  `func neverDecreases(before: (count: Int)) -> Bool { count >= before.count }`.
  It is real Swift (the compiler type-checks it), the fields listed
  are exactly the variables read (a subset is fine), and each field's
  type must match the variable's. The plain names read the state
  after the step, as in tla-ts. `@always` requires the parameter
  (without it, tla-ts says to remove the tag: a parameterless Bool
  predicate is already checked in every state); `@actionConstraint`
  may omit it, and then reads only the after state.
- `@always` is the TLA+ action property `[][P]_vars` (tla-ts's frame
  shape), so a step that changes no variable is exempt, stuttering
  included. It is safety, checked on each transition during the
  search, and reported as its own result case (tla-ts: "Action
  property X is violated"), before deadlock and liveness. A
  transition pruned by `@actionConstraint`, or cut by `@constraint`,
  is not checked: it is not a step of the searched model.
- `@actionConstraint` prunes transitions (TLC's `ACTION_CONSTRAINT`,
  recorded as a comment until `.cfg` support lands, like
  `@constraint`). A pruned transition is not enabled: it does not
  count against deadlock, and fairness does not force it. That is
  the difference from `@constraint`, whose cut successors still
  leave the action enabled.
- `/` and `%` are Swift's truncating division and remainder (sign of
  the dividend) in the checker; TLA+'s `\div` and `%` floor, so
  generation emits a correction (`IF a % b = 0 \/ signs agree THEN
  a \div b ELSE a \div b + 1`, likewise for `%`). Division or
  remainder by zero is a crash, as in Swift; the generated module
  does not encode the trap (`\div` by zero is undefined in TLA+).
  `Double` / `Float` and floating-point literals are a clear error:
  tla-ts's `number` is bounded integers, and Reals are a later
  decision.

- [x] `@always` on a Bool predicate taking `before: (field: Type, ...)`;
      violation trace, stuttering exemption, compile shape
      `name == [][P]_vars` with primed after-state variables
- [x] `@actionConstraint` with or without `before`; pruning,
      deadlock and fairness interaction, compile shape
      `name == P` plus an `ACTION_CONSTRAINT` comment
- [x] Signature errors: missing/extra parameters, unknown or
      mistyped `before` fields, tag combinations, referencing an
      action property as a state predicate
- [x] `/`, `%`, `/=`, `%=` with Swift semantics in the checker and
      the floor-correction in TLA+; zero divisor crashes; `Double`
      and float literals error clearly
- [x] Examples: never-decreases (violates at `reset`, the tla-ts
      trace step for step), small-step (exhausts in 6 states), fixed
      in ExampleTests; README / modeling updates; verify on Linux
      and macOS (183 tests green on both; never-decreases CLI exit 1,
      small-step exit 0)

## Ninth slice: TLA+ parser and .cfg (SANY/TLC entry point)

Scope decision recorded up front: check our own generated modules plus
typical hand-written specs. The parsed module lowers to the common IR
(`AnalyzedModel`), so the existing checker and liveness engine are
reused; the TLA+ frontend is a third frontend over the same IR.
Transitions are constructed from the generated/typical shape — a
disjunction of actions, each an existential over finite domains of a
conjunction of guards, primed equalities, and `UNCHANGED`. A `Next`
outside that shape is a clear error, not a guess: enumerating
successors of an arbitrary predicate needs variable domains we do
not have. Unsupported constructs error with a line number and stay
TODO items below.

- [x] Lexer/parser: MODULE / EXTENDS / CONSTANTS / VARIABLES,
      definitions and operators with parameters, the expression
      language (sets, ranges, tuples, records, functions, EXCEPT,
      IF/CASE/LET, quantifiers, prime, UNCHANGED, temporal [] <>),
      `\*` and `(* *)` comments, bullet-list indentation for /\ \/
- [x] Standard modules Integers / Sequences / FiniteSets / TLC
      built-ins (Len, Head, Tail, Append, Cardinality, BOOLEAN);
      Nat / Int as membership only, enumeration is a clear error
- [x] Lowering: Init/Next from SPECIFICATION (or INIT/NEXT, or the
      Init/Next definitions), INVARIANT / PROPERTY / CONSTRAINT /
      ACTION_CONSTRAINT and CONSTANTS (model values included) from
      .cfg; no .cfg infers invariants/properties from definitions
      (documented deviation from TLC)
- [x] CLI `tla Counter.tla` reads `Counter.cfg` beside it; exit
      codes as for .swift input
- [x] Round-trip tests: generated modules (counter, bank transfer,
      job-fair, queue, dictionary, optional) parse and check with
      the same verdict and explored-state count as the Swift source
- [x] Hand-written example (two-phase commit, reduced) with .cfg,
      fixed in tests; README / modeling updates, SANY diagnostic
      differences noted; verified on Linux (194 tests)
- [x] Verify the ninth slice on macOS (build Mac unreachable over
      Tailscale on 2026-12-20 late evening; sync and `swift test`
      plus the .tla CLI check still owed)


## Eleventh slice: conformance corpus expansion

The corpus is tla-ts's `packages/conformance/test/tlc` (~60k files;
each declares its expected outcome in a header comment and records
TLC's exit/transcript). Decision: do not vendor it. The harness
takes an external checkout path, the regular test run keeps small
derived cases, and batches are opt-in.

- [x] Harness `Conformance/run_corpus.py`: stride-sampled batch over
      chosen directories, expression tests in the invariant context,
      deadlock on as in TLC, results classified (match / unsupported
      feature / parser-or-semantic gap / verdict difference /
      timeout / harness skip) with failure signatures; `--json` for
      per-test records
- [x] First batch, 180 tests (expressions + standard + checker):
      75/180 (41.7%) before, 90/180 (50.0%) after the fixes below.
      A 900-test batch after: 406/900 (45.1%), 106 harness skips.
      Recorded with the ranked gaps in Conformance/README.md
- [x] Frequent gaps fixed, each pinned by a derived test in
      CorpusSliceTests: `:>` / `@@` / `\leq` / `\geq`, `LAMBDA` and
      operator parameters `f(_)` (definitions and LET), `SelectSeq` /
      `SortSeq` / `ToString` / `Permutations`, tuple binders in
      quantifiers / set filters / function constructors / `CHOOSE`,
      SANY's no-rebinding rule, TLA+ operator precedence (the old
      table misread `1..2 \X 1..2` and `-7 \div 2`), membership /
      inclusion / `IsFiniteSet` / `Cardinality` decided without
      enumerating infinite or structured sets, lazy function
      application (`[x \in Nat |-> x + 1][41]`), sequence operators
      on the function form of a sequence
- [x] Next corpus gaps, ranked by the 900-test batch: standard
      modules beyond the five built in (TLCExt, Json, Bags,
      Randomization, Toolbox, Reals), `ENABLED`, relational `Next`
      successor construction, several initial states / wider Init
      solving, `TLCGet`/`TLCSet` registers, `.cfg` `POSTCONDITION` /
      `ALIAS` / `VIEW` / `SYMMETRY`, recursive function definitions,
      TLC laziness and 32-bit overflow / value-ordering quirks,
      `RandomElement` semantics, the other four expression contexts,
      harness `args:`/`includes:` support — the middle three
      (`ENABLED`, relational `Next`, several initial states) landed
      in the twelfth slice; the rest are re-ranked there
- [x] Verify the eleventh slice on macOS (Mac unreachable; VM-only)

## Twelfth slice: ENABLED, several initial states, relational Next

One predicate solver (`PredicateSolver.swift`) for the three core
semantics gaps the 900-test batch ranked highest: solve a predicate
for target variables (primed in an action / `ENABLED`, plain in
`Init`) by enumerating candidates from the finite domains its
constraints determine and testing the whole predicate. Logical
(existential) semantics, conjunct order irrelevant — TLC's
left-to-right prime-read-before-assignment failures are a
documented deviation (docs/modeling.md records the
domain-inference scope and caps).

- [x] Test list first (Slice12Tests, 20 tests): `ENABLED` tracking
      a guard in an invariant, relational/diamond/box `ENABLED`,
      `ENABLED` as an action guard with deadlock checking,
      disjunction/quantifier/`UNCHANGED` operands, non-Boolean and
      infinite-domain `ENABLED` crashing; `Init` by membership,
      disjunction, quantification, two-sided bounds, dependent
      variables, `CASE` and implication, violation in a later
      initial state, unbounded/undetermined/empty `Init` errors;
      relational `Next` from bounds, membership (including a set
      reading another primed variable), mixed with assignments,
      `<<A>>_x` as `Next`, unbounded relational errors; prime
      distributing over expressions, `UNCHANGED` through an
      operator parameter
- [x] `ENABLED A` parsed and evaluated as an expression in
      invariants, properties, guards, and step predicates (plain
      variables read the before state there); primes inside
      `ENABLED` are bound, so it is a state predicate
- [x] Several initial states: IR carries `initialStates`, checker
      seeds in domain order checking each as generated; `Init`
      solved by the predicate solver, undetermined/infinite forms
      are clear semantic errors
- [x] Relational `Next`: path extraction collects prime
      constraints, lowering rejects variables no constraint
      determines finitely (equality / finite membership / subset /
      `UNCHANGED` / two-sided bounds), checker generates every
      solver solution as a successor
- [x] Corpus remeasured, same batches: 180 tests 90/180 (50.0%)
      to 100/180 (55.6%), 900 tests 406/900 (45.1%) to 482/900
      (53.6%), checker 84/284 to 149/284. Verdict differences
      87 to 92 on the 900 batch, from TLC evaluation-order quirks
      the logical semantics deliberately does not copy; recorded
      in Conformance/README.md
- [x] Standard modules TLCExt / Json / Bags / Randomization (plus
      `_Possible`, `_JsonTrace`): the operators the corpus actually
      uses — `AssertEq`, `AssertError` (exact TLC error messages,
      e.g. `The second argument of \\div is 0.`), `TLCCache`,
      `TLCFP` (value-only fingerprint; TLC's exact polynomial and
      pinned values are not reproduced), `TLCModelValue` (typed
      model values cannot compare across types),
      `TLCEvalDefinition`, `TLCGetOrDefault`, `Trace`,
      `CounterExample` / `ToTrace`, `PickSuccessor` (seen successor
      skips the guard; a false guard needs interactive input and
      fails), `Print`, `ToJson` / `ToJsonArray` / `ToJsonObject`,
      `JsonSerialize` / `ndJsonSerialize` / `JsonDeserialize` /
      `ndJsonDeserialize` (real files, parent directories created),
      the Bags operators, and `RandomSubset` /
      `RandomSetOfSubsets` / `RandomElement`. Randomization
      decision: deterministic canonical-first choice instead of
      TLC's seeded RNG — a model may only rely on properties that
      hold for every choice, and the validation failures match
- [x] `TLCGet`/`TLCSet` registers (numbered and `s:` named), plus
      the statistic keys `level` / `distinct` / `generated` /
      `initial` / `diameter` / `queue` / `worker` / `stats` /
      `all:named`; one check at a time, since the runtime state is
      run-global as in TLC
- [x] `.cfg` `POSTCONDITION`: evaluated after the search with no
      state, whatever the outcome; false is its own result
      (`postconditionViolated`, CLI exit 1) only when the search
      found nothing worse, an evaluation failure is a crash, and
      `CounterExample` is readable there. `ALIAS` / `VIEW` /
      `SYMMETRY` remain clear errors
- [x] Corpus remeasured, same batches: 180 tests 100/180 (55.6%)
      to 124/180 (68.9%), 900 tests 482/900 (53.6%) to 604/900
      (67.1%), standard 133/346 to 234/346, no regressions.
      Recorded in Conformance/README.md
- [x] Infinite sets as values (sixteenth slice): `Nat` / `Int` /
      `STRING` / `Seq(S)` and structural sets over them are symbolic
      values with TLC's overridden-value equality (only within a
      kind), membership/inclusion without enumeration, finite-side
      intersect/difference, and fingerprint failure for a state
      containing one. Checker order matches TLC: invariants are
      checked on generated initial/successor states before
      constraints exclude them, excluded states are not distinct,
      state constraint runs before action constraint, and excluded
      successors are not deadlock. Corpus remeasured: 180 tests
      124/180 (68.9%) to 128/180 (71.1%), 900 tests 604/900 (67.1%)
      to 627/900 (69.7%), verdict differences 97 to 74, no
      regressions. Recorded in Conformance/README.md and
      docs/modeling.md
- [x] VIEW / SYMMETRY (seventeenth slice): `.cfg VIEW` deduplicates
      by the view value and `.cfg SYMMETRY` canonicalizes under the
      given permutations (applied as given, not composed); a merged
      successor/initial state counts as seen — invariant and
      constraints are not checked on it and it is not explored —
      while action constraints, `@always`, fairness, deadlock, and
      liveness see the representative graph. `Permutations(S)` now
      returns permutation functions, as in TLC (it returned
      sequences; the corpus-derived test that pinned that was
      corrected, not weakened). Swift tags: `/// @view` on a
      parameterless function/computed property (any return type),
      `/// @symmetric` on an enum (tla-ts tags a literal-union type
      alias); generated TLA+ carries `\* VIEW name` and
      `<Enum>Symmetry == Permutations({...})` + `\* SYMMETRY`
      comments the TLA+ frontend reads back without a `.cfg`.
      Examples `view-nonce.swift` (3 states, not 5) and
      `symmetric-users.swift` (4, not 8), round-tripped. Corpus
      remeasured: 180 tests 128/180 (71.1%) to 130/180 (72.2%),
      900 tests 627/900 (69.7%) to 636/900 (70.7%), checker
      168/284 to 177/284, no regressions. Recorded in
      Conformance/README.md and docs/modeling.md
- [ ] Next corpus gaps, re-ranked by the 900-test batch: invariant
      verdict differences (74 remain, mostly evaluation-failure vs
      safety-violation/success shapes), `.cfg` `ALIAS` / `VIEW` /
      `SYMMETRY`, Toolbox / Reals modules, infix operator
      definitions and other unknown-operator shapes, recursive
      function definitions, TLC laziness and 32-bit overflow /
      value-ordering quirks, the other four expression contexts,
      harness `args:`/`includes:` support (102 of 106 skips)
- [x] Verify the thirteenth slice on macOS (bundle sync; the
      `String.contains` macOS 13 availability fix is in), together
      with the ninth to twelfth slices' owed verification

## Seventy-eighth slice: frontend parity audit

- [x] Audited source/DSL/macros coverage; closed the
      one-sided spellings, each pinned by byte-identical
      TLA+ and identical check results
      (`Slice78Tests`, 12 tests):
      DSL collection literal terms (`Term([a, b])`,
      `Term(setElements:)`, `Term(dictionaryEntries:)`),
      optional promotion in `Assign`, term-form
      `Constant`/`Var` initial values, record `View`
      fields, predicate components over a
      `Derived<Bool>` handle (`Invariant(small)`,
      `Eventually(done)`, ...), and `lint(model)`;
      macro array/dictionary/set literals in assignments,
      locals, equality, helper arguments and returns
      (expected type from the annotation or the name
      beside the literal), record views, predicate tags
      on computed `Bool` properties, `@Bounded` list
      domains, `allCases` as a value, and constant/initial
      expressions (`let limit = 1 + 1` is the model's);
      source `@invariant` as the explicit spelling of
      the default classification, so a computed property
      can be an invariant in all three frontends
- [x] Misplaced macro tags are diagnostics, never
      silently ignored: predicate tags on a computed
      property were previously dropped; now every tag on
      a stored property, `@Always` on a computed
      property, and action tags on a computed property
      name the placement error
- [x] Parity table with the remaining differences and
      their reasons (DSL/macros arity caps, explicit
      domains with no source spelling, real-Swift
      constraints on macro code, nested enums, record
      view handles) in docs/modeling.md; README and
      website frontends/tags pages updated, including
      stale DSL/macros surface descriptions
- [x] VM full suite 885 tests pass (873 + 12); corpus
      900 batch 895/900 (99.4%) unchanged, failures
      still the 5 verdict-differences; site generation
      succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted, with slices 41-77)

## Seventy-ninth slice: parameter-pack arity

- [x] Helper/action arity caps removed: the DSL spells any
      arity with parameter packs (`Action` over
      `repeat Param<each A>`, one `Helper<each A, R>` handle
      with pack initializer and `callAsFunction`, pack
      `Declare`), replacing the overload sets (helpers 1-4,
      actions 0-8) and the `Helper1`...`Helper4` type names;
      macro guards deleted, generated handle type is
      `Helper<...>` at every arity. The analyser's
      argument-combination limit (1,000,000) is the only
      remaining bound, common to all three frontends
- [x] Concrete `Term` operator overloads beside the generic
      ones, so wide pack closures type-check (a
      seven-parameter helper body of additions timed out
      through the generic operator space; same lowering)
- [x] Equivalence pinned (`Slice79Tests`, 3 tests):
      seven-parameter DSL helper + twelve-parameter fair
      action, declared six-parameter mixed-type helper with
      labels, six-parameter macro helper + ten-parameter
      fair action; byte-identical TLA+ and identical check
      results against the source frontend
- [x] VM full suite 888 tests pass (885 + 3); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt). README, docs/modeling.md parity
      table, and website frontends page updated
- [ ] macOS verification of this slice (Mac permission not
      obtained; bundle-sync and run the full suite there
      when permitted, with slices 41-78)

## Eightieth slice: nested enums

- [x] An enum nested in the model struct is a finite domain
      in every frontend, closing the slice-78 parity table's
      nested-enum row. The IR names enums flatly, so the
      nested spelling (`Phase`, `Job.Phase`, `Self.Phase`)
      and the top-level spelling are one domain and generate
      byte-identical TLA+; a nested enum and a top-level (or
      second nested) enum of the same name collide as a
      duplicate declaration, and a wrong qualifier
      (`Other.Phase`) is a semantic error, never a silent
      read of the nested enum
- [x] Source: struct member enums (with `@symmetric`),
      qualified type annotations in every recursive position
      (`[Job.Phase: Int]`, `Set<Job.Phase>`, `Self.Item?`),
      qualified cases and `allCases` in expressions, switch
      patterns, and for-in; temporal hints (`@via`) resolve
      the qualified spelling too. A case named like a
      collection member (`count`, `values`, ...) stays
      unwritable qualified, as it already was plainly --
      `before.queue.count` is the reading that wins
- [x] Macros: `@ModelEnum` on the nested enum (missing it is
      a diagnostic naming the fix), qualified cases
      translated, and a new peer tag `@Symmetric` beside
      `@ModelEnum` for interchangeable cases, since
      `@Model(symmetric:)` cannot name a type nested in the
      struct it annotates (measured: unqualified is out of
      scope, qualified is a circular macro reference).
      `@ModelEnum` now also validates the plain-enum subset
      itself (raw type/values, associated values, no cases,
      duplicate cases, generic), with the source frontend's
      messages, at top level too. The DSL needed no change:
      `Var<Job.Phase>` already names the nested type
- [x] `allCases.count` generates `Len(<<...>>)` in every
      frontend; it previously generated the array itself
      (the checker evaluated the count correctly, so only
      the printed module was wrong, and the slice-78
      equivalence test compared two equally wrong modules).
      Enum literals in a collection literal now infer one
      element type with cases unioned
- [x] Equivalence pinned (`Slice80Tests`, 11 tests):
      source nested vs top-level, DSL nested, macro nested,
      switch/allCases/collections, symmetric in source and
      macro spellings, semantic errors, macro diagnostics,
      and `Examples/nested-enum.swift` exhausting 3 states
- [x] VM full suite 899 tests pass (888 + 11); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt). README, docs/modeling.md, and
      website frontends page updated
- [ ] macOS verification of this slice (Mac permission not
      obtained; bundle-sync and run the full suite there
      when permitted, with slices 41-79)
- [ ] Real TLC/SANY re-verification including
      `Examples/nested-enum.swift` (no Java in the VM;
      generated TLA+ is byte-identical to the top-level
      spelling's, which slice 77 verified)

## Eighty-first slice: explicit domains in the source frontend

- [x] `@bounded <parameter> <domain>` doc-comment tag above an
      action, closing the slice-78 parity table's last
      one-sided spelling: a closed range (`/// @bounded amount
      1...2`) or a list of values (`/// @bounded amount
      [0, 5, 100]`, reaching outside the Int bounds),
      repeatable once per parameter, combinable with fairness,
      landing on the same `domainOverride` as the DSL's
      `Param(..., in:)` and the macros' `@Bounded`. The
      default bounds table is unchanged -- no tag, no
      narrowing -- so the tla-ts contract stays the default
- [x] The domain is a constant expression (model constants
      readable, state not), evaluated in analysis: unknown or
      duplicated parameter, wrong-typed value, reversed or
      half-open range, and a tag above anything but an action
      are semantic errors naming the parameter. The
      combination cap counts the written domain, and an
      explicit domain narrows a wide `Set<T>` parameter past
      the subset cap
- [x] Equivalence pinned (`Slice81Tests`, 8 tests): source
      against DSL and macros on the range spelling, list
      spelling outside the bounds, fairness over two narrowed
      parameters, enum/string domains, constant-reading
      domains, wide-set narrowing, semantic errors, and
      `Examples/bounded-deposit.swift` exhausting 4 states
      (CLI exit 0)
- [x] VM full suite 907 tests pass (899 + 8); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt). README, docs/modeling.md (parity
      row removed), and website frontends/tags pages updated
- [ ] macOS verification of this slice (Mac permission not
      obtained; bundle-sync and run the full suite there
      when permitted, with slices 41-80)
- [ ] Real TLC/SANY re-verification including
      `Examples/bounded-deposit.swift` (no Java in the VM;
      its generated `Next` quantifies over `{1, 2}`, the shape
      slice 77 verified for the DSL and macro spellings)

## Eighty-second slice: multiple `if` and `guard` conditions

- [x] Several conditions in one `if` in the source and macros
      frontends, closing the slice-78 parity table's "multiple
      `if` conditions are unsupported everywhere" row: Bool
      conditions and optional bindings interleaved in either
      order (`if open, let value = pending, value > 0`), applied
      left to right with Swift's short-circuit order, so a later
      condition may read an earlier binding and is only evaluated
      where the earlier ones held -- the nil path never evaluates
      it. The spelling lowers to the nested `if` / `if let` the
      IR already has, the else body riding each failing path; the
      DSL writes that nested form
- [x] Mixed `guard` conditions in the source frontend
      (`guard open, let value = pending, value > 0 else
      { return }`), as the sequential guards the macros already
      generated; previously only all-Bool and single-binding
      guards spelled there
- [x] Two silent misreadings fixed: the macros generated the
      guard form for an `if let` without an else, disabling the
      action on the nil path where the source `if let` stutters
      (the generated code now spells the else, empty when the
      source has none, and the DSL gained an `IfLet` overload
      with an explicit `else` whose empty `else: { }` is that
      stuttering form, the else-less overload keeping its guard
      meaning); `if var` / `guard var`, which the macros read as
      `let`, are diagnostics naming the fix in every frontend,
      as the shorthand binding and a non-Bool or
      duplicate-binding condition are clear errors
- [x] Equivalence pinned (`Slice82Tests`, 7 tests):
      multi-condition `if` and mixed `guard` against the nested
      and sequential spellings, the DSL, and the macros; the
      binding-reading condition exhausting rather than crashing
      on the nil path; the else-less `if let` stutter; the clear
      errors; and `Examples/multi-condition.swift` exhausting
      12 states (CLI exit 0)
- [x] VM full suite 914 tests pass (907 + 7); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt). README, docs/modeling.md (parity
      row updated), and website frontends page updated
- [ ] macOS verification of this slice (Mac permission not
      obtained; bundle-sync and run the full suite there
      when permitted, with slices 41-81)
- [ ] Real TLC/SANY re-verification including
      `Examples/multi-condition.swift` (no Java in the VM; its
      generated paths are the nested spelling's, which slice 77
      verified)

## Eighty-third slice: statements in predicate bodies

- [x] `if` / `switch` / `for` statements inside a predicate,
      helper, computed-property, or step-predicate body, in
      all three frontends, closing the slice-78 parity
      table's last statement-shape row: branches `return`
      early, a `guard` else returns the failing path's
      value, a switch case may assign a local and fall
      through to the statements after the switch, and a
      `for` loop unrolls over its finite sequence
      accumulating into a local `var` (collection mutation
      included) or returning early. Analysis compiles the
      body by continuation to the conditional expression it
      means -- no new IR concept -- so the generated TLA+ is
      the nested conditional the same predicate written as
      one expression produces
- [x] The DSL spells the same bodies with its statement
      builder (`Return(value)`, `Guard(cond) { Return(...) }`,
      statement-bodied `Invariant` / `Constraint` /
      temporal predicates / `Computed` / `View` / `Derived`
      / `Helper`, `Always` / `ActionConstraint` with a
      `statements:` label, `AppendLocal` and friends); the
      macros translate a statement body to that builder
      form, a single-expression body keeping the term form
      it always generated
- [x] Diagnostics, never silent misreadings: a path that
      finishes without returning, a `guard` else that falls
      through, a bare `return`, assigning or mutating
      anything but a local `var`, a non-exhaustive switch,
      a branch returning the wrong type, statements after a
      `return`, and iterating a dynamic set (its order is
      unspecified, so one returned value cannot branch over
      the orders as an action's paths do; `allCases`, a
      literal, or a range instead)
- [x] Equivalence pinned (`Slice83Tests`, 5 tests): source
      against DSL and macros on a switch helper, a
      for-accumulating computed property, a guard invariant,
      and an `@always` step predicate (48 states exhausted);
      branch fallthrough and early return against the
      conjunction spelling; local collection mutation in
      all three frontends; the clear errors; and
      `Examples/predicate-statements.swift` exhausting
      48 states (CLI exit 0, lint clean)
- [x] VM full suite 919 tests pass (914 + 5); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt). README, docs/modeling.md (parity
      row updated), and website frontends page updated
- [ ] macOS verification of this slice (Mac permission not
      obtained; bundle-sync and run the full suite there
      when permitted, with slices 41-82)
- [ ] Real TLC/SANY re-verification including
      `Examples/predicate-statements.swift` (no Java in the
      VM; its generated operators are the nested
      conditionals slice 77 verified)

## Eighty-fourth slice: a readable record-view handle

- [x] A record view's fields read in every frontend,
      closing the slice-78 parity table's record-view row:
      the view operator is typed by its fields
      (`ValueType.record`, each field at its own type),
      extracted before the other operators, and
      `view.count` / `view["count"]` are the same field
      read generating `view.count` (a field named `count`
      is the field, not a collection's count; `view.open`
      resolves from the qualified-enum-case shape analysis
      receives). Before, the operator was `[String: Int]`
      with an empty key domain and no field could be read
      at all
- [x] DSL `RecordView` handle (`Declare(view)` pins it;
      dynamic member `view.count` or
      `view.field("open", as: Bool.self)`; no whole-record
      term, the fields are heterogeneous); macros generate
      the handle for a record `@View` in computed-property
      and function form (a non-record `@View` function
      generates the `Derived(..., view: true)` handle),
      fields read with the cast subscript real Swift
      requires (`(view["count"] as? Int ?? 0)`, cast and
      default dropped); whole-record and `view.count`
      reads are diagnostics naming the spelling
- [x] Unknown field / wrong-type field read is a semantic
      error naming the fields in every frontend; the
      prover projects a field read of the expanded record
      literal, so `view.count <= 2` proves by induction
- [x] Equivalence pinned (`Slice84Tests`, 6 tests): DSL
      handle and both macro forms against the source
      spelling (byte-identical TLA+, 5 states exhausted),
      the errors, the proof, and
      `Examples/record-view.swift` exhausting 5 states
      (CLI exit 0, lint clean)
- [x] VM full suite 925 tests pass (919 + 6); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt). README, docs/modeling.md
      (parity row removed), and website frontends/tags
      pages updated
- [ ] macOS verification of this slice (Mac permission not
      obtained; bundle-sync and run the full suite there
      when permitted, with slices 41-83)
- [ ] Real TLC/SANY re-verification including
      `Examples/record-view.swift` (no Java in the VM; its
      generated record and field selections are the shapes
      slice 77 verified)

## Eighty-fifth slice: nested struct state

- [x] A struct nested in the model struct (or in another
      nested struct) held as state through a stored
      property of that type, in every frontend: the
      property desugars to one flat state variable per
      leaf field (`progress.done` is `progressDone`,
      `wrapper.inner.value` is `wrapperInnerValue`), so
      the generated module is the flat spelling's byte
      for byte and checker/prover/lint/VIEW work on the
      flat names unchanged. Field reads/assignments
      (compound, subscript into a collection field,
      collection mutation), qualified type spellings
      (`Worker.Queue`), enum/collection/optional/
      dictionary fields, whole assignment through the
      memberwise initializer (omitted fields at their
      defaults) or a same-type copy, and whole `==`/`!=`
      as the field comparisons' conjunction. A `let`
      field changes only by whole assignment, as in
      Swift; a `let` whole property's fields are
      constants
- [x] A whole value is not a term: reading, passing,
      returning, locally binding, or storing it in a
      collection/optional is a semantic error naming the
      fields, as are unknown field/memberwise label,
      unlabelled argument, field without argument or
      default, recursive type, flat-name collision, and
      method/computed/initializer/nested-enum/tag inside
      the nested struct
- [x] DSL `StructVar`/`StructField` handle
      (`Declare(progress)` pins it; typed field handles
      `let done: Var<Int> = progress.done`,
      `wrapper.structField("inner").value`;
      `Assign(progress, fields: [...])` whole assignment;
      DSL fields all mutable); macros take the plain
      nested struct as written and generate flat handles,
      the same misuses as diagnostics
- [x] Equivalence pinned (`Slice85Tests`, 10 tests):
      source against flat spelling, DSL, and macros
      (byte-identical TLA+, identical checks), nested in
      nested in all three, collections/enums/qualified
      names, whole comparison/copy, the errors, and
      `Examples/nested-struct.swift` exhausting (CLI
      exit 0, lint clean). Slice6Tests' nested-struct
      error assertion updated: declaring one now compiles
- [x] VM full suite 935 tests pass (925 + 10); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the
      5 verdict-differences; site generation succeeds
      (9 pages + llms.txt). README, docs/modeling.md, and
      website frontends page updated
- [ ] macOS verification of this slice (Mac permission not
      obtained; bundle-sync and run the full suite there
      when permitted, with slices 41-84)
- [ ] Real TLC/SANY re-verification including
      `Examples/nested-struct.swift` (no Java in the VM;
      its generated module is the flat spelling's, whose
      shapes slice 77 verified)

## Eighty-sixth slice: Wasm playground feasibility

- [x] Measured with the official Swift Wasm SDK
      (`swift-6.4.3-RELEASE_wasm` from download.swift.org,
      installed into the VM, not committed):
      `swift build --swift-sdk swift-6.4.3-RELEASE_wasm
      --target TLASwift` builds the whole library for
      wasm32-unknown-wasip1 after three gates, each pinned
      by Slice86Tests (3 tests, written first): threads off
      on WASI (`threadingAvailable` -- the large-stack
      pipeline runs inline, the search stays serial whatever
      `workers` asks; a browser cannot assume
      SharedArrayBuffer and Pages cannot send COOP/COEP),
      the SMT backend reporting the obligation unproven
      instead of spawning a solver (`Process` /
      `DispatchQueue` / `kill` do not exist on WASI; the
      missing-solver outcome, never a proof), and two
      64-bit-Int assumptions made width-independent (the
      Fourier-Motzkin magnitude cap clamps to `Int.max` on
      wasm32, giving up earlier as undecided; the
      fingerprint seed multiplies in `Int64` so the reported
      string is width-independent). `DispatchSemaphore`
      also does not exist on WASI, so the worker-thread
      body is compiled out there, not just bypassed
- [x] Runtime spike (throwaway executable in temp, not
      committed): `compile`/`check` on the bounded counter,
      the fair job, a violating bank, and a 200-term nested
      expression under Node's WASI host produced the host's
      verdicts (4 and 3 states exhausted, violation at 24,
      deep model exhausted). Debug frames overflow the
      default JS call stack in the recursive
      rewrite/evaluate paths; release frames fit, with the
      linker stack set via `-Xlinker -z -Xlinker
      stack-size=8388608`
- [x] Blockers are size and build cost, not correctness:
      release module 71 MB, 56 MB with `-Osize
      --strip-all`, ~20 MB gzipped (code ~20 MB, data
      segment ~38 MB, mostly Foundation ICU data), against
      5.4 MB / 1.6 MB gzipped for a stdlib-only hello world.
      Any consumer build also compiles the SwiftSyntax
      macro plugin for the host first (the `TLASwift`
      target depends on the macro target), minutes and
      gigabytes even for a source-only playground.
      Integration design recorded in website/README.md:
      split the macro declarations out of the core target,
      drop the core's Foundation dependency and/or split a
      source-frontend-only target, then build in the Pages
      workflow and run in a Web Worker with the
      pre-generated results as fallback. The playground
      page and README now state the measured position
      instead of "no Wasm build"
- [x] VM full suite 938 tests pass (935 + 3); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the
      5 verdict-differences; site generation succeeds
      (9 pages + llms.txt)
- [ ] Live in-browser checking remains open: the size
      work above (Foundation removal / source-only target;
      the macro-declaration split landed in the
      eighty-seventh slice) is the next step, not a port
      of the checker
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted, with slices 41-85)

## Swift Macros frontend (landed, twenty-fifth slice)

Same IR, third frontend (docs/modeling.md). `@Model` on a struct
generates DSL construction code as a `tlaModel` member, so the
Swift compiler type-checks the generated model; `@ModelEnum`
generates the `ModelEnum` conformance.

- [x] Attached macros `@Model` / `@ModelEnum` on real Swift
      declarations: stored properties are state, `mutating`
      methods are actions, computed properties are derived
      operators, `-> Bool` methods are invariants — the source
      frontend's struct sugar, with the Swift compiler parsing
      and type-checking the code
- [x] Type-safe tags as attributes instead of comment tags:
      `@Action` / `@Invariant` classification, `@Fair` /
      `@StrongFair`, `@Eventually` / `@AlwaysEventually` /
      `@EventuallyAlways` / `@LeadsTo`, `@Constraint`, `@View`,
      `@Bounded("amount", 1...2)` for parameter domains,
      `@Model(symmetric: User.self)`; `@Always` /
      `@ActionConstraint` step predicates landed in the
      thirty-fourth slice (below)
- [x] Equivalence tests: counter, struct counter with a computed
      property, dictionary bank, fair job, view, symmetric users,
      bounded deposit, and a queue with locals/branches generate
      identical TLA+ and check results to the source frontend;
      macro expansion and diagnostic tests pin the generated
      code and the unsupported-syntax errors
- [x] Macro gaps closed in the thirty-fourth slice (below):
      helper methods, loops and switch in actions, `@always` /
      `@actionConstraint`, actions with up to eight parameters.
      Still diagnostics: value-binding switch
      patterns, recursive helpers; dictionary reads need the
      `default:` spelling real Swift requires. (`while` /
      `repeat`-`while` landed in the ninety-second slice)
- [ ] Constraints that remain by design: macros see syntax only,
      no type information beyond annotation spellings; they need
      a SwiftSyntax dependency (604.0.0, the toolchain's major
      version; first build of the plugin is minutes on a small
      VM, incremental builds are unaffected) and the target code
      must import TLASwift and carry annotations, so this is a
      library-integration story, not the zero-setup
      `tla file.swift` CLI story

## Result-builder DSL frontend (landed, twenty-fourth slice)

Same IR, second frontend (docs/modeling.md). Design from call sites first,
then implement smallest-first:

- [x] Symbolic expressions: `Expr<T>` / `Var<T>` with operator overloads
      (`+ - *`, comparisons, `&& || !`) building expression trees instead
      of evaluating; decide assignment spelling inside an action
- [x] `Domain` type for parameter bounds: the tla-ts bounds as values
      (Int -3..3, Bool, String {"", "a", "b"}), plus an enum's `allCases`
      (`CaseIterable`) as a finite domain — the literal-union analogue
- [x] Action declaration with a statement result builder: assignments,
      `Guard(...)` as the enabling condition, parameter declarations with
      their domains
- [x] Model builder: state variables, constants, actions, invariants as
      builder components; models as values that can be parameterised and
      composed (e.g. a function returning one account fragment)
- [x] Equivalence tests: the same model written in the source frontend and
      the DSL produces identical TLA+ output and identical check results
      (counter, guarded counter, bank transfer)
- [x] Decide the public API shape (what is exported, naming) before
      freezing it; keep the source frontend's `compile` / `check` as-is

## Swift -> TLA+ language coverage (grow toward tla-ts)

- [x] Decide the modelling surface: the common IR is canonical; source and
      DSL frontends both lower to it (docs/modeling.md)
- [x] Struct sugar for state + actions in the source frontend, desugaring
      to the IR (sixth slice; one struct, plus enums)
- [x] Action parameters and nondeterministic inputs (finite domains) for
      Int / Bool / String; other types arrive with their own slices
- [x] `while` / `repeat`-`while` loops by bounded unrolling
      (ninety-second slice, below)
- [x] Dynamic-array iteration by bounded unrolling against the
      entry length (ninety-third slice, below); `for` over allCases,
      literals, static ranges, and dynamic sets landed in the sixth
      slice, `guard` / early `return` in the second, `switch` in
      the third
- [x] Enums with associated values (ninety-fourth slice, below;
      plain enums landed in the third slice)
- [x] Enum raw values and tuples (ninety-sixth slice, below).
      Optionals landed in the fourth slice
- [x] Arrays and sets: literals, indexing, mutation; sequences / sets
      in TLA+ (fifth slice). Iteration and nested collections remain.
      Dictionaries (total functions over a finite key domain) landed in
      the fourth slice; dictionary parameters, nested dictionaries, and
      iteration remain
- [x] String operations beyond equality and concatenation, and
      interpolation (ninety-fifth slice, below)
- [x] `/` and `%` with Swift truncating semantics and a TLA+
      floor correction (eighth slice); floating point is rejected
      clearly for now, mapping to Reals is a later decision
- [x] Helper functions (pure, emitted as TLA+ operators) and computed
      properties (sixth slice); closures remain
- [x] Multiple files and imports (ninety-seventh slice, below):
      several `.swift` files merge into one model in any order;
      known-module imports accepted and ignored, unknown modules
      diagnosed. The real-app-code story remains: a model still
      lives in its own files (`[name].tla.swift` or a model
      directory), it does not yet read app code in place
- [x] Access control and attributes (ninety-seventh slice,
      below): accepted and ignored where harmless
      (`private(set)`, `@available`, `@MainActor`, ...), diagnosed
      where they would change meaning (`@State`, `lazy`, ...)
- [x] Source locations and diagnostics quality (ninety-eighth
      slice, below): column numbers, source snippets with a
      caret, "did you mean" suggestions
- [x] `break` / `continue`, labelled and unlabelled, in
      loops and `switch`, including `guard else` jumps
      (ninety-ninth slice, below)

## Types and bounds

- [ ] Full type checking of the subset (today: lightweight
      inference; deepened in the 110th slice below -- payload
      arguments, bare `nil` in element/operand/argument/key
      positions, set/array variable equality, and columns on
      mismatch diagnostics -- but still not the Swift type
      checker)
- [x] Narrowing a parameter domain: an enum parameter ranges over exactly
      its cases, the Swift analogue of a tla-ts literal union (third
      slice), and an explicit domain is spelled in every frontend
      (source `@bounded`, DSL `Param(in:)`, macros `@Bounded`;
      eighty-first slice), reaching values outside the Int bounds
      (`0 | 5 | 100`). The tla-ts bounds themselves (Int -3..3, Bool,
      String {"", "a", "b"}) landed with action parameters; no CLI flag
      changes them
- [ ] Match tla-ts's skip report for an action over the 1,000,000
      argument-combination cap (today: a semantic error; tla-ts skips
      the function, prints why, and checks the rest)
- [ ] Type invariants generated from declared types
- [ ] Decide how the remaining Swift types map to TLA+ sets (collections);
      Int / Bool / String / enum cases are documented in docs/modeling.md

## Temporal properties

- [x] Tag syntax: doc comments mirroring tla-ts tags (seventh slice);
      attribute spelling landed with the macros frontend
- [x] Safety vs. liveness distinction in results and CLI output
- [x] Fairness assumptions (weak / strong) in `Spec`
- [x] `@always` (action properties) and `@actionConstraint`
      (eighth slice); `@view` and `@symmetric` landed in the
      seventeenth slice; `@refines` landed in the twenty-sixth
      slice — every tla-ts tag is now supported

## TLA+ parser (SANY equivalent)

- [x] Lexer and parser for TLA+ modules (`.tla` input to the CLI),
      scoped to generated modules plus typical hand-written specs
      (ninth slice)
- [x] Semantic analysis: scoping and operator arity (level checking
      remains below)
- [x] `.cfg` file support (SPECIFICATION or INIT/NEXT, INVARIANT,
      PROPERTY, CONSTRAINT, ACTION_CONSTRAINT, CONSTANTS with model
      values, CHECK_DEADLOCK)
- [ ] SANY parity beyond the entry point: level checking (a primed
      variable in an invariant is evaluated, not rejected), module
      loading and INSTANCE, recursive operators, operator parameters
      (`Op(_)`), infix operator definitions, theorems and proofs
      (TLAPM)
- [ ] Match SANY diagnostics where practical (currently line numbers
      and own wording; no columns, snippets, or error codes)
- [ ] TLC parity beyond the entry point: state-dependent action
      binder domains, ALIAS,
      constant overrides (`<-`), fairness for a single action
      instance, subset `[][Next]_<<x>>` subscripts (several initial
      states and relational Next landed in the twelfth slice)

## Model checker (TLC equivalent)

- [x] Deadlock detection and reporting (opt-in, as in tla-ts)
- [x] Liveness checking (temporal properties, fairness, SCC pruning)
- [x] Symmetry reduction and view (seventeenth slice); state
      constraints landed as `@constraint` in the seventh slice,
      action constraints as `@actionConstraint` in the eighth
- [ ] Fingerprinting and memory-efficient state storage; disk-backed queue
- [x] Parallel checking across workers with deterministic results
      (twenty-eighth slice)
- [ ] Counterexample traces in TLC format; trace exploration / replay
- [ ] Coverage and profiling output

## Prover (TLAPM equivalent)

- [x] Inductive invariant proving, minimal form (thirty-fifth
      slice, below): `Init => Inv` and `Inv /\ Next => Inv'`
      over the linear integer fragment, with strengthening
      lemmas; `tla prove` CLI and `prove` API
- [x] Proof syntax parsing (`THEOREM`, `PROOF`, steps, `OBVIOUS`,
      `OMITTED`; forty-third slice, below)
- [ ] Obligation generation and backends (decide: port, or shell out is
      explicitly not acceptable for parity with tla-ts rules)
- [x] `tla tlapm Module.tla` CLI entry point
      (slice 107, below)

## CLI, API, errors

- [x] `prove` API alongside `compile` / `check` (thirty-fifth slice)
- [x] CLI options parity: output formats (human / JSON landed
      in slice 108), config file discovery and watch mode
      (slice 109, below; `-workers` landed in the
      twenty-eighth slice)
- [x] Error taxonomy parity with tla-ts `errors.ts`, documented
      per class (slice 111, below)
- [x] Exit code table documented and tested end to end
      (slice 108, below)

## Conformance, benchmarks, ecosystem

- [ ] Conformance corpus: tlaplus/Examples and TLC's own tests, with
      recorded expected state counts and verdicts (tenth slice: the
      three tla-ts benchmark models imported under Conformance/,
      recorded counts reproduced exactly; eleventh slice: external-
      corpus harness, 482/900 on expressions/standard/checker after
      the twelfth slice; the wider corpus and the ranked gaps
      remain)
- [ ] Differential testing against TLC / SANY / TLAPM on the corpus
- [x] Benchmarks on the same models tla-ts reports (tenth slice:
      counts and verdicts match; wall time is one to two orders of
      magnitude behind TLA-ts's reported numbers — the evaluator is
      a tree-walking interpreter over string-keyed environments, and
      successor generation dominates. Interned names / compiled
      guards are the next performance step)
- [x] macOS verification of the tenth slice (Mac mini unreachable
      when it landed; VM-only)
- [ ] Self-check: run tla-swift on its own model files
- [ ] Lint plugin / SwiftLint rules for model files (tla-ts has a lint
      plugin; decide the Swift equivalent)
- [x] Documentation site and guides (thirty-sixth slice:
      overview, quickstart, frontends, tags, CLI, conformance,
      design; static playground in the sixty-third slice, bug
      showcase in the sixty-fourth)
- [ ] GitHub repository creation (currently blocked: the Muse GitHub App
      gets 403 on create; the user creates the repo, then we push)
- [ ] CI (Linux + macOS), GitHub Action, release process, Homebrew formula

## Fifteenth slice: execution stack

- [x] Public entry points (`compile` / `check` / `checkTLA`) run on
      a dedicated 512 MiB-stack worker thread (docs/modeling.md,
      "Execution stack"); deep-expression regression tests
      (`StackTests`) at depths that crashed the old code on Linux
      and macOS
- [x] Verify on Linux and macOS (258 tests green on both, parallel
      and `--no-parallel`; counter CLI exit 1, TwoPhaseCommit
      exit 0) — this also closes the owed ninth-to-thirteenth
      slice macOS verification above

## Eighteenth slice: verdict-difference sweep

- [x] Classify the 900-batch verdict differences (74) by shape and
      fix the frequent patterns with TLC semantics: 32-bit
      overflow, incomparable-value comparison, laziness (EXCEPT /
      DOMAIN / `\subseteq` / intervals / arguments), TLCGet
      spec/action/-D registers, standard-module edges, SANY
      semantic rejections, prefix-negation precedence
      (docs/modeling.md, "Verdict-difference sweep";
      Conformance/README.md has the classification table)
- [x] Corpus remeasured: 180 batch 130→143 (72.2%→79.4%), 900
      batch 636→698 (70.7%→77.6%), verdict differences 74→11,
      62 gained and 0 regressed per-test; remaining verdict
      differences are the recorded deliberate deviations and
      flagged TLC bugs
- [x] Verify on Linux and macOS (305 tests green on both)


## Nineteenth slice: parser/semantic gaps and unsupported shapes

- [x] Classify the 900-batch parser/semantic gaps (59) and
      unsupported features (25) by shape and fix the frequent
      ones: INSTANCE of standard/inner modules with WITH,
      `Any`, `.cfg ALIAS`, unsatisfiable Init (zero states),
      UNCHANGED of a general expression, recursive function
      definitions, TLCEval, Bags/exponent infix operators,
      labels and subexpression references, operators passed by
      name, user infix/prefix definitions, LET RECURSIVE,
      EXCEPT comma paths, unbounded quantifier/CHOOSE
      (docs/modeling.md, "Nineteenth slice";
      Conformance/README.md has the classification table)
- [x] Corpus remeasured: 180 batch 143→153 (79.4%→85.0%), 900
      batch 698→767 (77.6%→85.2%), parser/semantic gap 59→5,
      unsupported 25→9, 69 gained and 0 regressed per-test
- [x] Verify on Linux and macOS (318 tests green on both)

## Twentieth slice: harness args/includes

- [x] Harness `args:` pass through to the CLI, `includes:` copy
      sibling files beside the module, `files:` must be produced,
      and a `correct:` recording overrides the declared outcome
      where TLC has a flagged bug (skips 106 -> 4, the remaining
      non-invariant expression contexts)
- [x] CLI/checker modes the args name: module loading for
      EXTENDS/INSTANCE of a sibling `.tla`, the TransitiveClosure
      (Warshall) / IOUtils (Serialize) / AnySet override modules,
      RandomSubsetSet, `-continue`, `-dfid`, `-simulate` /
      `-generate` with `-depth`/`-seed`/`stats=`/`sched=rl`,
      `-config`, `-deadlock`, `-Dkey=value`, `-coverage`, and the
      display-only flags; `.cfg _POSSIBLE` / `_RL_REWARD`;
      state-level PROPERTY checked in the initial state only
- [x] Corpus remeasured: 180 batch 154->173 (85.6%->96.1%), 900
      batch 767->881 (85.2%->97.9%), 114 gained and 0 regressed
      per-test; remaining failures are 8 verdict differences
      (mostly TLC evaluation-order failures we deliberately do
      not reproduce), 6 parser/semantic gaps (Reals/RealTime/
      Toolbox), 1 bound-exceeded (-dfid 1, a TLC bug), 4
      harness-context skips
- [x] Verify on Linux and macOS (Mac unreachable during slices
      20-21; closed 2026-12-21, see thirty-second slice)

## Twenty-first slice: 3000-test corpus batch

- [x] Stride sample widened to 3000 (expressions 900, standard
      1156, checker 944; overlaps the 900 batch only partly):
      2745/3000 (91.5%) before, skips 15
- [x] Non-invariant expression contexts (assume/init/next/
      property) in the harness; skips 15 -> 0
- [x] Reals / RealTime / Toolbox / _TLCTrace bundled modules,
      `.cfg` definition overrides, decimal literals rejected
- [x] TLCGet("config"/"revision") records, TLCGetAndSet,
      TestRandomSetOfSubsets, _PrintCounts, Randomization bounds
- [x] Numeral/operator spellings (\h \o \b, =<, \circ, \f),
      `-.`/`/\` as operator arguments, user infix/postfix
      definitions, LET recursive functions, `-inv`
- [x] Action extraction: CASE traps crash at the state, state-
      dependent existential bounds and variable alias chains go
      to the predicate solver, function-constructor action
      bodies, ASSUME-only / INIT-only / NEXT-only / no-box Spec
      ordering, lazy filter/function membership and application,
      DOMAIN and Cardinality without enumerating, lenient JSON
- [x] Corpus remeasured: 3000 batch 2745->2841 (91.5%->94.7%),
      96 gained and 0 regressed per-test; 900 batch 881->889
      (97.9%->98.8%); remaining 3000 failures are 150 verdict
      differences (tlc_ext 18, simulate 10, sets 10, operators 9,
      tlc_get_set 9), 3 parser/semantic gaps, 2 timeouts,
      2 bound-exceeded, 1 harness-files, 1 unsupported
- [x] Verify on Linux (368 tests green); macOS pending (Mac
      unreachable; slices 20-21 both await macOS verification)

## Twenty-second slice: 6000-test corpus batch (all 3280)

- [x] Stride sample widened to 6000: the three directories hold
      only 3280 tests at most 8 KiB (expressions 984, standard
      1264, checker 1032), so the 6000 batch is the whole corpus
      and a superset of the 3000 batch (280 new tests, 257/280
      passing before): 3098/3280 (94.5%) before, skips 0
- [x] Checker modes: `-continue` stops on a crash and reports
      deadlock/_POSSIBLE/liveness/postcondition before the
      recorded violation; `-dfid` reaching its depth is success,
      `-dfid 1` and dfid+temporal are rejected, property
      conjunctions split; `-invlevel N`; ASSUME-only modules
      explore 0 states; ASSUME-referenced definitions are not
      inferred invariants; `-tool` wraps AssertError messages
- [x] Simulation: state/action constraints filter traces (empty
      initial pool crashes, all successors filtered is deadlock),
      liveness on the stuttering extension, `sched=rl` reward per
      candidate successor, `file=` trace modules (num required),
      stats behavior/distinctvalues/levelmean/levelvariance and
      spec inits/invariants/constraints/properties records
- [x] TLCExt/TLC: AssertError literal-string check and exact
      messages, Trace unassigned-variable failure, primed
      expressions and TLCGet("level")', TLCCache per state,
      TLCSet("-D...") merged with CLI defines (model wins),
      constant-level POSTCONDITION rejected, worker id 0/1
- [x] Membership type errors (Seq/record/function sets, product
      model values, set-builder tuple domain-first), SANY
      rejections (LAMBDA as value, RECURSIVE last-parameter
      operator, undeclared recursion, duplicate record fields,
      LET forward reference, same-quantifier binder domains,
      operator for a value parameter, ENABLED in ASSUME,
      Naturals unary minus), config validation (constant FALSE
      invariant/constraint/Init, duplicate CHECK_DEADLOCK,
      parameterized ACTION_CONSTRAINT, temporal _POSSIBLE)
- [x] Bags unchecked merge with Int32-checked counts (the (-)
      wrap is a flagged TLC bug, now checked subtraction),
      IsFiniteSet/Cardinality edges (Seq({}) finite but not
      enumerable, [Nat -> {1}] finite, [Nat -> {}] empty,
      intersection/difference of infinites undecidable), Json
      (empty function is [], mixed set fails, record is no array,
      trailing comment rejected, Serialize charset/openOptions),
      CHOOSE normalization and lazy SUBSET, SubSeq bounds,
      parenthesized product nesting, cross-representation set
      dedup, `a ++ b` definitions, recursion depth 10000,
      Randomization lazy combinations and bounds, AnySet /
      RandomSubsetSet module availability, N!+ instance operators
- [x] Corpus remeasured: 6000 batch (3280) 3098->3244
      (94.5%->98.9%), 146 gained and 0 regressed per-test; 3000
      batch 2841->2968 (94.7%->98.9%), 127 gained, 0 regressed;
      900 batch 889->893 (98.8%->99.2%). Remaining 36 failures:
      34 verdict differences (16 are the predicate solver's
      logical semantics vs TLC's left-to-right evaluation order,
      deliberately not reproduced; 4 CHOOSE intern order; the
      rest lazy-function and primed-argument edges) and 2
      parser/semantic gaps
- [x] Verify on Linux (410 tests green); macOS pending (Mac
      unreachable; slices 20-22 await macOS verification)


## Twenty-third slice: performance

- [x] Remeasured the benchmarks at HEAD 80647fd on the VM
      (release, single worker): queue 2.53 s, philosophers
      61.1 s, commit >320 s (killed) — semantic additions since
      the tenth slice had regressed all three
- [x] Runtime behavior trace built only when the model mentions
      `Trace` / `PickSuccessor` (it was O(depth) per state and
      per new successor); Slice23Tests pin Trace through a
      helper operator and PickSuccessor's guard semantics
- [x] Set membership evaluates the set once per check instead of
      per element (function-set codomain, record fields, SUBSET
      base, `\\subseteq` right side) when the shape has no
      expression-level membership semantics; quantifiers iterate
      binder domains recursively instead of materialising
      combinations; membership/resolution deep `Expr` equality
      removed; set canonicalisation decorates sort keys once;
      scalar comparable fast path in linear searches
- [x] Per-successor overheads: cached variable names, one
      identity hash lookup, one shared successor environment,
      call descriptions built only when displayed
- [x] After: queue 1.26 s, philosophers 23.9 s, commit 121.8 s;
      state counts unchanged (44,044 / 128,889 / 282,251);
      corpus 900 batch unchanged at 893/900 (99.2%)
- [x] Verify on Linux (414 tests green); macOS pending (Mac
      unreachable; slices 20-23 await macOS verification)
- [ ] Next performance steps: name interning / compiled
      guards (parallel checking landed in the twenty-eighth
      slice)

## Twenty-fourth slice: result-builder DSL frontend

- [x] `Sources/TLASwift/DSL.swift`: typed symbolic expressions
      (`Term<T>` / `Var<T>` / `Constant<T>` / `Param<T>` over
      `ModelValue` / `ModelEnum`), operator overloads, collection
      and optional members, statement builder (`Guard`, `Assign`
      incl. subscript assignment, `Append` / `RemoveFirst` /
      `Insert` / `Remove`, `If`, `IfLet`, `Return`), model builder
      (`Action` with up to three parameters and fairness,
      `Invariant`, `Constraint`, `Eventually` / `AlwaysEventually`
      / `EventuallyAlways` / `LeadsTo`, `Computed`, `View`,
      `Symmetric`, `Declare`); lowers to the same `Model` AST and
      `analyze` as the source frontend
- [x] Explicit parameter bounds (`Param<Int>("amount", in: 1...2)`,
      `in: [T]`) ride on `AnalyzedParameter.domainOverride`; the
      checker already read it and codegen now prints it in `Next`
      and fairness binders as the set ranged over
- [x] Equivalence tests (DSLTests, 10 tests): counter, guarded
      dictionary bank, bounded queue, fair job with LeadsTo, view,
      symmetric users — byte-identical TLA+ and identical check
      results both ways; parameterised family via `Constant`,
      fragment composition, bound narrowing, semantic errors
- [x] `Examples/dsl-bank.swift`; docs/modeling.md and README
      record the surface and what the type checker does/does not
      buy (names are strings; helpers/locals/loops/switch remain
      source-frontend-only)
- [x] Verify on Linux (424 tests green); corpus 900 batch
      unchanged at 893/900 (99.2%); macOS pending (Mac
      unreachable; slices 20-24 await macOS verification)
- [ ] DSL gaps to close or document further: helper functions,
      locals, loops, switch, `@always` / `@actionConstraint`
      step predicates, actions with more than three parameters

## Twenty-fifth slice: Swift Macros frontend

- [x] `@Model` / `@ModelEnum` attached macros (swift-syntax
      604.0.0) generate DSL construction code (`tlaModel`) from
      real Swift: stored `var` = state, `let` = constant,
      computed = derived operator, `mutating` = action,
      `-> Bool` = invariant; `@Action` / `@Invariant` / `@Fair` /
      `@StrongFair` / `@Eventually` / `@AlwaysEventually` /
      `@EventuallyAlways` / `@LeadsTo` / `@Constraint` / `@View` /
      `@Bounded` / `@Model(symmetric:)` peer attributes
- [x] Equivalence tests: 8 models byte-identical TLA+ and
      identical check results against the source frontend;
      dictionary reads need the `default:` spelling in annotated
      code (the model dictionary is total; the macro drops it)
- [x] Verify on Linux (435 tests green); corpus 900 batch
      unchanged at 893/900 (99.2%); macOS pending (Mac
      unreachable; slices 20-25 await macOS verification,
      including the macro plugin build)

## Twenty-sixth slice: `@refines` (refinement checking)

- [x] Source tag `/// @refines <path> [Spec]` on a mapping
      function/computed property returning a `[String: Any]`
      dictionary literal keyed by the abstract variables
      (tla-ts's object-returning mapping; Swift has no
      single-field labelled tuple); local `let` bindings
      substitute. DSL `Refines` / `MappingField` and macro
      `@Refines` spellings lower to the same IR, byte-identical
      TLA+ (equivalence tests pin both)
- [x] Checker (`Sources/TLASwift/Refinement.swift`): concrete
      states project through the mapping; projected initials
      must satisfy abstract Init, each concrete step must
      stutter or be an abstract Next step, abstract
      invariants/constraints/action properties hold on the
      projection; violations are temporal violations of kind
      `refines` with the concrete trace. Safety half also runs
      in simulation; `-dfid` refuses abstract temporal
      obligations
- [x] Abstract `.tla`: named Spec (tag or sibling `.cfg`
      SPECIFICATION) transfers fairness (as an assumption on
      the projected behavior) and temporal conjuncts; otherwise
      the Init/Next pair; sibling `.cfg` CONSTANTS load,
      invariants/properties/constraints do not transfer.
      Abstract `.swift`: checked on its own first, reachable
      graph (or `@view` record graph) is the relation, temporal
      properties do not transfer — all as in tla-ts. Record-form
      `@view` (`[String: Any]` literal) added for the view case
- [x] Generated TLA+: mapping record, `INSTANCE ... WITH`
      (constants substituted), refinement property
      (`Instance!Spec` or Init/Next form), `\* REFINES` hint;
      the generated module round-trips through the TLA+
      frontend (general `[][A]_e` subscripts classify as action
      properties)
- [x] Examples: `Examples/refines-bank.swift` +
      `Examples/AbstractBank.tla` (two-phase ledger, 156 states,
      exit 0); buggy-commit and wrong-initial counterexamples,
      cfg-constants/Spec-name, abstract-Swift, abstract-view,
      fairness/temporal transfer, and semantic-error tests
      (Slice26Tests, 11 tests + 1 example test)
- [x] Every tla-ts tag is now supported (`@eventually`,
      `@alwaysEventually`, `@eventuallyAlways`, `@leadsTo`,
      `@fair`, `@strongFair`, `@constraint`, `@always`,
      `@actionConstraint`, `@view`, `@symmetric`, `@refines`)
- [x] Verify on Linux (447 tests green); corpus 900 batch
      unchanged at 893/900 (99.2%); macOS pending (Mac
      unreachable; slices 20-26 await macOS verification)

## Twenty-seventh slice: real TLC / SANY verification

- [x] Fetched official tla2tools v1.8.0 + Temurin JRE 21 (not
      committed; fetch steps in Conformance/README.md)
- [x] `Conformance/verify_with_tlc.py`: every Examples Swift model
      (23; DSL/macro examples are byte-identical library code)
      compiled, SANY-parsed, TLC-checked under a derived `.cfg`;
      verdicts compared always, distinct-state counts when both
      exhaust; hand-written TwoPhaseCommit under its own `.cfg`;
      benchmark specs opt-in via `VERIFY_BENCHMARKS=1`
- [x] Finding 1: TLC rejects a `SYMMETRY` set over strings
      ("Symmetry function must have model values as domain and
      range"). `@symmetric` cases now print as model-value
      `CONSTANTS` (domains, literals, `Permutations({...})`);
      dictionaries over a symmetric enum print in CASE-function
      form (a record field is a string); a case name colliding
      with a declaration is a semantic error (Slice27Tests, 5)
- [x] Finding 2: `Examples/TwoPhaseCommit.cfg` lacked
      `CHECK_DEADLOCK FALSE`; TLC's default deadlock check flagged
      the terminal committed/aborted states this checker's
      default-off setting did not
- [x] Result: 24/24 models agree with SANY/TLC; TLC benchmark
      distinct counts 44,044 / 282,251 / 128,889 match this
      checker exactly
- [x] Verify on Linux (452 tests green); corpus 900 batch
      unchanged at 893/900 (99.2%); macOS pending (Mac
      unreachable; slices 20-27 await macOS verification)

## Twenty-eighth slice: parallel checking

- [x] `-workers N` / `CheckOptions.workers` (default 1, clamped
      to 64): level-synchronous BFS — successor generation,
      identity/hash, and pure per-successor evaluations (invariant
      and constraint for candidate-new successors; action
      constraints/properties and `_POSSIBLE` witnesses for all)
      run on a pooled set of large-stack worker threads, in
      2048-state level slices to bound bundle memory
- [x] Deterministic commit: results are reported, deduplicated,
      inserted, and edged in exactly the serial order, so verdict,
      distinct-state count, counterexample trace, parents,
      `exploredStates`, bound behavior, deadlock recording, and
      search statistics are identical for any worker count
      (Slice28Tests, 13 tests: grid/bank/queue violations and
      exhaustion, crash, bound, deadlock, `-continue`, VIEW,
      SYMMETRY, fair temporal, TLA+ constraint, register/Trace
      fallback, workers validation; repeated 4-worker runs)
- [x] Serial fallback, by conservative syntactic purity scan:
      models mentioning runtime-observing names (`TLCGet`,
      `TLCSet`, `Trace`, `PickSuccessor`, `PrintT`, file IO,
      `_Track`, ...) anywhere, `@refines` models, and simulation
      runs keep the exact serial semantics
- [x] ThreadSanitizer clean on Slice28Tests (one results-array
      access race found and fixed during the slice)
- [x] Benchmarks (release, same session, VM shared-CPU cap
      ~1.5 cores; interleaved repeats for queue/philosophers,
      one run each for commit): queue 1.27 s / 1.22 s / ~1.7 s,
      philosophers 23.7 s / 20.5 s / 25.0 s, commit 123.0 s /
      105.1 s / 137.6 s at 1 / 2 / 4 workers; state counts
      unchanged (44,044 / 128,889 / 282,251). Two workers help
      modestly under the cap; four oversubscribe it. Peak memory
      up modestly (commit ~125 MB serial, ~153 MB at 2 workers)
- [x] Verify on Linux (465 tests green); corpus 900 batch
      unchanged at 893/900 (99.2%), and identical at
      `-workers 4` through the harness; macOS pending (Mac
      unreachable; slices 20-28 await macOS verification)

## Twenty-ninth slice: CI and lint

- [x] Surveyed the original: tla-ts's lint-plugin is a
      code-style plugin for that repository's own TypeScript
      (no-mocks, no-module-state, ...), not a model linter, and
      its CI is plan/checks/tests/conformance-shards on Ubuntu.
      The Swift analogues are a model linter and a
      Linux+macOS test workflow
- [x] `tla lint <file.swift|file.tla>` and library
      `lint(source:moduleName:)` / `lintTLA(source:config:)`
      over the analysed model, conservative rules with no
      suppressions: no-invariant, liveness-without-fairness,
      no-actions, unused-variable / -constant / -helper /
      -parameter, never-assigned-variable, stuttering-action,
      never-enabled-action (literally false guard),
      wide-parameter-bounds (>10,000 argument combinations),
      duplicate-action-path, trivial-invariant. Output
      `file:line: warning: [rule] message`; exit 0 clean,
      1 warnings, 2 parse/semantic error. `.tla` input gets
      the subset whose shapes lowering preserves (definitions
      lower to helper operators, so unused-helper/-constant/
      -parameter, wide-bounds, and duplicate-path are
      Swift-input only). Slice29Tests, 16 tests; every Swift
      example lints clean except job.swift
      (liveness-without-fairness, the example's point) and
      view-nonce.swift (the projected-away nonce is unread)
- [x] GitHub Actions workflow (.github/workflows/ci.yml):
      push-to-main / pull-request, concurrency-cancelled,
      `swift test` on Linux (swift:6.4 container) and macOS
      (setup-swift 6.4), plus a Linux release build with CLI
      smoke checks pinning check/lint exit codes on the
      examples. YAML validated locally and the Linux commands
      run locally; the workflow has not run on GitHub (the
      repository does not exist there yet) and the macOS job's
      toolchain setup is unverified
- [x] Verify on Linux (481 tests green); corpus 900 batch
      unchanged at 893/900 (99.2%); macOS pending (Mac
      unreachable; slices 20-29 await macOS verification)

## Thirtieth slice: evaluator speed

- [x] Profiled philosophers at HEAD `326501f` with `gprofng`:
      retain/release ~38%, dictionary find/copy ~10%, Hasher
      ~9%, sort-key string building ~6% — repeated constant
      work and boxing, not one semantic routine. Baseline
      release timings in the same session (single worker,
      wall incl. startup): commit 120.4 s, philosophers
      24.0 s, queue 1.29 s (medians)
- [x] Prepared model (`PreparedModel.swift`): constant
      operators and closed subexpressions fold to literals
      once before checking; small scalar operators inline at
      identifier/literal arguments. Conservative exclusions,
      each pinned by a test: binder/parameter shadowing,
      binder capture, side-effecting names (PrintT, TLCGet,
      Assert, ...), constants that fail or are infinite/
      lazy, product/intersect/set-minus membership shapes,
      shape-sensitive builtins (AssertError literal string,
      ToJsonArray record literal, operator arguments), and
      the predicate solver's prime constraints (unrewritten).
      Codegen never sees the prepared model, so generated
      TLA+ is unchanged
- [x] Unboxed `Value` / `Expr.Kind` (only recursive cases
      stay `indirect`), structural fast hash + bucketed
      state identity instead of `[[Value]: Int]`, scalar-set
      canonicalisation without sort-key strings, environment
      reuse across binder/CHOOSE/set-builder/function-
      constructor bindings and successor argument
      combinations, per-path PickSuccessor guards computed
      once, direct indexing for interval-domain functions in
      application/EXCEPT preserving TLC's linear-search
      failure semantics. Parallel BFS and its serial
      fallback conditions untouched
- [x] Verify on Linux (491 tests green, 10 new in
      Slice30Tests); corpus 900 batch unchanged at 893/900
      (99.2%); benchmark state counts unchanged
      (282,251 / 128,889 / 44,044); workers=1/2 agree.
      After: commit 79.8 s (1.5x), philosophers 11.0 s
      (2.2x), queue 1.24 s (1.0x); peak memory up
      (~285/~150/~47 MB from ~126/~72/~34 MB) from the wider
      unboxed Value — recorded in Conformance/README.
      Full name interning not done (profile did not call
      for it first); macOS pending (Mac unreachable; slices
      20-30 await macOS verification)

## Thirty-first slice: state-fingerprint store

- [x] Design recorded in docs/modeling.md ("Thirty-first
      slice"): 128-bit fingerprint identity (two independent
      64-bit structural mixes, high half = slice-30 fast hash)
      in a flat open-addressing table (20 bytes/state);
      fingerprint equality is identity equality, collision
      risk ~10^-28 at benchmark scale, ~10^-21 at a billion
      states, as TLC's 64-bit fingerprint trade at 128 bits
- [x] Pure models with no `@refines` drop concrete bodies
      once expanded (serial: after the frontier state;
      parallel: after the level slice commits); initial
      bodies and the unexpanded frontier stay. Per state:
      parent/action/argument-combination indices, depth,
      concrete fingerprint. Traces reconstructed by replaying
      the parent chain from the initial state, matching each
      step's concrete fingerprint — exact for relational Next
      and VIEW/SYMMETRY representatives, identical at any
      worker count; bounded replay cache. Impure models
      (runtime-observing names, Trace/PickSuccessor included)
      and `@refines` retain bodies; fingerprint dedup applies
      to every model
- [x] Liveness over the store: SCC pruning on edges/enabled
      fair instances as before; temporal predicate values
      (leadsTo targets included) evaluated at insertion in a
      pure model, predicate crash recorded with its first
      state and reported from the liveness phase with the
      finished explored count. POSTCONDITION/CounterExample
      read the replayed trace; simulation unchanged
- [x] Verify on Linux (502 tests green, 11 new in
      Slice31Tests: fingerprint/table units, violation /
      VIEW / SYMMETRY / deadlock / relational-Next trace
      reconstruction, temporal + leadsTo + predicate-crash
      over dropped bodies, impure fallback, workers=1/2
      equality throughout); corpus 900 batch unchanged at
      893/900 (99.2%); benchmark state counts unchanged
      (282,251 / 128,889 / 44,044). Same-session release,
      single worker: commit 79.2 s/~285 MB -> 76.0 s/~92 MB,
      philosophers 10.9 s/~150 MB -> 10.3 s/~44 MB, queue
      1.19 s/~47 MB -> 1.19 s/~35 MB; philosophers
      `-workers 2` 8.8 s/~56 MB, same result. macOS pending
      (Mac not used; slices 20-31 await macOS verification)

## Thirty-second slice: name interning; macOS 27 floor

- [x] Profile first (gprofng, philosophers at `3a3a562`):
      retain/release ~24%, `Hasher` seed/finalize/combine and
      `String.hash` ~15%, dictionary find ~8% — string-keyed
      environments and operator tables on every identifier
      read and operator call. Scope decision: hot path only,
      not a full replacement. Solver assignments/solutions,
      refinement mappings, constant tables, code generation,
      and lint keep `[String: Value]` /
      `[String: AnalyzedOperator]` and convert where they
      enter evaluation; `evaluate` and everything it recurses
      through takes the interned types
- [x] `Interning.swift`: process-global monotonic name
      interner (ids never reused, so `Expr` can cache its
      identifier/function-call name id at construction);
      `Environment` as a small integer-keyed entry list
      scanned linearly (environments hold a handful of
      names; overwrite in place, nil removes, dictionary
      round-trip at boundaries); `OperatorTable` as an
      integer-keyed dictionary. Binder/parameter/variable/
      operator declarations cache their name id, so writes
      do not hash either; the constant environment is built
      once per analysed model, not per state. Parallel BFS,
      fingerprint store, serial-fallback conditions, and
      trace replay untouched
- [x] macOS floor raised to 27 (user decision, 2026-12-21):
      `platforms: [.macOS(.v27)]` in Package.swift
      (swift-tools 6.4 accepts it); the `String.contains`
      availability workarounds from the macOS 12 floor
      reverted to plain `contains`. Linux unaffected
- [x] Verify on Linux (511 tests green, 9 new in
      Slice32Tests: interner stability, expression name ids,
      environment overwrite/removal/copy independence,
      dictionary round-trip, operator table by name and id,
      binder shadowing a state variable, workers=1/2
      equality); corpus 900 batch unchanged at 893/900
      (99.2%); benchmark state counts unchanged
      (282,251 / 128,889 / 44,044). Same-session release,
      single worker, medians of three: philosophers
      10.32 s -> 8.61 s, queue 1.19 s -> 1.12 s; commit
      69.14 s against slice 31's recorded 76.0 s (not
      remeasured pre-slice this session), peak RSS ~92 MB
      unchanged; philosophers `-workers 2` 7.94 s, same
      result
- [x] macOS verification of slices 20-32 closed 2026-12-21
      (Mac permitted that day; bundle sync to the Mac mini,
      511 tests green on macOS 27 as on Linux, CLI smoke
      checks passed: counter exit 1, TwoPhaseCommit exit 0)

## Thirty-third slice: retain/release reduction (trail scoping)

- [x] Profile first (gprofng, philosophers): `swift_retain`
      ~17% + `swift_release` ~15%, `Value` witness
      copy/destroy ~9% — the evaluator copied the
      environment and operator table per operator call and
      binder scope (a copy retains every entry; the first
      write copy-on-writes the backing store) and copied
      `AnalyzedOperator` out of the table per lookup.
      `borrowing` parameters alone measured flat (the
      compiler already borrowed), so the scope became
      trail-based instead
- [x] One `Environment` and `OperatorTable` thread through
      evaluation by `inout`; parameters, binders (quantified,
      set-builder, function-constructor, CHOOSE, membership),
      LET bindings, EXCEPT `@`, and builtin operator
      arguments (SelectSeq/SortSeq/TLCGetAndSet/BagOfAll)
      bind in place and restore on scope exit, including on
      a throw (`savedValues`/`restore`, `savedOperators`/
      `restore`). Arguments still evaluate in the caller's
      bindings, binder domains in the unbound environment,
      deferred/lazy argument markers unchanged. Owned
      convenience overloads keep non-hot callers (solver,
      lowering, liveness, analysis) on value semantics.
      Parallel workers trail on their own table copies;
      commit order, serial-fallback conditions, fingerprint
      store, and trace replay untouched
- [x] Operators boxed in the table (`OperatorBox`): a call
      or identifier lookup retains one reference instead of
      copying the operator's strings, parameter array, and
      expression tree; presence checks (`contains`) do not
      copy either. Table copies share immutable boxes;
      rebinding installs a fresh box, so copies never alias
      a mutation (prepared-model rewriting included)
- [x] Verify on Linux (519 tests green, 8 new in
      Slice33Tests: trail save/restore, boxed-operator
      presence/restore, parameter/binder/LET/operator-
      argument shadowing restoring the outer binding,
      nested same-name parameters, throw restoring
      bindings, workers=1/2 equality); corpus 900 batch
      unchanged at 893/900 (99.2%); benchmark state counts
      unchanged (282,251 / 128,889 / 44,044), peak RSS
      unchanged (~92/~45/~36 MB). Same-session interleaved
      release A/B on a loaded VM (load ~1.3-2.5, medians):
      philosophers 12.79 s -> 11.05 s, commit 101.5 s ->
      89.3 s (two runs each), queue 1.81 s -> 1.80 s;
      absolute times are inflated versus quiet-session
      records, the interleaving is the comparison.
      Philosophers profile after: retain+release ~12% of
      CPU, down from ~31%. `-workers 2` philosophers agrees
      with serial (128,889 states, no violation)
- [ ] macOS verification of this slice (519 tests + CLI
      smoke on the Mac mini) still to run


## Thirty-fourth slice: DSL/macros gaps

- [x] Step predicates in the DSL: `Always` / `ActionConstraint`
      components taking a `BeforeTerms` reader (`before.count`
      dynamic member, or `before(count)` through the handle),
      recording the fields read as the source frontend's
      labelled-tuple `before` parameter; no-`before` action
      constraint keeps its spelling. Macros: `@Always` /
      `@ActionConstraint` on a Bool method taking
      `before: BeforeState` (a single-field labelled tuple is
      not valid Swift, so the before state is a dynamic-member
      annotation type), generating the DSL component
- [x] Helpers in the DSL: `Helper` handles (one to four
      parameters), declaration travelling with call terms,
      purity/state-reading as the analyser's existing errors,
      recursion unspellable by construction. Macros:
      non-mutating returning methods are helpers (parameterless
      ones derived operators), member pre-scan for forward
      references, dependency-ordered derived/helper handles,
      recursion diagnosed at the call
- [x] Action arity to eight parameters in both frontends
      (analyser combination limit unchanged); `Switch` /
      `Case` / `DefaultCase` and bounded `ForEach` (`AllCases`,
      range, array/set term) in the DSL, lowering to the same
      statement AST; macro `switch` / `for` translation, with
      implicit case patterns typed from the subject's written
      annotation and diagnosed without one
- [x] Equivalence tests (Slice34Tests, 20 tests): step
      predicates, helpers (including Bool and 3/4-parameter,
      state-reading error), six- and eight-parameter actions,
      switch with default, for-in over allCases/range/set, in
      DSL and macros, each identical TLA+ and check results to
      the source frontend. The old macro helper diagnostic test
      became a recursion diagnostic test (helpers landed;
      expectation corrected, not weakened)

## Thirty-fifth slice: inductive invariant proving

- [x] `prove` / `proveTLA` / DSL `prove` API and `tla prove`
      CLI (`--invariant` subset selection, `--lemma`
      strengthening, exit 0 proved / 1 refuted / 3 undecided /
      2 error): discharge `Init => Inv` and
      `Inv /\ Next => Inv'` by counterexample-step search over
      every state satisfying the hypothesis (reachable or not),
      exact for the linear integer fragment via Fourier-Motzkin
      elimination, witnesses verified by exact evaluation,
      everything outside the fragment `undecided` with a reason
- [x] Examples and tests (Slice35Tests, 11 tests, plus an
      ExampleTests entry): guarded scalar and dictionary bank
      proved, unguarded bank refuted with a step, checker-passes
      but induction-needs-strengthening (`prove-strengthening.swift`,
      proved with `--lemma inSync`), initial-state refutation,
      nonlinear invariant undecided, no-invariant undecided,
      unknown lemma throws, invariant subset selection, TLA+
      module and DSL models proved
- [ ] TLAPM proper remains open above: proof syntax, temporal
      proving, backends, library lemmas

## Thirty-sixth slice: website/docs

- [x] Static site under `website/`, modelled on the tla-ts
      website's docs section (the original is a React/Vite app
      with playground and bug showcase; this is the
      dependency-free equivalent): seven Markdown pages
      (overview, quickstart, frontends, tags, CLI, conformance,
      design) in `website/content/`, built by
      `website/build_site.py` (python3 standard library only)
      into gitignored `website/dist/` plus `llms.txt`
- [x] No drift: example code is embedded from `Examples/` via
      `{{example:Name.swift}}` placeholders at build time,
      conformance numbers are pinned against
      `Conformance/README.md`, and internal links are checked —
      by the generator (fails the build) and by Slice36Tests
      (5 tests) in `swift test`
- [x] CI gains a `site` job (build + generated-pages check);
      `.github/workflows/pages.yml` deploys `website/dist` to
      GitHub Pages. Neither has run on GitHub yet (repository
      does not exist; Pages needs enabling). Playground and bug
      showcase remain open

## Thirty-seventh slice: corpus remainder

- [x] Full corpus remeasured and the 37 remaining failures
      reclassified: 17 are the predicate solver's logical
      semantics where TLC fails on left-to-right evaluation
      order (checker/init 5, next 8, unchanged 3, enabled 1),
      re-examined and kept as a deliberate deviation; the other
      20 fixed (Slice37Tests, 22 tests): primed expressions
      reached lazily (ENABLED over a lambda body, definition
      body `x'`, lazy argument read primed), CHOOSE ordering by
      string/model-value intern order, lazy-function edges
      (EXCEPT over infinite-domain constructor, DOMAIN forcing
      reducible interval bodies only, record selection forcing
      conversion, tuple binders with function values / plain
      binders), incomparable Nat/STRING and typed model values,
      smaller-set-first UNION membership, Any duplicates, Bags
      overflow, RandomElement over a function set, harness
      `-tool`, RECURSIVE operator-parameter rejection (SANY
      flagged bug; the Slice19 Fold expectation corrected to
      the rejection, not weakened)
- [x] Corpus: full 3280 batch 3243->3263 (98.9%->99.5%),
      20 gained and 0 regressed per-test; 900 batch
      893->895 (99.2%->99.4%). Remaining 17 failures are exactly
      the solver-order deviation; no parser/semantic gaps left
      in the eligible corpus. README, website numbers (pinned
      by Slice36Tests), and Conformance/README updated

## Thirty-eighth slice: liveness differential test vs real TLC

- [x] `Conformance/verify_liveness_with_tlc.py`: verdict-category
      comparison (ok / invariant / temporal / deadlock) against
      real TLC on the generated TLA+ + derived cfg, for the 18
      new models in `Conformance/liveness/` plus the temporal
      Examples (job/flap/signal and fair variants), each in
      default mode and with deadlock checking on both sides.
      Coverage: @eventually, @alwaysEventually,
      @eventuallyAlways, @leadsTo (incl. vacuous antecedent),
      WF vs SF, vacuous fairness, per-argument-instance
      fairness (enum and Int), terminal stuttering,
      safety+liveness together, deadlock+temporal reporting
      order
- [x] Result: 46/46 comparisons agree (23 models x 2 modes),
      state counts agree where both exhaust. No checker
      semantics mismatch; fairness interpretation (per argument
      instance) confirmed against TLC
- [x] Finding (harness): `derive_cfg` dropped the predicate of
      `<>[]P` (regex matched `<>` first and the bracket escape
      was wrong), putting P in the cfg as an INVARIANT — TLC
      reported invariant violations for signal/eventually-always
      models, masked by the coarse slice-27 comparison. Fixed;
      Slice38Tests pins our verdicts for all 23 models in both
      modes

## Thirty-ninth slice: wider prover fragment, strengthening suggestions

- [x] Fragment widened, soundness unchanged (infeasibility of
      the enlarged system is a proof; witnesses still verify
      exactly): array length / set cardinality as nonnegative
      abstract variables (`count`, `Len`, `Cardinality`,
      `isEmpty`, `first != nil`), append/tail exact shifts,
      insert/remove and union/intersect/difference cardinality
      bounds, relational collection and dictionary equalities
      read length- and entry-wise, dictionary totals as entry
      sums, quantified facts over enumerable domains
      (`\A a \in DOMAIN balances`), division/remainder by a
      constant (flooring and truncating sign cases), and a
      limited nonlinear reading (square tangent bundle proves
      lower bounds; upper bounds and general products stay
      undecided). Witnesses reconstruct arrays/sets of the
      witnessed length/cardinality
- [x] Strengthening suggestions: on a step refutation, Bool
      computed properties and unselected invariants are tried
      conjoined with the hypothesis (singles, then pairs,
      candidates capped at twelve); only a conjunction that
      actually proves is suggested. `proveWithSuggestions` /
      `proveTLAWithSuggestions` / DSL variant return
      `ProofAttempt`; the CLI prints a rerunnable
      `Strengthening candidate: --lemma NAME` line
- [x] Examples and tests (Slice39Tests, 12 tests, plus an
      ExampleTests entry): queue length invariant refuted
      alone with `totalBounded` suggested and proved with it
      (`Examples/prove-queue.swift`), unguarded queue refuted
      with a concrete 2 -> 3 queue, set cardinality and
      dictionary-sum conservation proved, division proved,
      square lower bound proved / upper bound undecided,
      suggestion hit / pair / clean miss, quantified
      dictionary invariant and TLA+ Len/Cardinality proved

## Fortieth slice: queue sequence-operation speed

- [x] Profiled the bounded queue (gprofng, release):
      retain/release ~25%, builtin dispatch (name split +
      argument map per Len/Head/Tail/Append) ~9% inclusive,
      Seq(S) membership re-deciding per element,
      checkComparable per model-value candidate
- [x] Optimisations, semantics unchanged (Slice40Tests, 6
      tests): sequence builtins dispatch by interned id
      (general path as fallback, Tail fast path only for
      side-effect-free arguments), Seq(S) range bound in the
      environment decided once per sequence, model-value
      pairs trivially comparable unless typed values of
      different types, byte-test isTypedModelValue and
      identifier marker check, one-pass per-state
      environment from cached variable ids, PickSuccessor
      guard arrays only when mentioned
- [x] Same-session interleaved release A/B, single worker:
      queue 1.07 s -> 0.58 s (median of seven), philosophers
      8.53 s -> 8.08 s (median of three), commit 70.5 s ->
      61.9 s (two runs each); state counts unchanged
      (44,044 / 128,889 / 282,251), peak RSS unchanged
      (~36 / ~44 / ~92 MB), corpus 900 batch 895/900
      (99.4%) unchanged, workers=1/2 agree on the queue

## Forty-first slice: smaller Value

- [x] Measured the layout: `.enumeration(typeName:caseName:)`
      was the widest `Value` case (two inline `String`s), making
      `Value` 33 bytes / 40-byte stride and `DictionaryEntry`
      80-byte stride. Compared alternatives: interned ids or one
      encoded string reach the same 24-byte stride but change
      the public case shape (interning also adds a registry);
      boxing every reference payload reaches 16-byte stride only
      by allocating per string/collection/model value and adding
      box retain/release to copies. Chose boxing only the
      enumeration payload (`indirect case enumeration`), keeping
      the public API and semantics: `Value` 17 bytes / 24-byte
      stride, `DictionaryEntry` 41 bytes / 48-byte stride
      (Slice41Tests, 3 tests: layout, enumeration
      equality/hash/fingerprint, workers=1/2 agreement)
- [x] Same-session interleaved release A/B, single worker,
      wall time including startup and peak RSS (queue median of
      seven, philosophers median of three, commit median of two
      runs each side): queue 0.60 s / ~35.8 MB -> 0.50 s /
      ~32.3 MB, philosophers 7.96 s / ~44.6 MB -> 6.92 s /
      ~41.0 MB, commit 61.44 s / ~91.8 MB -> 54.74 s /
      ~78.7 MB; state counts unchanged
      (44,044 / 128,889 / 282,251), corpus 900 batch 895/900
      (99.4%) unchanged, workers=1/2 agree on queue and
      philosophers

## Forty-second slice: borrowing through successor generation

- [x] Profiled philosophers (gprofng, release): retain/release
      ~38% of CPU. Attributed retain callers inside successor
      generation: `successors` itself ~26%, copying each
      `AnalyzedParameter` out of `zip(action.parameters, ...)`
      ~18%, `Environment.value(forID:)` returning a `Value`
      copy per identifier read ~16%, copying each `ActionPath`
      out of `action.paths.enumerated()` ~13%
- [x] Optimisations, semantics unchanged (Slice42Tests, 3
      tests): `successors` borrows the state body, action,
      model, combinations, and name tables, and threads the
      caller's environment `inout` with parameter bindings
      restored by trail, so one environment serves every
      action of a state expansion; parameters, paths, guards,
      and assignments are indexed in place instead of copied
      per combination; results carry the combination index
      instead of a copy of the argument array (instances and
      call descriptions are derived only where a trace,
      fairness set, or edge needs them); `identity(of:)`
      returns a nil key for the no-transform case instead of
      copying the state; the per-successor predicate helpers,
      `environment(for:)`, `Environment.withState`, the
      fingerprint/hash walks, and `callDescription` borrow
      their state/argument arrays
- [x] Same-session interleaved release A/B, single worker,
      wall time including startup (queue median of seven,
      philosophers median of three, commit median of two runs
      each side; commit runs were noisy, 52.02/52.36 s before
      and 53.85/49.04 s after, with a further RSS pair at
      52.67 s -> 48.70 s): queue 0.53 s -> 0.46 s,
      philosophers 6.89 s -> 4.70 s, commit 52.19 s ->
      51.45 s; peak RSS unchanged (~32.3 / ~41.3 / ~78.8 MB),
      state counts unchanged (44,044 / 128,889 / 282,251),
      corpus 900 batch 895/900 (99.4%) unchanged,
      workers=1/2 agree on queue and philosophers.
      Philosophers profile after: retain+release ~23% of CPU.
      What remains is identifier reads returning `Value`
      copies out of the environment and the successor body
      copy itself; a borrowing identifier path (or delta
      successors fingerprinted without materialising unchanged
      variables) is the next candidate

## Forty-third slice: THEOREM/PROOF proof syntax

- [x] Parser accepts THEOREM/LEMMA/PROPOSITION/COROLLARY
      (named or bare), ASSUME ... PROVE statements, and
      structured proofs: PROOF OBVIOUS / OMITTED /
      BY [ONLY] facts [DEF defs], step proofs
      (`<1>1. ... <1> QED`) with nested proofs and the
      SUFFICES/CASE/HAVE/PICK/TAKE/WITNESS/DEFINE step
      forms. Duplicate labels, steps after QED, a missing
      step period, an empty BY, and a stray PROOF are parse
      errors. The checker ignores theorems, as TLC does;
      a THEOREM-only module lowers like an ASSUME-only one
- [x] `proveTheoremsTLA` decomposes each proof into
      obligations (Slice43Tests, 10 tests): `Spec => []Inv`
      by induction when the antecedent unfolds to
      Init /\ [][Next]_vars, `Inv /\ [Next]_vars => Inv'`
      as the step half, state-predicate implications by
      the linear fragment (proof-introduced NEW/PICK/TAKE
      names are integer variables), a QED step from the
      discharged steps before it. OMITTED, liveness,
      PICK/WITNESS, unknown BY facts, and backend
      invocations (`BY SMTT(...)`) are unproven
      obligations with reasons, never proved. `tla prove`
      on a .tla module with theorems prints the
      obligations; exit 0 all proved, 1 refuted, 3 some
      unproven. Example: `Examples/prove-theorem.tla`
- [x] VM 615 tests pass (605 + 10), corpus 900 batch
      895/900 (99.4%) unchanged. Remaining TLAPM gap:
      backends (SMT/Isabelle/Zenon/PTL), library lemmas,
      temporal reasoning beyond invariant induction,
      ASSUME/PROVE in nested expression position, and
      proof-structure checking beyond the obligations
      each step generates

## Forty-fourth slice: SMT backend

- [x] External SMT solver fallback for proof obligations
      the linear fragment cannot decide (Slice44Tests, 11
      tests): branch conjunctions (step and implication)
      translated to SMT-LIB -- nonlinear integer arithmetic,
      quantification over Int/Nat/BOOLEAN/ranges and finite
      literal sets, dictionary entries and lengths as
      variables, division/remainder with a nonzero literal
      divisor in both floor and truncating semantics;
      untranslatable conjuncts dropped (enlarging only).
      `unsat` proves, `sat` refutes only after exact model
      verification, `unknown`/timeout/missing solver/sort
      conflict stays unproven with a reason. No solver
      bundled: discovery is $TLA_SMT_SOLVER, then z3/cvc5
      on PATH (z3 4.15.4 verified on the VM); real-solver
      tests skip when none is found, fake-solver scripts
      pin the contract. `tla prove --smt[=PATH]
      [--smt-timeout SECONDS]`, library `smt:` options, and
      `BY SMTT(...)` steps (discovering a solver even
      without the flag). Examples/prove-smt.tla,
      Examples/prove-nonlinear.swift

## Forty-fifth slice: robust solver-script launching

- [x] Shell-script solvers launch through their shell
      interpreter with the standard directories
      guaranteed on PATH (Slice45Tests, 6 tests): the
      fake-solver scripts failed on macOS when spawned
      directly from a temporary directory while passing
      on Linux, so the launch no longer depends on the
      execute bit, test-runner restrictions, or PATH
      resolution. Real solver binaries and non-shell
      shebang scripts launch directly, unchanged; a
      wrapper named z3 still receives z3's arguments
- [ ] macOS verification of this slice (Mac unreachable
      at slice time; bundle-sync and run the full suite
      there when it returns)

## Forty-sixth slice: temporal proof

- [x] Leads-to/eventually/always-eventually/
      eventually-always proof by WF1 and variant
      obligations under fairness, chained through
      intermediate predicates drawn from the model
      (Slice46Tests, 11 tests): `proveTemporal` /
      `proveTemporalTLA` for source tags and .cfg
      PROPERTYs, `Spec => P ~> Q` / `<>Q` / `[]<>Q` /
      `<>[]Q` THEOREM forms with the fairness checked
      against the antecedent, finite-domain obligations
      decided by exact enumeration (including TLA+
      string-state equality), checker lasso/exhaustion
      as a labelled fallback. Examples/prove-temporal.swift,
      Examples/prove-temporal.tla. No PTL calculus, no
      user-supplied variant/intermediate, strong fairness
      used only as weak
- [ ] macOS verification of this slice (Mac unreachable
      at slice time; bundle-sync and run the full suite
      there when it returns)

## Forty-seventh slice: SF1 and user-supplied variants

- [x] SF1 rule for strongly fair actions: WF1's
      enabledness obligation weakens to the premise
      `R /\ ~S ~> ENABLED <<A>>_vars \/ S`, proved by the
      same chain search with SF1 disabled inside it;
      SF1 reliance recorded and checked against a
      THEOREM antecedent's own fairness, with the theorem
      engine built per antecedent fairness (Slice47Tests,
      11 tests). The flap proves under SF and is refuted
      under WF, in source, macro, and THEOREM forms.
      Examples/flap-strong-fair.swift
- [x] User-supplied variant expressions, tried ahead of
      the automatic candidates and type-checked as Int:
      `/// @variant EXPR` source tag, `variant:` API
      argument (Swift or TLA+ expression), `tla prove
      --variant EXPR`, DSL `variant:` term with a DSL
      `proveTemporal(_:moduleName:...)` entry point, and
      macro `@Variant("EXPR")`. The transfer counter
      needs `3 * a + b`; without it only labelled finite
      exhaustion proves. Examples/prove-variant.swift.
      Finite-domain enumeration generalised to Bool/Int/
      enum literal equality, bare value reads,
      conditional change terms, and Bool-read untyped
      variables, so the TLA+ flap discharges by
      obligations
- [ ] macOS verification of this slice (Mac unreachable
      at slice time; bundle-sync and run the full suite
      there when it returns)

## Forty-eighth slice: user-supplied intermediates

- [x] Intermediate predicates for leads-to proof chains,
      tried as a named chain in order ahead of the
      automatic candidates (Slice48Tests, 9 tests):
      repeatable `/// @via EXPR` source tags, `via:` API
      arguments (Swift or TLA+ expressions), repeatable
      `tla prove --via EXPR`, DSL `via:` terms, and
      repeatable macro `@Via("EXPR")`. The sequential
      bank stages through `aliceBalance == 0`, which the
      candidate set cannot spell; without it only
      labelled finite exhaustion proves, and a wrong
      intermediate (`bobBalance == 0`) stays unproven.
      Dictionary-subscript enabledness is writable now
      (total domain cannot trap). Examples/prove-via.swift
- [ ] macOS verification of this slice (Mac unreachable
      at slice time; bundle-sync and run the full suite
      there when it returns)

## Forty-ninth slice: THEOREM temporal hints

- [x] Intermediate predicates and variants for THEOREM
      temporal obligations (Slice49Tests, 14 tests):
      `\* @variant EXPR` / repeatable `\* @via EXPR`
      annotations in the comment block above a THEOREM or
      one proof step (step overrides theorem; an
      annotation may name a module operator or a local
      DEFINE), `variant:`/`via:` arguments of
      `proveTheoremsTLA`, and `tla prove --variant/--via`
      now reaching theorems and overriding annotations.
      Structured proofs stage through intermediate
      leads-to steps closed at QED by transitivity.
      Malformed annotations are unproven obligations
      naming the annotation. The drain proves with
      `@variant 3 * a + b` and the record-field bank with
      `@via balances.alice = 0`; without the annotation
      each stays unproven (no exhaustion fallback in the
      theorem engine). Examples/prove-theorem-variant.tla,
      Examples/prove-theorem-via.tla. Fragment work it
      needed: record selection and EXCEPT `@` updates
      linearise as dictionary entries, literal dictionary
      values contribute entry constraints, conditionals
      in linear forms case-split with correlated side
      alternatives, always-changing assignments drop the
      ENABLED change conjunct, and candidate selection
      reads expression shape (TLA+ definitions carry a
      placeholder return type, hiding `Inv` and
      `AliceBalance` from the candidate sets)
- [ ] macOS verification of this slice (Mac permission
      not obtained for 2026-12-22; bundle-sync and run
      the full suite there when permitted)

## Fiftieth slice: temporal proof search speed

- [x] The unproven temporal search dominated the suite
      (Slice46-49 alone 7m41s of debug time; one
      two-counter model ~200 s through `tla prove`).
      Obligation outcomes are cached per engine by their
      exact statement (`Expr` is now Hashable; the edge
      cache keys structurally instead of by string dump),
      variant obligations are asked cheapest-first
      (decreasing over the one fair instance before
      non-increasing over every action), duplicate
      conjuncts are extracted once and the common
      single-alternative branch is built without product
      copying, constraint extraction and the invariant
      DNF branches are shared across actions/paths, the
      negated-goal DNF is hoisted out of the branch
      loops, predicate candidates and ENABLED
      expressions are computed once per engine, and
      Fourier-Motzkin variable selection counts
      occurrences once per round instead of recounting
      inside the comparison. Outcomes are unchanged:
      proved/unproven/refuted, reasons, and method
      strings all stand (Slice50Tests, 3 tests)
- [x] VM full suite 683 tests pass in 2m45s wall
      (test run 157.9 s; ~9 min before), the
      two-counter model 200 s -> 22 s, corpus 900
      batch 895/900 (99.4%) unchanged
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Fifty-first slice: syntactic fast paths in the obligation solver

- [x] Obligations settled by their own statement no
      longer reach Fourier-Motzkin: a goal that is a
      conjunct of the assumptions, follows from assumption
      conjuncts by monotonicity of a linear comparison
      (normalised primitive forms carry interval facts;
      bounds from several conjuncts combine), or follows
      by a case split on a disjunctive goal (the ENABLED
      shape) is discharged syntactically, in state
      implications and in step branches alike (an
      unchanged variable, a guard's monotonicity, a
      variant bound against its binding). Extracted
      constraints that already contradict each other on
      one normalised form are infeasible without
      elimination. Variant candidates the pending
      assumptions force below zero are pruned before the
      bounded obligation is spent on them. Only
      side-constraint-free linear comparisons are
      recognised -- the shapes the linear fragment would
      also decide -- so proved/unproven/refuted, reasons,
      and method strings are unchanged; an identical
      nonlinear conjunct is deliberately not taken
      (Slice51Tests, 5 tests)
- [x] VM full suite 688 tests pass in 1m40s wall
      (test run 91.6 s; 2m43s / 154.1 s before), the
      two-counter model 22.2 s -> 5.8 s through
      `tla prove`, corpus 900 batch 895/900 (99.4%)
      unchanged
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Fifty-second slice: early termination of refuted obligations

- [x] The temporal search reads only whether an
      obligation proved, so obligations now stop at the
      first undecided branch, alternative, path, or
      action (`provedOnly`): the remaining search could
      only upgrade unproven to refuted, which no caller
      reads. The enabledness obligation keeps the full
      search where its reason reports the counterexample
      state, cache entries separate the two modes, and a
      refutation found before any undecided branch is
      still returned as one. An edge whose preservation
      step is refuted skips its variant loop (the same
      witness refutes every non-increasing step), an SF1
      edge whose enabledness premise already failed
      stops trying variants no rule could discharge by,
      and Fourier-Motzkin returns infeasible as soon as
      a constant contradiction appears. Lemma-suggestion
      and invariant-hypothesis attempts, which also read
      only provedness, take the same path. Outcomes,
      reasons, and method strings are unchanged
      (Slice52Tests, 5 tests)
- [x] VM full suite 693 tests pass, test run 93.1 s ->
      68.4 s (wall 1m49.7s -> 1m29.3s including the
      incremental build), the two-counter model
      5.4 s -> 2.3 s through `tla prove`, corpus 900
      batch 895/900 (99.4%) unchanged
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Fifty-third slice: dominated-node pruning in the chain search

- [x] A frontier node B in the leads-to BFS is dominated
      for a target node S by an earlier-expanded node A
      when A implies B and B implies A or S, both
      syntactically over boolean combinations of linear
      comparisons (a disjunctive B splits into its
      disjuncts, so the candidate-or-target nodes are
      covered). The pending assumptions B /\ ~S and
      A /\ ~S then agree under the invariant, as do the
      preservation and variant non-increasing goals, so
      B ~> S discharges exactly when A ~> S does, and A
      was already tried first; pruning B's edge (goal
      edge included) cannot change the outcome, the
      chain found, or the closest reason. Pruning stands
      down while a strong-fair instance can discharge by
      SF1 (shape-sensitive premise search, preferred
      reason) and when a model name contains "SF1". A
      merely weaker node -- stronger A reached, but B
      does not imply A or S -- is not dominated: its
      preservation goal is weaker and it can be the
      essential staging predicate, pinned by a test
      whose proof chains through exactly such a node.
      Outcomes, reasons, and method strings are
      unchanged (Slice53Tests, 5 tests)
- [x] VM full suite 698 tests pass, test run
      71.8 s -> 59.7 s (wall 2m5.1s -> 1m29.0s including
      the incremental build), the two-counter model
      2.3 s -> 0.7 s through `tla prove`, corpus 900
      batch 895/900 (99.4%) unchanged
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Fifty-fourth slice: obligation-level normalisation cache

- [x] Temporal obligations are normalised before they
      are keyed and solved, so the shapes the chain
      search asks one obligation in share a cache entry:
      pending assumptions absorb (`(C \/ T) /\ ~T` is
      `C /\ ~T`, a disjunctive conjunct a conjunct
      already covers is redundant), conjunctions flatten
      and deduplicate, a negated disjunction splits,
      negated comparisons flip to the direct comparison
      (`~(a = 0)` is `a != 0`), comparison conjuncts the
      rest already imply by interval facts drop
      (`a >= 0` beside `a > 0`, never on the strength of
      a contradiction), and goal disjunctions absorb
      (`T \/ (C \/ T)` is `T \/ C`,
      `T \/ ((C \/ T) /\ v <= before)` is
      `T \/ (C /\ v <= before)`). The step key no longer
      carries the goal name, which only labels a
      counterexample no caller reads, and the variant
      pruning check is cached by canonical pending
      assumptions. An exact-statement key is tried
      first, so repeats in one shape do not pay for
      normalising again. Implied goal disjuncts are
      deliberately not dropped: that was observed to
      discharge an edge the unnormalised statement left
      unproven, changing the chain and the method
      string, so the line is drawn at rewrites whose
      DNF branches the solver already enumerates alike.
      Outcomes, reasons, and method strings are
      unchanged (Slice54Tests, 8 tests)
- [x] VM full suite 706 tests pass, test run
      59.2 s -> 57.4 s (wall 68 s -> 66 s, both
      incremental; the run is dominated by checker
      tests the temporal prover does not touch), the
      two-counter model 0.61 s -> 0.62 s per run over
      10 runs through `tla prove` -- no measurable gain
      there, honestly: dominated-node pruning already
      removes most duplicate edges in that model, so
      the shared entries are the ones pruning stands
      down for (strong fairness, non-comparison
      candidates). Corpus 900 batch 895/900 (99.4%)
      unchanged
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Fifty-fifth slice: Fourier-Motzkin elimination speed

- [x] Elimination ran over string-keyed coefficient
      dictionaries, hashing every variable name on every
      round (occurrence counts, the partition lookup, each
      combined coefficient, the back-substitution scan).
      Constraints now convert once to indexed form --
      variables by index in a name table (listed variables
      first, unlisted names appended and never eliminated,
      as before), terms sorted by variable -- and the
      rounds are array scans and merges: occurrence counts
      are taken during conversion and maintained
      incrementally (removed constraints subtracted,
      generated ones added), the eliminated variable's
      coefficient is carried from the partition instead of
      looked up per pair, stages retain only the
      constraints mentioning their variable instead of the
      whole system, and one scan of a combined constraint
      covers the magnitude cap, the normalisation gcd,
      and zero coefficients. The elimination order,
      generated constraints and their order, both caps,
      and the back-substitution choices are unchanged, so
      proved/unproven/refuted, reasons, method strings,
      and the counterexample witness stand (Slice55Tests,
      5 tests, including the dense cap reason and the
      exact refutation state). One crash fixed on the
      way: a combination whose right-hand-side product
      overflowed `Int` trapped; it is now the
      coefficients-grew-too-large undecided, as are
      `Int.min` coefficients in normalisation and
      back-substitution bounds
- [x] Measured interleaved against the pre-slice binary,
      10 runs each through `tla prove`: a dense
      pairwise-difference model that hits the constraint
      cap, 8 counters 0.299 s -> 0.196 s and 14 counters
      0.951 s -> 0.810 s (gprofng: `solveLinear` 32.6% ->
      19.8% of the 14-counter run); the two-counter model
      unchanged within noise around 0.62 s, its
      obligations being mostly discharged before
      elimination. VM full suite 711 tests pass, test run
      59.5 s before and after (wall 68.3 s -> 67.8 s; the
      run is dominated by checker tests elimination does
      not touch). Corpus 900 batch 895/900 (99.4%)
      unchanged
- [x] Tried and reverted, measured: binary search for
      the partition coefficient (term lists are short;
      14-counter dense 0.808 s -> 0.825 s), floor-division
      coefficient normalisation (`2x <= 3` to `x <= 1`;
      exact over the integers but no gain, and it can
      move a cap undecided to decided), and choosing the
      variable by smallest positive-times-negative count
      instead of sparsest occurrence (no gain, and it
      changes elimination order, witnesses, and cap
      outcomes). Redundant-constraint removal stays out
      for the same cap reason: pruning the dense system
      to a decidable one would change its undecided
      outcome, which this slice does not do
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Fifty-sixth slice: synthesised strengthening lemmas

- [x] When the named strengthening search (Bool computed
      properties, unselected invariants) finds nothing on a
      step refutation, linear predicates are synthesised
      from the counterexample and searched the same way:
      pair differences and sums pinned to their initial
      values, one-sided variants, and single-variable bounds
      from the initial/counterexample values, over the
      integer variables (capped at ten). Candidates must
      hold in every initial state (checked exactly); singles
      must also fail in the counterexample before-state (one
      holding there cannot prove), pairs are drawn from a
      capped pool with capped attempts. A candidate is
      suggested only when the conjoined proof succeeds, so
      a genuinely false invariant gets no suggestion.
      Named lemmas stay preferred; synthesis runs only when
      the named search found nothing
- [x] Surface: `ProofAttempt.synthesizedLemmas`, rendered in
      the frontend's syntax (`x == y` Swift/DSL, `x = y`
      TLA+); CLI prints a distinct
      `Synthesized strengthening lemma:` line (the lemma is
      not in the model, so it is not a rerunnable `--lemma`
      flag). `Examples/prove-synthesized.swift` synthesises
      `a + b == 6` for a transfer model. Slice56Tests
      (6 tests: equality, sum, pair, false invariant gets
      nothing, named preference, TLA+ rendering) plus an
      example test; existing assertions unchanged
- [x] VM full suite 718 tests pass (711 + 7, test run
      61.5 s); corpus 900 batch 895/900 (99.4%) unchanged,
      failures still the 5 verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Fifty-seventh slice: synthesised lemma atoms widened

- [x] Candidate generation now runs over atoms, not just
      integer variables: dictionary entries
      (`balances[.alice]`), array lengths and set
      cardinalities (`queue.count`, `pending.count`), and
      Bool variables, capped at ten atoms and six flags.
      Pair sums/differences also get the weakest bound
      that still excludes the counterexample
      (`queue.count + received.count <= 3` from an initial
      total of 0 and a counterexample total of 4), Bool
      candidates cover a pinned flag, pair
      equivalence/disequivalence, and guarded bounds
      (`!open || x <= 2`), and coefficient forms
      (`a == 2 * b`, `2 * a + b`) are tried pinned,
      one-sided, and counterexample-excluding. Rendering
      follows the frontend (`balances["alice"] + ... = 6`,
      `Len(queue)`, `Cardinality(pending)`, `~open \/ ...`
      for TLA+). The contract is unchanged: initial-state
      holding is checked exactly and a candidate is
      suggested only when the conjoined proof succeeds
- [x] Fragment support the Bool candidates need: typed
      Bool variables are 0/1 proof variables (leaf,
      negation, equality/disequality against literals and
      each other, with bounds; untyped TLA+ variables stay
      with finite-domain enumeration, since a non-Bool
      value there would make a 0/1 key invent
      contradictions), a literal `false` conjunct makes
      its branch infeasible, and `contains` / membership
      in a collection variable witnesses cardinality >= 1
- [x] `Examples/prove-synthesized-dict.swift` synthesises
      the dictionary total. Slice57Tests (8 tests:
      dictionary sum, queue-length bound, set-cardinality
      bound, Bool guarded bound, Bool pinned flag,
      coefficient lemma, TLA+ dictionary rendering, false
      dictionary invariant gets nothing) plus an example
      test; existing assertions unchanged
- [x] VM full suite 727 tests pass (718 + 9, test run
      80.9 s); corpus 900 batch 895/900 (99.4%) unchanged,
      failures still the 5 verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Fifty-eighth slice: counterexample-guided lemma synthesis

- [x] When singles and pairs of synthesised candidates do
      not prove, the search now iterates CEGIS-style:
      conjoin a candidate excluding the current
      counterexample, prove again in full, and let the new
      counterexample drive the next candidate, backtracking
      over candidate choices. Bounded at five lemmas per
      conjunction, twelve candidate choices per
      counterexample, and 48 proof attempts in all;
      conjunctions already tried are not retried under a
      different addition order, and an undecided child is a
      dead end (no counterexample to guide the search). The
      contract is unchanged: a conjunction is suggested
      only when its proof actually succeeds
- [x] `Examples/prove-synthesized-cegis.swift`: three synced
      counter pairs, each needing its own relation, so no
      single lemma or pair proves; the iteration synthesises
      `a == b, c == d, e == f` (CLI exit 1 with the three
      lemmas on the synthesized line). Slice58Tests (3 tests:
      three lemmas, four lemmas, false invariant still gets
      nothing) plus an example test; existing assertions
      unchanged
- [x] VM full suite 731 tests pass (727 + 4, test run
      59.6 s); corpus 900 batch 895/900 (99.4%) unchanged,
      failures still the 5 verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Fifty-ninth slice: quantified synthesised lemmas

- [x] A dictionary with three or more integer entries now
      gets quantified aggregate candidates, strongest
      first: the pinned total
      (`balances.values.reduce(0, +) == 9`), the sign facts
      (`balances.values.allSatisfy { $0 >= 0 }` / `{ $0 <= 0 }`),
      all-entries bounds at the initial extremes, a few
      steps toward the counterexample extreme, and the
      weakest bound excluding it, then the weakest,
      one-sided, and stepped total bounds. Internally they
      are the expanded sum / conjunction over the entry
      atoms, exactly what the linear fragment decides;
      the quantified Swift rendering is used only when the
      dictionary type fixes the key domain to exactly
      those entries, otherwise (an untyped TLA+ variable)
      the rendering is the expanded form. Entries are
      capped at sixteen so the expanded conjunction stays
      within the fragment's branch budget, and the pair
      pool / attempt cap widen when aggregates are present
      so they do not crowd out the pair shapes. Array and
      set element aggregates are not generated: their
      length and domain vary and the fragment has no
      element-sum proof variable, so they stay outside the
      candidate shapes rather than being guessed at. The
      contract is unchanged: a candidate is suggested only
      when conjoining it actually proves
- [x] `Examples/prove-synthesized-total.swift`: three
      accounts, where no pair sum is preserved; the
      iteration synthesises the total and the nonnegative
      all-entries bound (CLI exit 1 with both lemmas on
      the synthesized line). Slice59Tests (5 tests: the
      three-account total pair, an all-entries bound
      alone, a total bound with the sign fact, the TLA+
      expanded rendering, a false invariant still getting
      nothing) plus an example test; existing assertions
      unchanged
- [x] VM full suite 737 tests pass (731 + 6, test run
      62.2 s); corpus 900 batch 895/900 (99.4%) unchanged,
      failures still the 5 verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Sixtieth slice: element-sum proof variables

- [x] `queue.reduce(0, +)` / `pending.reduce(0, +)` /
      `balances.values.reduce(0, +)` are model syntax
      (parser, type checking, evaluation with overflow
      trapping as Swift does, DSL `queue.sum` /
      `pending.sum`), printed in TLA+ through recursive
      `ElementSumSeq` / `ElementSumSet` /
      `ElementSumValues` operators emitted only for the
      shapes a model reads (names reserved in analysis);
      the generated module round-trips through the TLA+
      frontend. The quantified total slice 59
      synthesises is now ordinary syntax
- [x] Fragment: an element-sum proof variable per integer
      collection (and dictionary-entry collection), with
      exact update relations -- append adds, tail
      subtracts the head element variable (shared with
      `queue.first`, the unwrapped `guard let` binding,
      and `queue[0]`), insert/remove split on membership,
      an array update swaps the old element for the
      value, concatenation adds, a conditional
      collection splits by its condition, a dictionary
      total is the expanded entry sum through updates,
      and a relational collection equality links sums as
      well as lengths. Unrelatable shapes (a set literal
      with a repeated non-literal element, union /
      intersection / difference) stay undecided.
      Witness reconstruction rebuilds length, element
      sum, and elements together
- [x] Synthesis: element-sum atoms beside the count
      atoms, search budgets widened for element-sum
      forms as for quantified aggregates;
      `Examples/prove-element-sum.swift` synthesises
      `queue.reduce(0, +) + received <= 10` (CLI exit 1
      with the lemma on the synthesized line, and adding
      it as an invariant proves). Slice60Tests (12 tests:
      append, consume cancellation, set insert/remove,
      array update, dictionary values, repeated set
      literal undecided, queue/set synthesis, false
      invariant gets nothing, compile/check/generate,
      DSL equivalence, generated-TLA+ round-trip) plus
      an example test; existing assertions unchanged
- [x] VM full suite 750 tests pass (737 + 13, test run
      68.7 s); corpus 900 batch 895/900 (99.4%) unchanged,
      failures still the 5 verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Sixty-first slice: allSatisfy bounds

- [x] `queue.allSatisfy { $0 >= 0 }` / `pending.allSatisfy
      { $0 <= 3 }` / `balances.values.allSatisfy
      { $0 >= 0 }` are model syntax (parser with `$0` and
      named closure parameters, type checking restricting
      the predicate to a linear comparison bound on the
      element and the collection to `[Int]` / `Set<Int>` /
      Int-valued dictionary values, evaluation), printed
      in TLA+ as the bounded universal with a freshened
      binder; the generated module round-trips through
      the TLA+ frontend. DSL `queue.allSatisfy { ... }` /
      `pending.allSatisfy { ... }` /
      `balances.allValuesSatisfy { ... }` (plus
      `balances.valuesSum`), and the macros frontend
      translates `reduce(0, +)` and `allSatisfy` closures;
      DSL/macro/source generate byte-identical TLA+.
      Unsupported predicate shapes are named semantic
      errors
- [x] Fragment: a holding bound constrains the
      collection's generic element (keyed by collection
      expression and predicate), every known dictionary
      entry, and for a constant bound the element sum
      against the count; recursion over append/insert,
      concat, and conditional collections, generic-only
      for tail/remove, written value plus generic for an
      array update. A negated bound splits over where the
      violating element can come from (old element,
      appended/inserted/written value, literal element,
      updated entry through nested updates; empty literal
      infeasible; an unreadable case stays unconstrained,
      never dropped). Branch post-processing bounds the
      branch's element-index, dictionary-entry,
      other-predicate generic, and contained-element
      readings from a holding bound. SMT drops the
      conjunct (sound; undecided when the bound is
      needed)
- [x] Synthesis: all-elements bound candidates over
      integer arrays and sets (sign facts, initial
      extreme, stepped, weakest excluding), after the
      cheaper shapes with widened budgets;
      `Examples/prove-all-satisfy.swift` synthesises
      `queue.allSatisfy { $0 >= 0 }` (CLI exit 1 with the
      lemma on the synthesized line, and adding it as an
      invariant proves). Slice61Tests (12 tests:
      append/tail, hypothesis bounds head, set
      insert/remove, array update, dictionary values,
      false bound refuted, unsupported rejected,
      compile/check/round-trip, named closure and guard,
      synthesis, DSL equivalence, macro equivalence) plus
      an example test; existing assertions unchanged
- [x] VM full suite 763 tests pass (750 + 13, test run
      61.4 s); corpus 900 batch 895/900 (99.4%) unchanged,
      failures still the 5 verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Sixty-second slice: real TLC / SANY re-verification

- [x] Re-ran `Conformance/verify_with_tlc.py` (official tla2tools
      v1.8.0 + Temurin JRE 21, fetched to a temp dir, not
      committed) over every example added since slice 27 —
      temporal, variant/via, synthesized-lemma, element-sum, and
      allSatisfy models included: **42/42 models agree** (35
      generated Swift models SANY-parsed and TLC-checked with
      verdict and, when exhausted, distinct-state count compared;
      7 hand-written `Examples/*.tla` modules under their own or a
      derived `.cfg`, THEOREM statements appended as PROPERTY
      definitions so TLC checks them). Liveness differential
      re-run: 46/46 comparisons agree (23 models x 2 modes)
- [x] Harness fixes the re-run needed: unbounded prover examples
      (`prove-all-satisfy`, `prove-element-sum`,
      `prove-nonlinear`, `prove-theorem.tla`) previously sent TLC
      into an unbounded search that never finished (and filled a
      small tmpfs `/tmp` with state files); they now cross-check
      depth-bounded (`-dfid 8`, no violation, no count compare,
      labelled per line). DFID distinct count is the final total,
      not the initial-states line. Theorem subjects are not
      misclassified as invariants in a derived cfg. Harness logic
      pinned by `Conformance/test_verify_with_tlc.py` (7 tests)
- [x] Documented extension found: `Examples/prove-smt.tla` uses
      `BY SMTT`, which SANY rejects as an unknown operator; the
      harness accepts exactly that error for that module.
      No generated-TLA+ defects found this time
- [x] VM full suite 763 tests pass (unchanged count; harness
      tests are Python), corpus 900 batch 895/900 (99.4%)
      unchanged, failures still the 5 verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Sixty-third slice: website playground

- [x] Static playground page (`website/content/playground.md`,
      in the navigation and linked from the overview): pick one
      of eight shipped examples (counter and bounded counter,
      bank transfer and its guarded twin, job with and without
      fairness, signal, bounded queue — invariant and temporal
      violations beside exhausted proofs), read and edit the
      Swift source in a textarea, and see the generated TLA+,
      the check verdict with its counterexample trace, the exit
      code, and the explored-state count. Editing marks the
      TLA+ and check result stale (they describe the unedited
      example); reset, download of the edited model
      (`model.tla.swift`), and copy of the `swift run tla ...`
      command are the path from an edit to a real verdict.
      `#example=<file>` deep-links an example; without
      JavaScript the first example renders statically
- [x] Decision recorded (website/README.md, playground page):
      no live Wasm checker for now. It would need a Swift Wasm
      SDK build of a library using Foundation threading (the
      dedicated large-stack thread), subprocesses for the SMT
      backend, and a SwiftSyntax macro plugin — a porting
      effort of its own, against the site's dependency-free
      static shape. Results are pre-generated instead:
      `website/playground.json` is captured from real `tla`
      runs by `website/generate_playground.py`,
      `build_site.py` fails if an entry's source drifted from
      `Examples/`, and Slice63Tests (2 tests) pins every
      entry's source, generated TLA+, check text, exit code,
      and explored-state count against the library's
      `compile`/`check`. The `llms.txt` rendering lists the
      examples and verdicts as text. CI's site job checks
      `playground.html` exists; Pages already triggers on
      `website/**` and `Examples/**`
- [x] VM full suite 765 tests pass (763 + 2); site builds
      (8 pages + llms.txt); corpus 900 batch 895/900 (99.4%)
      unchanged, failures still the 5 verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [ ] Live in-browser checking (Wasm port) remains open

## Sixty-fourth slice: website bug showcase

- [x] Bug showcase page (`website/content/showcase.md`, in the
      navigation and linked from the overview and the
      playground): six classic bugs as broken/fixed pairs of
      shipped examples — negative balance (bank transfer),
      check-then-act race (new `Examples/race.swift` /
      `race-fixed.swift`: both checks pass before either booking
      lands, the seat is sold twice; fused check-and-book
      exhausts), lock-order deadlock (new
      `Examples/deadlock.swift` / `deadlock-fixed.swift`:
      opposite acquisition orders deadlock under
      `-checkDeadlock`, one global order exhausts),
      starvation without fairness (job), duplicate delivery,
      and unbounded growth (bounded queue). Each broken twin
      shows its counterexample trace and exit code 1, each
      fixed twin its exhausted state space and exit code 0,
      with the run command; twins that are playground examples
      deep-link into the playground
      (`playground.html#example=<file>`, five links)
- [x] No drift, same contract as the playground:
      `website/showcase.json` is captured from real `tla` runs
      by `website/generate_showcase.py` (which fails if a twin's
      exit code is not the expected one), `build_site.py` fails
      if a source drifted from `Examples/` or an exit code is
      wrong, and Slice64Tests (2 tests) pins every pair's
      source, check text, exit code, and explored-state count
      against the library's `check`, requiring the broken twin
      to be a violation and the fixed twin to exhaust.
      ExampleTests gains the deadlock and race pairs. The
      `llms.txt` rendering lists the pairs and verdicts as
      text. CI's site job checks `showcase.html` exists
- [x] VM full suite 769 tests pass (765 + 2 + 2); site builds
      (9 pages + llms.txt); corpus 900 batch 895/900 (99.4%)
      unchanged, failures still the 5 verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [ ] Live in-browser checking (Wasm port) remains open

## Sixty-fifth slice: arbitrary expressions as BY facts

- [x] `PROOF BY expr, ... [DEF defs]` (the TLAPM form):
      a BY fact may be an arbitrary expression -- a
      comparison, an operator application, a parenthesised
      definition, a temporal formula -- parsed with the
      ordinary expression parser (commas inside the
      expression do not split the fact list; `<>P` and
      `<<x, y>>` are expressions, not step references).
      Each expression fact is discharged from the context
      (ASSUME items, discharged steps, earlier BY facts in
      the same list, in order) before it may be assumed
      for the goal; a refuted or undecided fact keeps the
      obligation unproven with the fact named in the
      reason (`BY FALSE` proves nothing). A `SMTT` fact
      anywhere in the list requests the SMT backend for
      the expression facts too. Bare names keep their old
      meaning (discharged step, earlier proved theorem,
      definition, backend; other backend names such as
      `Zenon`/`Isa(...)` stay unproven), so a definition
      used as a fact is written `BY (Inv)`
- [x] Modus ponens recognition: an established
      implication whose antecedent (or each conjunct)
      matches an established fact exactly closes the goal,
      so a proved BY fact `Spec => <>Q` closes `<>Q`
      under `ASSUME Spec`. Soundness fix found on the
      way: initial/preservation facts now close
      `Spec => []Inv` only when the antecedent itself
      covers the spec -- `Init => []Inv` with those facts
      supplied by steps or BY expressions stays unproven
- [x] Example `Examples/prove-by-fact.tla` (temporal fact
      by modus ponens, chained facts, parenthesised
      definition); Slice65Tests (12 tests). README and
      website CLI page updated; the TLAPM gap no longer
      includes BY facts being names only
- [x] VM full suite 781 tests pass (769 + 12); site
      builds (9 pages + llms.txt); corpus 900 batch
      895/900 (99.4%) unchanged, failures still the 5
      verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [x] Real TLC/SANY re-verification (done in slice 77) including the new
      `prove-by-fact.tla` example (no Java in the VM;
      the slice-62 count of 42/42 predates it)

## Sixty-sixth slice: USE/HIDE context steps

- [x] `USE facts [DEF defs]` / `HIDE facts [DEF defs]`
      proof steps (named, anonymous `<1>.`, unnamed
      `<1> USE ...`): adjust the context for the rest of
      the proof sequence, scoped to it (a nested proof's
      USE/HIDE does not leak out). Atomic application;
      unknown facts/definitions/steps, an undischarged
      step, a backend name, and a HIDE of a fact not in
      context are unproven obligations naming the item.
      The steps take no proof
- [x] USE under the BY contract: expression facts are
      discharged from the context and earlier facts in
      the list (the step's DEF part unfolds first)
      before they may be assumed (`USE FALSE` assumes
      nothing); named facts must already be proved; a
      bare definition name unfolds and asserts nothing
- [x] HIDE only narrows: facts are removed, definitions
      fold (module, parameterised, and local DEFINE;
      induction/temporal obligations mentioning a hidden
      definition stay unproven naming it, while exact
      matches, discharged step facts, and leads-to
      chains still close). A narrowed obligation that is
      not discharged is unproven, never refuted. An
      explicit BY citation (`BY <1>1`, `BY DEF Inv`)
      brings a hidden fact or definition back for that
      leaf. Definitions start usable (unlike TLAPM), so
      `USE DEF` undoes `HIDE DEF`
- [x] Soundness fixes found on the way: a proved
      ASSUME/PROVE lemma or step establishes
      `assumptions => goal`, not the bare goal (citing it
      where the assumption does not hold proved the goal
      before); a literal `TRUE` goal discharges directly
- [x] Example `Examples/prove-use-hide.tla`;
      Slice66Tests (14 tests). README and website CLI
      page updated; the TLAPM gap no longer includes
      USE/HIDE
- [x] VM full suite 795 tests pass (781 + 14); site
      builds (9 pages + llms.txt); corpus 900 batch
      895/900 (99.4%) unchanged, failures still the 5
      verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [x] Real TLC/SANY re-verification (done in slice 77) including the new
      `prove-by-fact.tla` and `prove-use-hide.tla`
      examples (no Java in the VM; the slice-62 count
      of 42/42 predates them)

## Sixty-seventh slice: nested ASSUME/PROVE

- [x] ASSUME/PROVE in the nested positions SANY
      allows: an assumption item inside another ASSUME
      list (labelled `lbl :: ASSUME ... PROVE ...` or
      not) and a `SUFFICES ASSUME ... PROVE ...` step
      (unnamed step keywords `SUFFICES`/`CASE`/`HAVE`/
      `PICK`/`TAKE`/`WITNESS`/`DEFINE`/`ASSUME` now
      parse as steps too). Also accepted as a
      BY/USE/HIDE expression fact under the
      discharge-before-assume contract. Not a general
      expression: a definition body stays a parse
      error, as in SANY
- [x] A nested ASSUME/PROVE desugars to the statement
      it makes: consecutive plain assumptions conjoin
      as one antecedent (the preservation shape keeps
      `Inv /\ [Next]_vars => Inv'`), `NEW CONSTANT
      n \in S` quantifies over its domain, so
      assumptions and introduced names stay inside
      and never leak into the enclosing context.
      `NEW VARIABLE`/`STATE`/`ACTION`/`TEMPORAL` in
      nested position and new-operator introductions
      are parse errors naming the limitation; the kind
      keyword may stand without NEW (`CONSTANT x \in S`)
- [x] SUFFICES ASSUME/PROVE: the statement
      `assumptions => goal` must imply the current
      goal, then the PROVE part becomes the goal with
      the assumptions and introduced names in context
      for the remaining steps of the proof sequence
      only (the step's own proof gets a context copy,
      so context steps inside it cannot leak either).
      QED `[]Inv` closes from the assumed Init and
      [][Next]_vars plus discharged initial and
      preservation steps; the ASSUME form of the
      preservation step (`ASSUME Inv, [Next]_vars
      PROVE Inv'`) discharges as the step half
- [x] Obligation intro rules: a universal goal is
      discharged by introducing fresh binders with
      their domain memberships (a binder shadowing a
      model/context name is not introduced), and an
      implication goal outside the induction/temporal
      shapes by introducing its antecedent conjuncts.
      Temporal/primed/impure assumption conjuncts are
      dropped in `proveImplication` (proving from the
      rest is sound; a refutation under the rest is
      downgraded to unproven), so state-predicate
      steps under an assumed [][Next]_vars discharge
- [x] Soundness fix found on the way:
      `antecedentCoversSpec` accepted any spec-shaped
      antecedent, so `(x = 0 - 5 /\ [][Next]_x) =>
      []Inv` was proved by induction over the model's
      initial states; likewise a different boxed
      action counted as the preservation step. Both
      now require the expanded Init conjuncts and the
      model's own Next boxed over all variables
- [x] Example `Examples/prove-nested-assume.tla`;
      Slice67Tests (14 tests). Two Slice44 SMT tests
      adjusted with reasons recorded: binder
      introduction lets the linear fragment refute /
      prove their quantified goals before the solver
      is consulted, so the bogus-model and
      script-shape cases now use obligations that
      still reach SMT. README, website CLI page, and
      docs/modeling.md updated; the TLAPM gap no
      longer includes nested ASSUME/PROVE
- [x] VM full suite 809 tests pass (795 + 14); site
      builds (9 pages + llms.txt); corpus 900 batch
      895/900 (99.4%) unchanged, failures still the 5
      verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [x] Real TLC/SANY re-verification (done in slice 77) including the new
      `prove-nested-assume.tla` example (no Java in
      the VM; the slice-62 count of 42/42 predates it)

## Sixty-eighth slice: step-structure checking

- [x] TAKE checked against the goal: only binders of a
      universal goal (domains matching modulo DEFINE /
      operator unfolding, renaming allowed, partial
      TAKE leaves the remaining binders quantified),
      introduced names fresh (no shadowing a variable,
      constant, operator, definition, or a name the
      facts/goal read). The remaining goal is the body
      under the introduced names. Previously TAKE
      introduced its names unconditionally, so
      `THEOREM x = 5` with `TAKE x \in {5}` proved
- [x] WITNESS checked against the goal: only witnesses
      for an existential goal, annotated domains must
      match the binders, memberships discharged (by
      the step's proof when it has one) before the goal
      becomes the body under the witnesses; a
      membership that does not hold is unproven, never
      a refutation of the theorem. Partial WITNESS
      leaves the remaining binders quantified
- [x] PICK introduces names only from a matching
      existential already in context (assumed or
      discharged, body matching up to renaming) or
      from its own proof of the existential; fresh
      names, memberships and body enter the context.
      PICK/WITNESS are no longer outside the fragment
- [x] CASE exhaustiveness: a discharged CASE records
      `assumption => goal` for the goal it stood
      against, and the goal closes from CASE steps
      only when the assumptions are exhaustive (a
      complementary pair, an assumption already in
      context, or a disjunction the fragment
      discharges). One case alone closes nothing
      unless its assumption is itself discharged.
      HIDE of a CASE step removes its implication; a
      BY citation brings it back for that leaf.
      SUFFICES likewise records its implication as the
      fact it establishes
- [x] DEFINE may not shadow: parameterless only
      (parameterised is unproven naming the limit),
      fresh name, no duplicate or sibling mention in
      one step, atomic. Previously `DEFINE x == 5`
      rewrote the goal `x = 5` to `5 = 5` and proved
- [x] QED/BY reference integrity: a BY/USE/HIDE step
      citation must name a discharged step that
      established a fact; citing a TAKE/WITNESS/
      DEFINE/USE/HIDE step, a future step, the QED
      step itself, or an undischarged step is unproven
      naming the reference. Step forms (SUFFICES/CASE/
      HAVE/PICK/TAKE/WITNESS/DEFINE) are parse errors
      as theorem statements, as in SANY
- [x] Membership goals in the fragment: negated
      `Nat`/`Int` membership constraints (`x \notin
      Nat` is `x <= -1`, `x \notin Int` infeasible for
      an integer form), so `x \in Nat` discharges from
      `x >= 3` -- what WITNESS memberships need
- [x] Example `Examples/prove-step-structure.tla`;
      Slice68Tests (11 tests). README, website CLI
      page, and docs/modeling.md updated; the TLAPM
      gap no longer includes step-structure checking
- [x] VM full suite 820 tests pass (809 + 11); corpus
      900 batch 895/900 (99.4%) unchanged, failures
      still the 5 verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [x] Real TLC/SANY re-verification (done in slice 77) including the new
      `prove-step-structure.tla` example (no Java in
      the VM; the slice-62 count of 42/42 predates it)

## Sixty-ninth slice: tuple binders in TAKE/PICK/WITNESS

- [x] TAKE/PICK tuple binders checked componentwise
      under the sixty-eighth slice's contract: binder
      shape (plain versus tuple, tuple arity) and
      domain match the goal/fact binder (modulo
      DEFINE/operator unfolding, component renaming
      allowed), every introduced component name
      fresh (duplicates included); the tuple
      membership `<<a, b>> \in S` enters the context.
      Partial TAKE over mixed binders leaves the rest
      quantified; a universal tuple goal also
      discharges by introduction outright
- [x] WITNESS for a tuple binder read componentwise:
      a tuple literal's elements (arity must match)
      or `value[1]`, `value[2]`, ... for any other
      expression; the whole witness's membership is
      discharged first, a false membership unproven,
      never a refutation. Partial WITNESS over mixed
      binders leaves the rest quantified
- [x] Fragment: tuple membership decomposes over a
      product set (negation: one component out;
      wrong arity never in the product) and over a
      set of tuples; a non-literal `pair \in Nat \X
      Nat` decomposes positively through
      `pair[1]`/`pair[2]` (its negation stays
      uninterpreted). A quantified leaf over a
      finite tuple domain (set of tuples, product of
      finite factors) enumerates componentwise
- [x] Example `Examples/prove-tuple-binders.tla`;
      Slice69Tests (8 tests). README, website CLI
      page, and docs/modeling.md updated
- [x] VM full suite 828 tests pass (820 + 8); corpus
      900 batch 895/900 (99.4%) unchanged, failures
      still the 5 verdict-differences
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [x] Real TLC/SANY re-verification (done in slice 77) including the new
      `prove-tuple-binders.tla` example (no Java in
      the VM; the slice-62 count of 42/42 predates it)

## Seventieth slice: library lemmas

- [x] Registry of 22 named lemmas for Naturals
      (`NatSubsetInt`, `NatNonnegative`, `NatAddClosed`),
      Integers (`IntAddClosed`, `IntSubClosed`,
      `IntNatOrNeg`, `IntSquareNonnegative`,
      `IntLeTransitive`), Sequences (`LenInNat`,
      `AppendLen`, `ConcatLen`, `TailLen`,
      `EmptySeqLen`), and FiniteSets
      (`CardinalityInNat`, `EmptySetFinite`,
      `EmptyCardinality`, `SingletonCardinality`,
      `SingletonFinite`, `UnionFinite`,
      `UnionCardinalityLe`, `IntersectCardinalityLe`,
      `DifferenceCardinalityLe`), citable bare or
      qualified (`BY Sequences!LenInNat`) as BY/USE/HIDE
      facts when the owning module is EXTENDS-ed
      (directly, through a sibling module, or through
      the standard hierarchy: Integers/Sequences/
      FiniteSets bring Naturals). Citing one whose
      module is not extended is unproven naming the
      module to add; a proved theorem or a definition
      of the same name wins over the library
- [x] A citation is not trusted: the statement is
      discharged from no context before it may be
      assumed (cached per module), so the registry only
      holds lemmas the fragment can prove -- every entry
      pinned outright and by citation. Absent for that
      reason: div/mod identity and remainder bounds,
      natural multiplication closure, subset
      cardinality, sequence membership closure
- [x] Universal facts in context instantiate before a
      leaf obligation: bounded binders at membership
      terms, unbounded binders at names the goal/facts
      read, nested universals peeling per pass, bounded;
      tuple binders do not instantiate
- [x] Fragment: a proof-introduced name's
      length/cardinality reads linearly (nonnegative),
      so Append/Tail/concat/union relations recurse
      through binders; `IsFiniteSet` extracts as an
      abstract proposition keyed by its argument (union
      decomposes, set literal/range finite outright,
      intersection/difference do not decompose); a
      universal goal's shadowing plain binder is
      alpha-renamed and introduced instead of staying
      unproven
- [x] Example `Examples/prove-library-lemmas.tla`;
      Slice70Tests (7 tests). README (registry table),
      website CLI page, and docs/modeling.md updated;
      the TLAPM gap no longer includes library lemmas
- [x] VM full suite 835 tests pass (828 + 7); corpus
      900 batch 895/900 (99.4%) unchanged, failures
      still the 5 verdict-differences; site generation
      succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [x] Real TLC/SANY re-verification (done in slice 77) including the new
      `prove-library-lemmas.tla` example (no Java in
      the VM; the slice-62 count of 42/42 predates it)

## Seventy-first slice: div/mod identities

- [x] One shared quotient/remainder pair per division
      in the linear fragment, keyed by dividend, divisor,
      and flooring (`\div` / `%`) vs truncating (Swift
      `/` / `%`) semantics, so the identity relates the
      same two variables however it is written. A
      constant divisor keeps the exact equation
      `a = d*q + r` with the remainder range (previously
      each occurrence got its own pair, so even
      `a = 3 * (a \div 3) + (a % 3)` stayed unproven;
      the parentheses matter, TLA+ `%` binds no tighter
      than `+`)
- [x] A variable divisor splits on the signs of
      dividend and divisor: each case carries the
      remainder range and, when the quotient is read,
      its sign and magnitude bound (`|q| <= |a|` once
      `|b| >= 1`). The zero divisor is its own case with
      both values free (TLA+ leaves them undefined,
      Swift traps), so no identity or bound proves
      without a nonzero premise, and none refutes
- [x] A product of the quotient with a multiple of the
      divisor, `(k*b + c) * (a \div b)`, linearises
      through the identity (`k*(a - a % b) + c*(a \div b)`,
      and `c*(a \div b)` in the zero case); a negated
      quotient flips the result. Past the alternative
      caps, contradictory sign-case combinations of one
      division pair read in several places are pruned
      instead of giving up (infeasible branches only, so
      outcomes are unchanged)
- [x] Library lemmas gain the div/mod facts (32 total):
      Naturals `NatDivClosed`, `NatModClosed`,
      `NatModLt`; Integers `DivModIdentity`,
      `ModBounds`, `ModBoundsNegative`, `DivInInt`,
      `ModInInt`, `DivNonnegative`, `DivLeDividend`.
      Every entry still pinned outright and by citation
      (Slice70Tests). Modus ponens widens syntactically
      (antecedent by interval monotonicity, `b > 0` for
      `b # 0`; goal as a conjunct of the consequent), so
      citing `DivModIdentity, ModBounds` closes at once
      instead of splitting eight instances into 256 DNF
      branches (14s to 0.07s on the example)
- [x] SMT backend: TLA+ `\div` / `%` translate as SMT
      `div`/`mod` for any divisor term (both leave a
      zero divisor unspecified); Swift truncating stays
      literal-divisor only
- [x] Example `Examples/prove-div-mod.tla`;
      Slice71Tests (8 tests). README (registry table),
      website CLI page, and docs/modeling.md updated
- [x] VM full suite 843 tests pass (835 + 8), test run
      66.7s; corpus 900 batch 895/900 (99.4%)
      unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [x] Real TLC/SANY re-verification (done in slice 77) including the new
      `prove-div-mod.tla` example (no Java in the VM;
      the slice-62 count of 42/42 predates it)

## Seventy-second slice: subset cardinality and natural multiplication

- [x] A subset leaf `S \subseteq T` splits on the right
      side's finiteness, reusing the `IsFiniteSet`
      abstract keys: finite, the subset is finite and
      `Cardinality(S) <= Cardinality(T)`; infinite,
      nothing beyond the infiniteness itself
      (`Cardinality` of an infinite set is unspecified,
      so monotonicity without the premise would be
      unsound). A finiteness assumption kills the
      infinite alternative; a syntactically finite right
      side (set literal, range, union of those) makes it
      infeasible outright. A negated subset claims
      nothing; a proper subset does not prove a strict
      cardinality bound (unproven, not guessed)
- [x] A general product splits on the factors' signs
      (positive `>= 1`, zero, negative `<= -1`), each
      case carrying the product's sign and, for nonzero
      factors, its magnitude bounds (`|p| >= |left|`,
      `|p| >= |right|`); a zero factor pins the product
      to zero. Squares keep the tangent bundle and
      length/cardinality products their single
      nonnegative alternative. The product variable is
      keyed by the sorted factor forms, so `a * b` and
      `b * a` share it. Upper bounds on unbounded
      products stay undecided
- [x] Syntactic interval reading takes membership in
      `Nat`/`Int` as the interval fact it is, and a
      product/division at the top of a comparison under
      its shared abstract key (side alternatives dropped,
      which only loses facts), so citing `NatMulClosed`
      and `MulNonnegative` together closes by modus
      ponens instead of splitting every instantiated
      instance. Slice51Tests' identical-nonlinear-
      conjunct expectation adjusted with the reason
      recorded (the solver proved it anyway)
- [x] Library lemmas gain six entries (38 total):
      Naturals `NatMulClosed`; Integers `IntMulClosed`,
      `MulNonnegative`, `MulNonpositive`; FiniteSets
      `SubsetFinite`, `SubsetCardinalityLe` (finiteness
      premise kept in the statements). Sequence
      membership closure remains absent, stated as before
- [x] Example `Examples/prove-subset-product.tla`;
      Slice72Tests (6 tests). README (registry table),
      website CLI page, and docs/modeling.md updated
- [x] VM full suite 849 tests pass (843 + 6); corpus
      900 batch 895/900 (99.4%) unchanged, failures
      still the 5 verdict-differences; site generation
      succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [x] Real TLC/SANY re-verification (done in slice 77) including the new
      `prove-subset-product.tla` example (no Java in
      the VM; the slice-62 count of 42/42 predates it)

## Seventy-third slice: sequence membership closure

- [x] A `s \in Seq(S)` leaf reads as an abstract 0/1
      proposition keyed structurally by the sequence
      and element-set expressions. The decomposition
      is the sound direction only: a negated closure
      shape splits over the premises that would close
      it (Append/Tail/concat/SubSeq/element update,
      `@` read as the old element in the set), a
      holding tuple literal bounds each element (the
      empty tuple is in every `Seq(S)`), a conditional
      splits over its sides, and a holding membership
      widens along `Seq(Nat)` <= `Seq(Int)` and
      constant integer ranges/set literals (dual
      narrowing pin on a negated `Seq(Int)`). The
      converse is not claimed -- `Len` of a
      non-sequence is unspecified, so a holding
      closure shape pins its own proposition only
- [x] Set-algebra membership (`\cup`/`\cap`/`\` on the
      right) decomposes over its sides in either
      polarity
- [x] Branch post-processing links `Seq(S)` readings
      across an equality conjunct (`queue = <<>>`,
      relational `queue' = Append(queue, 1)`),
      re-extracting each reading on the other side,
      chained under the usual cap, so a
      `TypeOK == queue \in Seq(Int)` invariant
      preserves through append/tail steps
- [x] Library lemmas gain six Sequences entries
      (44 total): `EmptySeq`, `AppendSeq`, `TailSeq`,
      `ConcatSeq`, `SubSeqSeq`, `SeqNatSubsetInt`
- [x] Example `Examples/prove-seq-closure.tla`;
      Slice73Tests (6 tests). README (registry table),
      website CLI page, and docs/modeling.md updated
- [x] VM full suite 855 tests pass (849 + 6); corpus
      900 batch 895/900 (99.4%) unchanged, failures
      still the 5 verdict-differences; site generation
      succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [x] Real TLC/SANY re-verification (done in slice 77) including the new
      `prove-seq-closure.tla` example (no Java in
      the VM; the slice-62 count of 42/42 predates it)

## Seventy-fourth slice: element-reading type propagation

- [x] `Head(s)` reads as the first element (the
      variable `s[1]` produces), decomposed through
      tail (next element), conditional (split over
      sides), and append at a literal index (the
      base's element, the appended value at the one
      length where it lands there, an unspecified
      canonical variable past that). A variable-index
      read `s[i]` is a canonical abstract element
      variable keyed by the sequence and index
      expressions
- [x] Branch post-processing bounds an element
      reading from a holding `Seq(S)` membership of
      its sequence (a conjunct, equality-transferred,
      widened along the ordered element sets, or
      derived through tail/append/concat/SubSeq/
      conditional/tuple-literal closure) as a split:
      index below the sequence, past its end, or the
      element in `S`. The bound is only usable under
      a range premise the branch carries; without
      one nothing is claimed. A sequence whose
      length the fragment cannot read (a SubSeq)
      gets no bound
- [x] Range membership extracts with linear bounds
      (`i \in 1..Len(s)`), not just constants; a
      conditional sequence's length reads through
      its sides
- [x] Library lemmas gain three Sequences entries
      (47 total): `HeadNat`, `TailHeadNat`,
      `SeqElementNat`, each keeping its range
      premise in the statement
- [x] Example `Examples/prove-seq-elements.tla`;
      Slice74Tests (7 tests). README (registry table),
      website CLI page, and docs/modeling.md updated
- [x] VM full suite 862 tests pass (855 + 7); corpus
      900 batch 895/900 (99.4%) unchanged, failures
      still the 5 verdict-differences; site generation
      succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [x] Real TLC/SANY re-verification (done in slice 77) including the new
      `prove-seq-elements.tla` example (no Java in
      the VM; the slice-62 count of 42/42 predates it)

## Seventy-fifth slice: concat/SubSeq head decomposition

- [x] A concat element reading splits on where the
      index lands: in the first sequence
      (`1 <= i <= Len(s)`), in the second
      (`Len(s) < i <= Len(s) + Len(t)`, reading
      `t[i - Len(s)]`), or out of range (the
      unspecified canonical variable). A literal index
      splits on the exact first length, so
      `Head(s \o t)` is `Head(s)` under `Len(s) >= 1`
      and `Head(t)` under `Len(s) = 0` with `t`
      nonempty; an empty side's head is not equated
- [x] A SubSeq element is the base element
      `s[m + i - 1]` (normalised: `SubSeq(s, 2, 3)`'s
      head is `s[2]`) only inside its range
      (`1 <= m`, `1 <= i`, `i <= n - m + 1`); outside
      it stays canonical. Without the range premise
      nothing is claimed
- [x] The bounding pass records the component
      readings a concat/SubSeq reading decomposes
      into, each bounded under its own range split;
      past the alternative cap, contradictory
      combinations are pruned instead of giving up.
      A conjunction/disjunction leaf (a conditional's
      condition, a decomposition split) now extracts
      over its parts, De Morgan on the negated side
- [x] Library lemmas gain three Sequences entries
      (50 total): `ConcatHead`, `ConcatHeadEmpty`,
      `SubSeqHead`, each keeping its range premise.
      The indexed forms are not registered: citing
      them instantiates the nested index binder at
      every name in scope and splits into too many
      disjunctive branches
- [x] Example `Examples/prove-seq-decompose.tla`;
      Slice75Tests (6 tests). README (registry table),
      website CLI page, and docs/modeling.md updated
- [x] VM full suite 868 tests pass (862 + 6); corpus
      900 batch 895/900 (99.4%) unchanged, failures
      still the 5 verdict-differences; site generation
      succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [x] Real TLC/SANY re-verification (done in slice 77) including the new
      `prove-seq-decompose.tla` example (no Java in
      the VM; the slice-62 count of 42/42 predates it)

## Seventy-sixth slice: instantiation pruning

- [x] A universal fact's instances are kept only when
      they can reach the goal: an antecedent that
      mentions every binder and already follows from
      the facts (its consequent chains, read or not),
      or a compound consequent subterm mentioning
      every binder that matches a subterm the goal or
      the facts already read, with each binder
      standing for its instantiated term and nested
      quantifiers matching as wildcards (an unbounded
      binder's wildcard binds only a name). The check
      runs on the body as a pattern, so a term read
      in another position cannot make an instance
      look relevant; definitions unfold on both
      sides, premise-side subterms staying excluded.
      A dropped instance is reconsidered on the next
      pass; combinations enumerate past the kept cap,
      relevance deciding which are kept
- [x] An unbounded binder instantiates at its own
      name when the context reads it (an index binder
      `i` reaches a context index named `i`)
- [x] Library lemmas gain the indexed forms (52
      total): `ConcatElement` (both sides of the
      seam, each under its range premise) and
      `SubSeqElement`, citable in a concrete context
      full of other names; chained (`SubsetFinite`
      feeding `CardinalityInNat`) and case-split
      (`DivModIdentity` under no sign premise)
      citations that died on the branch cap now
      discharge
- [x] Example `Examples/prove-seq-decompose.tla`
      gains the indexed citations; Slice76Tests
      (5 tests). README (registry table), website
      CLI page, and docs/modeling.md updated
- [x] VM full suite 873 tests pass (868 + 5); corpus
      900 batch 895/900 (99.4%) unchanged, failures
      still the 5 verdict-differences; site generation
      succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)
- [x] Real TLC/SANY re-verification (done in slice 77) including the
      updated `prove-seq-decompose.tla` example (no
      Java in the VM; the slice-62 count of 42/42
      predates it)

## Seventy-seventh slice: real TLC/SANY re-verification

- [x] Re-ran `Conformance/verify_with_tlc.py` against official
      tla2tools v1.8.0 / Temurin JRE 21 (fetched to temp, not
      committed) over all Examples, including every prover
      module added since slice 62: **57/57 models agree**
      (39 generated Swift + 18 hand-written `.tla`; SANY
      acceptance, verdict, and distinct-state count wherever
      both exhaust; unbounded prover examples depth-bounded
      `-dfid 8`). Liveness differential re-run: 46/46.
      No generated-TLA+ defect surfaced
- [x] Harness fixes, each pinned by a test first
      (`Conformance/test_verify_with_tlc.py`, 7 -> 15 tests):
      cfg derivation classifies definitions after `Spec`
      (temporal `FairSpec` and set/value `Pairs` are not
      INVARIANTs; a bare Bool alias `staysSmall == small`
      still is); the three documented proof-syntax
      extensions SANY cannot parse are accepted only as
      extensions (`BY SMTT`, bare/qualified library-lemma
      citations with names read from the registry plus the
      HIDE fact-form error, ASSUME/PROVE as a BY/USE fact
      gated on a clean proof-stripped parse; TLC runs
      extension modules proof-stripped, our checker on the
      original); hand-written examples cap at 2,000 states
      before the unbounded/dfid path (benchmarks keep
      1,000,000); a hung checker is that model's FAIL, not
      a run abort; a runtime evaluation crash is its own
      verdict category (`prove-seq-closure.tla` crashes
      both checkers on `Tail` of the empty queue, 2 states
      each)
- [x] VM full suite 873 tests pass (unchanged count; no
      Swift code changed); corpus 900 batch 895/900
      (99.4%) unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt). Conformance/README,
      docs/modeling.md, and website conformance page
      updated (57/57); the twelve accumulated
      re-verification TODO items checked off
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted)

## Eighty-seventh slice: macro declarations split from the core

- [x] The macro declarations (`@Model`, `@ModelEnum`, the tag
      attributes) moved out of the core target into their own
      product, `TLASwiftMacros`
      (`Sources/TLASwiftMacros/Macros.swift`), which re-exports
      the core (`@_exported import TLASwift`) so macro users
      keep a single import and the generated
      `TLASwift.`-qualified construction code resolves. The
      implementation target is renamed `TLASwiftMacrosPlugin`;
      the core `TLASwift` target and the `tla` CLI have no
      macro dependency at all, so source/DSL/CLI/Wasm
      consumers never compile the SwiftSyntax plugin.
      Migration for macro users: `import TLASwift` ->
      `import TLASwiftMacros` (and depend on the
      `TLASwiftMacros` product); source/DSL users are
      unchanged. Pinned by Slice87Tests (written first): a
      file importing only `TLASwiftMacros` spells, checks,
      and compiles a model. SwiftPM still fetches the
      swift-syntax checkout during package resolution even
      for a core-only build; what is gone is compiling it
- [x] Clean-scratch core build verified: `swift build
      --target TLASwift` compiles only the core (no
      SwiftSyntax or plugin artifacts), and the Wasm build
      (`swift build --swift-sdk swift-6.4.3-RELEASE_wasm
      --target TLASwift`, clean scratch) likewise builds no
      macro plugin. This is step (1) of the slice-86 Wasm
      integration design; Foundation removal / a
      source-only target is the remaining size work
- [x] VM full suite 939 tests pass (938 + 1); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the
      5 verdict-differences; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted, with slices 41-86)

## Eighty-eighth slice: core Foundation dependency removed

- [x] The core's Foundation uses replaced or gated so the
      Wasm build links no Foundation at all: locks are a
      POSIX mutex (`CoreLock` in
      `Sources/TLASwift/Platform.swift`, a no-op on
      single-threaded WASI, which has no pthread), path
      trimming (`lastPathComponent` and friends), string
      trimming/replacing (including the one
      regular-expression replacement, now a hand scan),
      environment and executable lookup (`environ` /
      `getenv`, `access`), and the JSON/Toolbox file
      corners (POSIX stdio, `mkdir -p`) are stdlib/POSIX
      equivalents. Worker threads (Execution, the
      parallel search pool -- serial stub on WASI) and the
      SMT solver subprocess import Foundation only behind
      `#if !os(WASI)`; macOS additionally reads the
      environment dictionary through Foundation (no
      `environ` in scope there), where the host gates
      already link it. `SMTBackendOptions
      .discoverExecutable` defaults became nil-means-real
      (the internal helpers cannot be spelled in a public
      default argument). Pinned by Slice88Tests (written
      first): no core file imports Foundation without a
      non-WASI gate, and the replacements match the
      Foundation spellings they replaced
- [x] Wasm module size measured, same spike and flags
      (`-c release -Osize --strip-all`, linker stack size
      8 MiB, Linux VM): 58,147,408 -> 11,664,775 bytes,
      gzip -9 20,425,702 -> 3,504,013 bytes; the module
      still produces the host's verdicts under Node's
      WASI host. This is step (2) of the slice-86 Wasm
      integration design; step (3) is building it in the
      Pages workflow behind a Web Worker
- [x] VM full suite 944 tests pass (939 + 5); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the
      5 verdict-differences; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (Mac permission
      not obtained; bundle-sync and run the full suite
      there when permitted, with slices 41-87)

## Eighty-ninth slice: solver subprocess I/O robustness

- [x] The SMT solver's stdin write no longer rides
      `DispatchQueue.global()`. On macOS the full parallel
      suite failed three times in the fake-solver tests
      (slices 44/45/65): the tests hit the 10-second solver
      timeout starting ~93-107 s in and the test runner
      died with signal 13 (SIGPIPE), leaving tests
      unfinished, while the same tests alone passed in
      0.34 s. The global queue's worker pool saturates
      with blocked threads under the parallel suite, so
      the queued write could starve until the timeout
      terminated the solver, and the late write into the
      closed pipe then raised SIGPIPE in the host. Both
      pipe ends now run on dedicated threads; the writer
      blocks SIGPIPE in its own thread (plus
      `F_SETNOSIGPIPE` on macOS) and writes with POSIX
      `write` in a poll loop bounded by the solver
      deadline and a stop flag, and the reader is the
      same poll shape publishing incrementally, so a
      solver exiting without reading its stdin yields
      EPIPE inside the backend and no I/O thread outlives
      the run. The soundness contract is unchanged
      (unsat proves, sat refutes only after exact
      verification, unknown/timeout stays unproven).
      Pinned by Slice89Tests (written first; before the
      fix a solver exiting without reading a script
      larger than the pipe buffer killed the VM test
      runner with signal 13): that exit shape, stdin
      closed early then hanging (timeout reason kept),
      and 24 concurrent solver runs all delivering stdin
- [x] VM full suite 947 tests pass (944 + 3); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the
      5 verdict-differences
- [ ] macOS verification of this slice, with slices
      41-88: bundle-synced to the build Mac at da36932
      on 2026-12-24 under the user's permission for that
      day, but the full parallel `swift test` there has
      not run yet (stopped on an execution-risk notice
      over the synced content, awaiting explicit
      confirmation to run it). This is the run that
      closes the fake-solver timeout/SIGPIPE failure and
      covers slice 88's macOS paths (`pthread_mutex`
      `CoreLock`, the Foundation environment dictionary)

## Ninetieth slice: live Wasm playground

- [x] Step (3) of the slice-86 Wasm integration design,
      on the prerequisites slices 87 (macro split) and 88
      (Foundation removal) laid. `Sources/tla-wasm` is the
      checker as a Foundation-free stdin/stdout filter
      (argv[1] = model file name, Swift source on stdin,
      the CLI's exact output and exit code: generated TLA+
      then the `Check: ...` block, 0/1, parse errors 2 on
      stderr); it builds and runs on the host too, where
      its output is byte-identical to `tla` on the same
      model. The verdict rendering moved into the library
      as `renderCheckResult` (`RenderedCheckResult`), now
      shared by the CLI and the Wasm executable, and the
      Slice63/64 tests' reproduced copies were replaced
      by it. Pinned by Slice90Tests (written first): the
      rendering reproduces every `playground.json` entry's
      check text, exit code, and state count from the
      library's `check`, exit codes follow the verdict,
      and the live assets exist
- [x] `website/build-playground-wasm.sh` builds the module
      reproducibly: installs the pinned official Swift
      6.4.3 Wasm SDK (`swift-6.4.3-RELEASE_wasm`) if
      missing -- download.swift.org URL with pinned
      checksum, or a local bundle via
      `TLA_WASM_SDK_BUNDLE` -- then
      `swift build --swift-sdk ... -c release --product
      tla-wasm -Xswiftc -Osize -Xlinker --strip-all
      -Xlinker -z -Xlinker stack-size=8388608` into
      `website/wasm/tla-playground.wasm` (gitignored).
      Measured on the Linux VM: 11,673,046 bytes,
      3,500,017 gzipped. The Pages workflow runs the same
      script (setup-swift 6.4.3) before building the site,
      and CI gained a `wasm` job doing the same; neither
      has run on GitHub (repository still does not exist
      there), so the setup-swift step and SDK download are
      unverified
- [x] Browser path: `website/playground-worker.js` (Web
      Worker; compiled module cached, fresh instance per
      run) behind `website/wasi-shim.js`, a
      dependency-free WASI preview1 host (args, stdin,
      stdout/stderr, clocks, randomness real; filesystem
      and sockets report BADF/NOENT/NOSYS, the no-preopen
      surface). The playground page gains **Run checker in
      browser**: edited source goes to the worker, the
      verdict replaces the outputs, stale marking tracks
      which source the shown result describes, parse
      errors (exit 2) and a missing module leave the
      previous result in place with an honest status line.
      The pre-generated `playground.json` results remain
      the no-JS/first-paint fallback; `build_site.py`
      copies worker/shim always and the module when built
- [x] Verdict pin: `website/check-playground-wasm.mjs`
      runs the built module through the same shim under
      Node and matches every `playground.json` entry
      (TLA+, check text, exit code, explored states), an
      edited counter (`count < 5`: violation at 6 states,
      a verdict no pre-generated entry carries), and an
      unparseable model (exit 2, stderr, empty stdout):
      all 10 cases pass on the VM. It runs in CI's `wasm`
      job and in the Pages workflow before deploy. The
      browser itself is still unverified (no real-browser
      run); what is pinned is the module plus the exact
      shim the browser loads
- [x] VM full suite 950 tests pass (947 + 3); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the
      5 verdict-differences; site generation succeeds
      (9 pages + llms.txt, worker/shim/module copied into
      dist/). README, website/README (integration design
      step (3) done), and the playground page updated
- [x] macOS verification of this slice, with slices
      41-89: closed 2026-12-24 (see below)

## macOS verification closure (slices 41-90)

- [x] Closed 2026-12-24 under the user's explicit
      confirmation that day ("Macで全件テストを実行して
      いい"): bundle-synced HEAD 6265053 to the build
      Mac (erikamac-mini-1, macOS 27.2.1, Apple Swift
      6.4.4, fast-forward from da36932, SHA-256 of the
      bundle matched) and ran the full parallel
      `swift test` there: **950 tests in 28 suites passed**
      (27.5 s test run), no fake-solver timeouts and no
      SIGPIPE runner crash -- the slice-89 dedicated-thread
      solver I/O fix holds under the full parallel suite,
      and slice 88's macOS paths (`pthread_mutex`
      `CoreLock`, Foundation environment dictionary) and
      slice 90's `tla-wasm` Darwin build are covered.
      VM full suite also 950 tests pass. This closes the
      macOS verification range that had been pending since
      slice 41 (the slice 41-43 "both platforms" and
      slice 44 "Mac fake-solver failure" reports were
      wrong; nothing had run on the Mac then). Real
      z3/cvc5 remain unverified on macOS (not installed
      there; fake-solver and solver-absent paths only)

## Ninety-first slice (real TLC/SANY re-verification)

- [x] Re-ran `Conformance/verify_with_tlc.py` over all
      Examples with official tla2tools v1.8.0 and Temurin
      JRE 21 (fetched to temp, not committed; TMPDIR and
      `-Djava.io.tmpdir` pointed at disk-backed storage):
      **63/63 models agree** (45 generated Swift models +
      18 hand-written `.tla` modules), SANY acceptance,
      verdict, and distinct-state count wherever both
      exhaust; unbounded prover examples depth-bounded
      (`-dfid 8`) as before. Includes the six generated
      models added since slice 77: nested-enum (3 states),
      bounded-deposit (4), multi-condition (12),
      predicate-statements (48), record-view (5),
      nested-struct (9). No defect in the generated TLA+
      or the harness; no code changed
- [x] Liveness differential re-run:
      `verify_liveness_with_tlc.py` still **46/46**
      (23 models x 2 modes)
- [x] VM full suite 950 tests pass; corpus 900 batch
      895/900 (99.4%) unchanged, failures still the 5
      verdict-differences. Conformance/README,
      docs/modeling.md, and website conformance page
      updated (57/57 -> 63/63)
- [ ] macOS verification of this slice (docs only; no
      code change, so no Mac run needed)

## Ninety-second slice (while loops by bounded unrolling)

- [x] `while` / `repeat`-`while` in actions and pure
      bodies, unrolled at analysis time with the `if`
      condition clauses (`while open, count > 0`,
      `while let value = pending, value > 0`); cap 100
      body executions, a loop still running at the cap
      crashes the check with a trace naming the limit
      (generated TLA+ prints the cap path as `FALSE`, so
      the checker is stricter than TLC, as with
      overflow). Identical-assignment exit depths merge;
      `break` / `continue` stay diagnostics with guidance
- [x] DSL `While` / `WhileLet` / `RepeatWhile` and macro
      translation of `while` / `repeat`-`while` (binding
      after a Bool clause, a second binding, and
      `while var` diagnosed); source/DSL/macro
      byte-identical TLA+ and check results pinned
      (Slice92Tests, 5 tests; `Examples/while-loops.swift`,
      68 states, lint clean)
- [x] Two quadratic corners the unrolled trees exposed:
      lint's duplicate-path structural key is now a
      recursive hash (was reflection string building),
      and PreparedModel closedness is combined bottom-up
      (was a subtree rescan per node)
- [x] VM full suite 955 tests pass (950 + 5); corpus 900
      batch 895/900 (99.4%) unchanged, failures still
      the 5 verdict-differences
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only) and real TLC/SANY re-verification
      including `Examples/while-loops.swift`

## Ninety-third slice (dynamic-array iteration)

- [x] `for value in queue` over a state array in actions
      and pure bodies, unrolled at analysis time by index
      against the entry snapshot (Swift evaluates the
      sequence once, so mutating the array in the body
      changes neither what is iterated nor how many
      iterations run); cap 100 iterations, a longer array
      crashes the check with a trace naming the limit
      (generated TLA+ prints the cap path as `FALSE`, so
      the checker is stricter than TLC, as with `while`).
      Exit depths simplify to one `count == depth` guard
      (inserted where the first length condition stood, so
      body guards reading the element evaluate after it);
      identical-assignment exits merge; a body that returns
      early exits at that depth. A dynamic set keeps
      branching over every order in an action and stays an
      error in a pure body; a dictionary stays an error
- [x] DSL `ForEach` over an array term and macro
      translation of `for` over an array variable needed
      no new spelling (both already lowered to the same
      statement); source/DSL/macro byte-identical TLA+ and
      check results pinned (Slice93Tests, 6 tests;
      `Examples/dynamic-array-iteration.swift`, 17 states,
      lint clean). Slice6Tests' old clear-error expectation
      updated with the reason recorded (semantics change,
      not a weakening)
- [x] VM full suite 961 tests pass (955 + 6); corpus 900
      batch 895/900 (99.4%) unchanged, failures still
      the 5 verdict-differences
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only) and real TLC/SANY re-verification
      including `Examples/dynamic-array-iteration.swift`

## Ninety-fourth slice (enums with associated values)

- [x] `enum Status { case idle; case failed(code: Int) }` as a
      finite domain in the source frontend: a payload ranges
      over its type's bounds-table domain (an `Int` payload
      over -3...3), a parameter of the enum type over every
      case/payload combination, `@bounded` narrows it
      (`[.idle, .failed(code: 5)]`). In TLA+ a plain case
      stays its string (byte-compatible) and a payload case
      is a record `[tag |-> "failed", code |-> 3]`
      (unlabeled payloads are `arg1`, `arg2`, ...); the
      parameter domain is the union of the plain strings and
      each payload case's record set. Equality distinguishes
      payloads; state, constants, parameters, collections,
      optionals, and dictionary keys carry payload values.
      Switch binds payloads (`case .failed(let code)`,
      `case let .failed(code)`, `case .failed(_)`, literal
      `case .failed(2)` matching only that payload and not
      covering the case); the binding guard is record-set
      membership over the payload type's full set and the
      payload read is guarded the same way, so neither
      errors in TLC on a plain case's string. Diagnostics: a
      payload case used without its payload, a wrong label,
      a recursive payload (direct, through another enum, or
      through a collection), a payload labelled `tag`, a
      dictionary payload, `allCases` on a payload enum, and
      `@symmetric` on a payload enum (a SYMMETRY set permutes
      model values, not records; a payload holding a
      symmetric case permutes inside the payload)
- [x] DSL `ModelPayloadEnum` (case declaration written out;
      values read back with `Mirror`), `Term.case` /
      `EnumPayloadTerm` construction, and binding
      `Case(_:binding:payload:)` (one and two payloads);
      macros `@ModelEnum` generates the `ModelPayloadEnum`
      conformance and declaration for a `Hashable` payload
      enum, and `@Model` translates payload construction and
      binding switch patterns. Source/DSL/macro
      byte-identical TLA+ and check results pinned
      (Slice94Tests, 6 tests; `Examples/payload-enum.swift`,
      72 states, lint clean, CLI exit 0; `tla prove` on it
      is undecided, exit 3 -- the linear fragment does not
      decide payload steps, and reports so rather than
      guessing). EnumTests' and Slice80Tests' old
      associated-value error expectations updated with the
      reason recorded (semantics change, not a weakening)
- [x] VM full suite 967 tests pass (961 + 6); corpus 900
      batch 895/900 (99.4%) unchanged, failures still
      the 5 verdict-differences; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-94 pending) and real
      TLC/SANY re-verification including
      `Examples/payload-enum.swift`

## Ninety-fifth slice (string operations)

- [x] String interpolation in the source frontend
      (`"n=\(count)-\(ready)"` desugars to concatenation with a
      `stringify` conversion: `Int` prints through TLC's
      `ToString`, `Bool` as Swift's `true`/`false`, `String`
      and plain enum cases as themselves; payload enums,
      optionals, and collections are a semantic error, as is a
      format specifier in the macros), `count` / `isEmpty`
      (`Len(s)`, `s = ""`), `hasPrefix` / `hasSuffix` /
      `contains` (SubSeq forms; `contains("")` is true, as in
      Swift), `prefix` / `suffix` / `dropFirst` / `dropLast`
      (clamped at the ends; a negative length crashes in the
      checker, as Swift traps; the `Substring` result reads as
      `String`, so `String(label.prefix(2))` is the identity),
      `uppercased()` / `lowercased()` over ASCII letters with
      other characters passing through (generated recursive
      `UppercasedString` / `LowercasedString` operators, names
      reserved; the checker evaluates the same reading), and
      `String(describing:)`. Lexer escapes gained `\r`, `\0`,
      and `\u{XXXX}`
- [x] DSL `Term<String>` / `Var<String>` spellings of the same
      operations plus `Stringify(_:)`; macros translate them
      as written (interpolation segments become concatenation
      with `Stringify`), and a macro assignment whose
      right-hand side is itself a sequence
      (`label = label + suffix`) now translates instead of
      erroring. Source/DSL/macro byte-identical TLA+ and check
      results pinned (Slice95Tests, 5 tests;
      `Examples/string-operations.swift`, 58 states, lint
      clean, CLI exit 0; `tla prove` on it is undecided,
      exit 3 -- the linear fragment does not decide string
      steps, and reports so rather than guessing).
      ErrorTests' old interpolation error expectation updated
      with the reason recorded (semantics change, not a
      weakening)
- [x] VM full suite 972 tests pass (967 + 5); corpus 900
      batch 895/900 (99.4%) unchanged, failures still
      the 5 verdict-differences; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-95 pending) and real
      TLC/SANY re-verification including
      `Examples/string-operations.swift` (the generated
      `UppercasedString` recursion and `ToString` form have
      not been through real TLC yet)

## Ninety-sixth slice (enum raw values and tuples)

- [x] `Int` / `String` raw enums in the source frontend: the
      plain-case domain and TLA+ spelling are unchanged, raw
      values (explicit, or Swift-implicit: Int counts from the
      previous case, String is the case name) are type
      information. `priority.rawValue` reads through a case
      comparison chain; `Priority(rawValue: raw)` is the
      optional case with that raw value, or `nil`, so
      `if let` binds it. Diagnosed: duplicate raw values,
      raw beside associated values, a non-Int/String raw type,
      a raw value without a raw type, a raw value of the wrong
      type, implicit Int overflow, `.rawValue` /
      `init?(rawValue:)` on a plain enum
- [x] Tuples as finite record values (`[arg1 |-> ..., arg2 |->
      ...]`; labels are access spelling only, kept on the
      field type): state, locals (mutable, element assignment
      by label or position), parameters (the domain is the
      field domains' product, `[arg1: -3..3, arg2: BOOLEAN]`),
      helper/derived results, optionals, array/set elements,
      dictionary values, enum payloads, equality, switch
      patterns. A single labelled element is a tuple, a single
      unlabelled one grouping, `()` (Void) a diagnostic;
      tuple dictionary keys and dictionaries of tuples are
      diagnosed. A substituted local's member read
      (`local.ready`) moves onto the substituted value, and a
      canonical `argN` field prints even when the base type
      does not infer in code generation (`combine(...).arg1`)
- [x] DSL: `ModelEnum` reads raw values through
      `RawRepresentable`; `Term.rawValue` /
      `Term.fromRawValue(_:)` build the same chains.
      `Tuple1`...`Tuple4` wrapper values (Swift tuples cannot
      conform), `TupleTerm(...)` / `Term.tuple(...)`,
      `.first`...`.fourth`, `AssignField` /
      `AssignFieldLocal`. Macros: raw enums accepted (other
      raw types and raw-beside-payload diagnosed), tuple type
      spellings rewritten to the wrappers (arity 5+ a macro
      diagnostic; the source frontend takes any arity),
      tuple literals/label and position reads/element
      assignment/`.rawValue`/`Type(rawValue:)` translated.
      Source/DSL/macro byte-identical TLA+ and check results
      pinned (Slice96Tests, 5 tests;
      `Examples/raw-enum-tuple.swift`, 100 states, lint clean,
      CLI exit 0). EnumTests', Slice80Tests', and
      Slice8Tests' old raw-value/tuple error expectations
      updated with the reason recorded (semantics change, not
      a weakening)
- [x] VM full suite 977 tests pass (972 + 5); corpus 900
      batch 895/900 (99.4%) unchanged, failures still
      the 5 verdict-differences; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-96 pending) and real
      TLC/SANY re-verification including
      `Examples/raw-enum-tuple.swift`

## Ninety-seventh slice (several files, imports, access control, attributes)

- [x] Several `.swift` files as one model: CLI check/lint/prove
      take a file list (a `.tla` file still stands alone, mixing
      is an error), library `compile` / `check` / `lint` /
      `prove` / `proveTemporal` take `[SourceFile]`. Files merge
      as swiftc merges them: types, helpers, and constants
      resolve across files in any order (constants ordered by
      dependency; a cycle names itself), module name from the
      first file, duplicate declarations name both files, errors
      and lint diagnostics name their file and line
      (`TLAError.inFile`, `LintDiagnostic.file`)
- [x] Imports: known system modules (Foundation, SwiftUI,
      Dispatch, ...; `@_exported` / `@preconcurrency` /
      `@_implementationOnly` / `@testable` / declaration-kind
      spellings) accepted and ignored; any other module is an
      error naming it and telling the user to pass the model's
      files together -- tla-swift does not load modules, and a
      silently dropped import would mislead
- [x] Access control (`public`, `private(set)`, `package`, ...)
      and inert attributes (`@available`, `@MainActor`,
      `@discardableResult`, `@frozen`, ...) accepted and ignored
      at top level, in struct/nested-struct members, and on enum
      cases. A model is one module, so `private` does not hide a
      declaration from another file (stated deviation).
      Meaning-changing spellings diagnosed: `@State` / `@Model`
      and other wrappers or macro attributes,
      `@available(..., unavailable)`, `lazy` / `weak` /
      `unowned` / `indirect` / `override` / `required` /
      `convenience`
- [x] Slice97Tests, 10 tests; `Examples/multi-file/Model.swift`
      + `Types.swift` (5 states exhausted, lint clean, prove
      exit 0, either file order; in a subdirectory so the
      real-TLC harness does not take its halves alone)
- [x] VM full suite 987 tests pass (977 + 10); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the
      5 verdict-differences; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-97 pending) and real
      TLC/SANY re-verification including the multi-file
      example

## Ninety-eighth slice (diagnostic quality)

- [x] `TLAError.parse` / `.semantic` carry an optional 1-based
      column (defaulted associated value, so existing
      constructions and message wording are unchanged apart
      from the added column); `description` reads
      `line 4, column 5: ...` when the column is known.
      Lexer tokens and `Expr` / `Stmt` carry the column, and
      expression rewriting preserves it, so a parse error and
      an unknown name or function point at their token.
      Multi-file remapping keeps the column (each file starts
      at a line start in the concatenated source)
- [x] `error.rendered(source:)` / `rendered(sources:)` print
      `file:line:column: message`, the source line, and a
      caret spanning the identifier-like token at the column
      (tabs expanded); an error with no line or an unknown
      file falls back to `description`. The CLI check / lint /
      prove paths print the rendered form
- [x] Unknown name / function suggests the closest declared
      name within edit distance 2 (a case-only difference
      always suggests; short or distant names do not):
      `unknown name 'cuont'; did you mean 'count'?`
- [x] Slice98Tests, 6 tests (unknown name/function suggestion
      and caret, parse-error column and snippet, multi-file
      snippet from its own file, fallback, no distant
      suggestion). ErrorTests' and Slice97Tests' exact
      expectations updated for the added column, reason
      recorded in both
- [x] VM full suite 993 tests pass (987 + 6); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the
      5 verdict-differences; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice 91
      docs only, slices 92-98 pending)

## Ninety-ninth slice (break and continue)

- [x] `break` / `continue` in `while` / `repeat`-`while` /
      `for` (static, dynamic-array, dynamic-set) and
      `switch`, labelled and unlabelled with Swift's
      targeting (unlabelled `break` in a switch in a loop
      breaks the switch; unlabelled `continue` passes
      through a switch to the loop), in actions and pure
      bodies; `guard ... else { break }` / `{ continue }`
      with the failing clause's negation on the jump path
- [x] DSL `Break(label:)` / `Continue(label:)` and
      `label:` on `While` / `WhileLet` / `RepeatWhile` /
      `ForEach` / `Switch`; macros translate
      `BreakStmtSyntax` / `ContinueStmtSyntax` /
      `LabeledStmtSyntax` and a guard else jump, diagnosing
      a label on anything but a loop or switch
- [x] One validation pass per body: jump outside a loop or
      switch, unknown label, `continue` to a switch label,
      and a label reused on an enclosing statement are
      semantic errors in every frontend
- [x] Proceeding paths merge at each iteration boundary
      (identical outcomes disjoin guards; complementary
      single-condition guards merge into the conditional
      value, factoring a shared strict subexpression into
      a `LET`), so a `continue` beside a fallthrough does
      not double paths per unrolled depth; overlapping
      non-complementary paths stay separate. Pure bodies
      still unroll per branch, as before
- [x] Slice99Tests, 4 tests (three-frontend byte-identical
      TLA+ and check results, hand-computed outcomes,
      diagnostics, `Examples/break-continue.swift` lint
      clean). Slice92Tests' `break` / `continue` error
      expectations removed with the reason recorded
- [x] VM full suite 997 tests pass (993 + 4); corpus 900
      batch 895/900 (99.4%) unchanged, failures still the
      5 verdict-differences; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice 91
      docs only, slices 92-99 pending) and real TLC/SANY
      re-verification including the break-continue example

## Hundredth slice (prove over while-unrolled invariants)

- [x] Branch combinations whose interval facts already
      contradict each other are pruned before extraction
      (facts precomputed per invariant/guard/negated branch
      group, sharing common conjunct prefixes); a path
      whose guards all contradict themselves (`nil != nil`
      past the first `while let` depth, now a constant
      fact) is skipped before after-state preparation
- [x] Redundant bounds on one form dropped before
      Fourier-Motzkin elimination (tightest per direction
      kept, feasible set unchanged); conditional goals
      decided by their condition first instead of
      re-evaluating the taken subtree per level; DNF built
      under a shared prefix; add/subtract chains flattened
      into one form; comparison facts and identifier
      readings cached per prover
- [x] Work budget of 100,000 branch combinations in the
      step search: past it, undecided naming the budget,
      never a guessed proof; an earlier refutation stands.
      `Examples/while-loops.swift` prove: past a
      three-minute cutoff before, undecided (budget) in
      about two seconds release after
- [x] `proveTemporal` with no properties returns empty
      without building the engine (whose initialiser
      proved the invariants for a discarded hypothesis)
- [x] Slice100Tests, 4 tests with time limits (consume
      undecided and fill proved verdicts unchanged, drain
      hits the budget, temporal-empty). VM full suite
      1001 tests pass (997 + 4); corpus 900 batch 895/900
      (99.4%) unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-100 pending)

## Slice 101: tlaplus/Examples conformance
- [x] `Conformance/run_examples.py`: exhaustive-search
      models from a tlaplus/Examples checkout (not
      vendored), recorded runtime <= 1s and distinct
      states <= 200,000, verdict + distinct-count compared
      against each specification's manifest.json
- [x] First run 25/90; defects fixed test-first: module
      prose, `\union`/`\intersect`/`\times`, proof-only
      EXTENDS (TLAPS/FiniteSetTheorems/NaturalsInduction/
      FunctionTheorems), cfg definition override,
      quantified temporal properties, fairness over action
      disjunction, primed substituted expression in
      PROPERTY (still fails in Next, as in TLC), subscript
      substitution, parameterized definitions and UNCHANGED
      in step predicates, PROOF-keyword-less TLAPS proofs,
      named ASSUME/QED, LET/CHOOSE rebinding, action names
      through quantified disjunction
- [x] After fixes 45/90 match; remaining clusters recorded
      in Conformance/README.md (CommunityModules, fairness
      shapes, parser gaps, unknown names, property
      classification, rebinding; FlashProtocol SYMMETRY
      count 2786 vs manifest 2024 open). No new intentional
      deviation
- [x] Slice101Tests, 11 tests written first. VM full suite
      1012 tests pass (1001 + 11); corpus 900 batch 895/900
      (99.4%) unchanged; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-101 pending)
- [ ] Next candidates: CommunityModules subset (Functions,
      SequencesExt), subset-subscript fairness, FlashProtocol
      symmetry reduction, INSTANCE unknown-name shapes

## Slice 102: CommunityModules subset
- [x] Bundled Folds, Functions, FiniteSetsExt, SequencesExt,
      UndirectedGraphs, VectorClocks, SVG as equivalent
      formulations (AllSubSeqs index-ordered,
      ReplaceAllSubSeqs as a scan, AreConnectedIn /
      ConnectedComponents path-length bounded; SVGSerialize
      returns TRUE and writes no frame, unlike TLC's
      override — verdict and counts unchanged). Proof-only
      theorem modules accepted empty
- [x] Defects found by those models, fixed test-first: LET
      binding shadowing a state variable; PreparedModel
      inlining capturing LET/definition arguments; operator
      arguments dynamically scoped (captured operators and
      environment now); membership expansion capturing
      argument free names; fairness over a definition
      disjunction, an existential over instances, and Next
      itself (combined parameterless action, not
      per-instance); .cfg constants resolving in any order;
      IOEnv; SUBSET codomain membership without enumerating
      the powerset
- [x] Examples conformance 45/90 -> 49/90 (MCDieHardest,
      DiningPhilosophers_anim, MCtcp now match; YoYo x2,
      EWD998ChanTrace, Hanoi_anim remain for non-
      CommunityModules reasons, recorded in
      Conformance/README.md)
- [x] Slice102Tests, 15 tests written first. VM full suite
      1027 tests pass (1012 + 15); corpus 900 batch 895/900
      (99.4%) unchanged; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-102 pending)
- [ ] Next candidates: action-extraction LET inside IF
      branches and ENABLED Next in invariants (YoYo),
      subset-subscript fairness, FlashProtocol symmetry
      reduction, INSTANCE unknown-name shapes, infix
      operator definitions (Bits/Bitwise)

## Slice 103: Examples residual clusters
- [x] YoYo x2: LET substitution to a fixpoint (later
      bindings reading earlier ones), solver definition
      expansion to a structural shape (ENABLED Next),
      parameterized LET operators inlined in every shape
      and registered with the solver, combined fairness
      paths substituting prime constraints
- [x] Formula fairness: WF_e(A) for subset subscripts
      (Cat, kvstore, AlternatingBit) and general action
      formulas (nbacc, spanning); enabled by solver,
      taken by step evaluation; subset box subscript in
      Spec accepted
- [x] Infix operator definitions &, &&, **, ++, ||, $$,
      ??, $, ? (Hanoi Bits); unified precedence climbing
- [x] RECURSIVE through EXTENDS/INSTANCE (CarTalk);
      shadow-aware recursion detection (QueensPluscal);
      INSTANCE alpha-renaming of binders/parameters
      (German protocol)
- [x] Temporal classification: P => <>Q initial-only
      (Chang-Roberts), []<><<A>>_e / <><<A>>_e
      (LiveHourClock)
- [x] State identity: sequence-as-function hashes as the
      array, dictionary entry order out of the
      fingerprint; SYMMETRY set closed under composition
      (FlashProtocol 2024, GermanData 852, manifest counts)
- [x] Examples conformance 49/90 -> 67/90 (remaining 23:
      parser gaps 13, INSTANCE unknown names 8,
      PaxosHowToWinATuringAward pair, EWD998ChanTrace
      trace path; recorded in Conformance/README.md)
- [x] Slice103Tests, 13 tests written first. VM full
      suite 1040 tests pass (1027 + 13); corpus 900 batch
      895/900 (99.4%) unchanged; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-103 pending)
- [ ] Next candidates: INSTANCE unknown-name shapes
      (CachingMemory, ewd840/998), Paxos definition
      shapes, wider Examples batch (runtime <= 5s),
      real TLC/SANY revalidation of post-slice-91
      examples

## Slice 104: INSTANCE shapes and Paxos-family gaps
- [x] Recursive INSTANCE expansion with composed WITH
      values, default parameters through the outer
      substitution, outer-scope substitution values
      (glowingRaccoon, Paxos V/C, LockHS pc_translation)
- [x] .cfg forms: scoped overrides
      (`Ballot <-[Voting] MCBallot`), parameterized
      operator substitution (`Reply <- MCReply`),
      standard-operator overrides (`Nat`/`Seq`), empty
      sections, undeclared-constant assignments ignored
- [x] Parser: tuple subscripts, unbounded multi-binders,
      `ENABLED <<Next>>_vars`, lettered/anonymous proof
      steps, `BY DEFS`, DEFINE shapes, `Name!:`,
      qualified calls through EXTENDed instances,
      bullet-list implication antecedent, Bitwise bundle
- [x] Semantics: universal guards over state-reading
      domains, Init domains through definitions,
      quantified existential fairness as formula fairness,
      `[](P => []Q)` safety, mapped-definition fairness,
      UNION/SUBSET builder membership without enumeration,
      CASE self-reference, `BY <steps>, PTL` by built-in
- [x] Examples conformance 67/90 -> 88/90 (remaining 2:
      MCPaxosTiny over the 25s harness timeout at 3,921
      states, EWD998ChanTrace postcondition function-set
      enumeration; recorded in Conformance/README.md)
- [x] Slice104Tests, 32 tests written first. VM full
      suite 1072 tests pass (1040 + 32; run in chunks
      after parallel runs OOM-killed workers on this VM,
      Slice103's recursiveDeclarationThroughExtends
      fixed by expanding recursive definitions once in
      solver target-mention analysis); corpus 900 batch
      895/900 (99.4%) unchanged; site generation succeeds
      (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-104 pending)
- [ ] Next candidates: PaxosHow performance (invariant /
      guard evaluation at 3,921 states), EWD998ChanTrace
      CausalOrder function-set enumeration, wider
      Examples batch (runtime <= 5s), real TLC/SANY
      revalidation of post-slice-91 examples

## Slice 106: real TLC/SANY re-verification

- [x] Re-ran `Conformance/verify_with_tlc.py` over all
      Examples with official tla2tools v1.8.0 and Temurin
      JRE 21 (fetched to temp, not committed; TMPDIR and
      `-Djava.io.tmpdir` pointed at disk-backed storage),
      including every generated model added since slice 91
      (while-loops 68 states, dynamic-array-iteration 17,
      payload-enum 72, string-operations 58,
      raw-enum-tuple 100, break-continue 1,301, and the
      multi-file example as one model over both files, 5):
      **70/70 models agree** (52 generated Swift models +
      18 hand-written `.tla` modules), SANY acceptance,
      verdict, and distinct-state count wherever both
      exhaust; unbounded prover examples depth-bounded
      (`-dfid 8`) as before. Liveness differential re-run:
      **46/46** (23 models x 2 modes)
- [x] First run 66/69 found two generated-TLA+ defects,
      fixed test-first (Slice106Tests, 2 tests): a payload
      enum's plain cases printed as strings beside payload
      records, but TLC has no total test separating the
      shapes (record-set membership errors on the string,
      STRING membership on the record, cross-shape
      equality errors), so every case of a payload enum
      now prints as a record (`[tag |-> "idle"]`, domain
      `[tag: {"idle"}] \cup ...`); and the string
      case-conversion helpers read with `Head`/`Tail`,
      which TLC rejects on strings, so they slice with
      `SubSeq`. Each test also re-checks the generated
      module through the TLA+ frontend for the same
      verdict and state count
- [x] Harness: the multi-file example is one model over
      both its files (previously skipped as a
      subdirectory), and SANY/TLC run with an explicit
      `-Xmx4g` heap (break-continue's 4.3 MB generated
      module OOMs SANY's level check at the default heap);
      harness logic pinned by
      `Conformance/test_verify_with_tlc.py` (17 tests)
- [x] VM full suite 1074 tests pass (1072 + 2); corpus
      900 batch 895/900 (99.4%) unchanged, failures still
      the 5 verdict-differences; site generation succeeds
      (9 pages + llms.txt). Conformance/README,
      docs/modeling.md, README, and website conformance
      page updated (63/63 -> 70/70)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-106 pending)
- [ ] Next candidates: PaxosHow performance (invariant /
      guard evaluation at 3,921 states), EWD998ChanTrace
      CausalOrder function-set enumeration, wider
      tlaplus/Examples batch (runtime <= 5s)

## Slice 107: TLAPM residuals

- [x] `BY ONLY` / `USE ONLY` actually restrict the
      obligation (or the rest of the sequence) to the
      cited facts and definitions, as in TLAPM: the ONLY
      flag was parsed and ignored, and definitions were
      usable by default even where the script asked for
      ONLY. Context facts do not carry in, CASE
      implications close the goal only when cited, and
      uncited definitions stay folded; an expression fact
      under ONLY is still discharged from the full context
      before it may be cited. A narrowed obligation that
      is not discharged is unproven, never refuted, with
      the uncited definitions named. `HIDE ONLY` is a
      parse error
- [x] Liveness proof scripts: a bare `BY PTL` on a
      temporal goal is attempted by the built-in temporal
      rules (WF1/SF1/variant obligations and leads-to
      chains through discharged steps); an eventually
      goal also closes through legs whose first source the
      model's Init implies. Isabelle/Zenon/LS4 stay
      unproven with the built-in attempt's reason appended
      -- never substituted silently, and a bare `BY Zenon`
      still proves nothing
- [x] `tla tlapm [-config FILE] [--variant EXPR]
      [--via EXPR] [--smt[=PATH]] <file.tla>`: the
      THEOREM/PROOF obligation engine as its own entry
      point. Exit 0 all proved, 1 refuted, 3 unproven
      (including a module with no theorems: nothing was
      discharged), 2 usage/parse error; `.swift` files and
      `--invariant`/`--lemma` are rejected
- [x] Slice107Tests, 7 tests written first. VM full
      suite 1081 tests pass (1074 + 7); corpus 900 batch
      895/900 (99.4%) unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt). CLI checked by hand: tlapm
      proved exit 0, no-theorems exit 3, backend unproven
      exit 3, .swift/--invariant exit 2
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-107 pending)
- [ ] Next candidates: PaxosHow performance, EWD998ChanTrace
      CausalOrder function-set enumeration, wider
      tlaplus/Examples batch (runtime <= 5s; approval
      pending), Isabelle/Zenon backends proper

## Slice 109: config discovery and watch mode

- [x] Config discovery as in TLC / tla-ts, on every
      command: `-config` wins over the sibling `.cfg`
      beside the model (`Counter.tla` reads
      `Counter.cfg`), a missing explicit config is a
      file error rather than a silent fall back, and
      the run prints which config it read
      (`Checking TwoPhaseCommit.tla with
      TwoPhaseCommit.cfg (discovered beside the
      model)`); the JSON object carries it as a
      `config` field (`{"path", "source":
      "explicit"|"discovered"}`, or null). A `.cfg` or
      extensionless input names its model
      (`tla Counter.cfg` / `tla Counter` check
      `Counter.tla`, or `Counter.swift` with no `.tla`
      sibling). A `.cfg` beside (or given for) a Swift
      model -- previously `-config` was silently
      ignored there -- now governs the generated
      module: its SPECIFICATION / INVARIANT / PROPERTY
      / CONSTANTS govern check/lint/prove of the
      generated TLA+ instead of the doc-comment tags
      (a liveness PROPERTY sees the generated Spec,
      which carries no fairness; documented)
- [x] `--watch` on every command
      (`--watch-interval SECONDS`, default 0.5): polls
      the model, its `.cfg`, and sibling
      `.tla`/`.cfg`/`.swift` modules by content
      fingerprint and reruns the command as a child
      process on any change (edit, deletion,
      recreation, sibling appearing), printing each
      run's outcome and exit code until Ctrl-C. With
      `--format json` each run is one JSON object per
      line on stdout and banners go to stderr. The
      pure pieces (discovery, model resolution,
      snapshots, child arguments) live in the library
      (`ConfigDiscovery.swift`)
- [x] Slice109Tests, 9 tests written first (red
      confirmed). VM full suite 1097 tests pass
      (1088 + 9); corpus 900 batch 895/900 (99.4%)
      unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt). CLI checked by hand:
      discovered/explicit/.cfg-input/extensionless
      check, Swift model with sibling .cfg, lint and
      prove via .cfg input, missing explicit config
      exit 2, and a JSON watch run rerunning on edit
      with banners on stderr
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-109 pending)
- [ ] Next candidates: PaxosHow performance, EWD998ChanTrace
      CausalOrder function-set enumeration, wider
      tlaplus/Examples batch (runtime <= 5s; approval
      pending), Isabelle/Zenon backends proper

## Slice 110: deeper type checking

- [x] Enum payload arguments are checked against the
      payload's type wherever a case is constructed
      (assignment, initial value, helper result,
      collection element) and in literal switch
      patterns, labelled and unlabelled; previously
      `.failed(code: true)` reached the checker with a
      Bool where the domain says Int
- [x] A bare `nil` no longer infers as "unknown" and
      slips past every expected-type check: it widens
      a collection literal to optional elements
      (`[1, nil]` is `[Int?]`, likewise set literals
      and dictionary values), makes a ternary or `??`
      result optional, and is refused with a column
      where a non-optional value is required -- a
      collection element or dictionary value against a
      known type, a tuple element, an append/insert/
      remove/contains argument, a subscript key or
      assigned value, an operator operand, a
      condition, a string-method argument. Optional
      positions still take nil, and `contains` now
      requires assignment compatibility (an `Int?`
      does not fit `[Int].contains`; the wrapped
      `Int` fits `[Int?].contains`)
- [x] A set variable no longer compares equal to an
      array variable; only the literal spelling
      (`seen == [.a, .b]`) is a set comparison, as
      Swift spells set literals as array literals
- [x] Mismatch diagnostics name the column of the
      offending value (assignment, subscript
      assignment, append/insert/remove argument,
      contains argument, payload argument), so the
      snippet caret lands on the value
- [x] Slice110Tests, 9 tests written first (red
      confirmed). VM full suite 1106 tests pass
      (1097 + 9); corpus 900 batch 895/900 (99.4%)
      unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt). CLI checked by hand: a
      payload mismatch is exit 2 with the caret under
      the argument; the counter example still exits 1
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-110 pending)
- [ ] Next candidates: PaxosHow performance, EWD998ChanTrace
      CausalOrder function-set enumeration, wider
      tlaplus/Examples batch (runtime <= 5s; approval
      pending), Isabelle/Zenon backends proper

## Slice 111: error taxonomy

- [x] Every diagnostic carries a stable classification
      code -- `TLAError.code` in the library, `error.code`
      in JSON output -- mirroring tla-ts's named errors
      in `errors.ts` where tla-swift has the same
      boundary: `parse`, `semantic`, `config`,
      `missingModule`, `evaluation`, `usage`, plus
      CLI-only `file`. The per-class mapping, including
      tla-ts classes with no counterpart here (its
      TypeScript frontend, PlusCal, Zenon/Isabelle and
      SMT internals, V8 resource limits, engine-internal
      consistency classes), is the table in
      docs/modeling.md, "Error taxonomy"
- [x] Two classes that folded into their neighbours are
      now their own, as in tla-ts: a malformed `.cfg` is
      `TLAError.config` (was a plain parse error), and an
      EXTENDS / INSTANCE / import naming a module that
      is not there is `TLAError.missingModule` (was a
      generic semantic error). A crash carries
      `code: "evaluation"` in JSON, an undecided proof
      `code: "undecided"`, and a CLI file error
      `code: "file"` (other bare CLI messages are
      `usage`). Exit codes unchanged
- [x] Slice111Tests, 5 tests written first (red
      confirmed). VM full suite 1111 tests pass
      (1106 + 5); corpus 900 batch 895/900 (99.4%)
      unchanged, failures still the 5
      verdict-differences; site generation succeeds
      (9 pages + llms.txt). CLI checked by hand: unknown
      import is `missingModule` exit 2, a missing model
      file is `file` exit 2, a malformed discovered
      `.cfg` is `config` exit 2 with the `.cfg`'s line
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-111 pending)
- [ ] Next candidates: PaxosHow performance, EWD998ChanTrace
      CausalOrder function-set enumeration, wider
      tlaplus/Examples batch (runtime <= 5s; approval
      pending), Isabelle/Zenon backends proper

## Slice 112: benchmark performance

- [x] Remeasured the three benchmarks in release at
      `caac3e7` and profiled commit/philosophers/queue
      with `gprofng`: commit was dominated by record
      comparison (`checkComparable` sorting entries by
      built sort-key strings per comparison, 23.8%
      inclusive), set canonicalisation hashing records
      into a `Set` plus a quadratic duplicate merge, and
      sort keys built from mapped-and-joined strings
- [x] Removed the repeated work, semantics unchanged:
      scalar-kind dictionary keys sort by the scalar
      (exactly sort-key order), sort keys append into one
      string, merge-safe sets of dictionaries/arrays
      canonicalise by keyed sort plus adjacent dedup,
      scalar equality skips checks it always passes (two
      model values still checked), record equality tries
      pairwise entry order first, EXCEPT walks its path
      by index, fingerprint strings mix eight bytes at a
      time (fingerprint values change; nothing persists
      them, hi half is still `fastStateHash`)
- [x] Same-session interleaved release A/B, single
      worker, medians: commit 52.31 s -> 40.89 s (two
      pairs), philosophers 5.42 s -> 4.98 s (three
      pairs), queue 0.45 s -> 0.46 s (seven pairs, flat
      within noise, no improvement claimed). Peak RSS
      unchanged (~80/~43/~34 MB), state counts unchanged
      (282,251 / 128,889 / 44,044), `-workers 2` agrees
      on queue and philosophers
- [x] Slice112Tests, 4 tests written first pinning the
      semantics (sort-key prefix order, cross-representation
      dedup keeping the first spelling, record comparison
      failure order, small benchmark shapes, nested
      EXCEPT). VM full suite 1115 tests pass (1111 + 4);
      corpus 900 batch 895/900 (99.4%) unchanged,
      failures still the 5 verdict-differences; site
      generation succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-112 pending)
- [ ] Next candidates: PaxosHow performance, EWD998ChanTrace
      CausalOrder function-set enumeration, wider
      tlaplus/Examples batch (runtime <= 5s; approval
      pending), Isabelle/Zenon backends proper

## Slice 113: Examples batch widened, PaxosHow, CausalOrder

- [x] User approved processing tlaplus/Examples model
      files as checker input (2026-12-25; no checkout
      code/scripts executed). Batch widened to recorded
      runtime <= 5s, 60s per-model timeout: 120 models,
      99/120 before fixes, 100/120 after
- [x] PaxosHowToWinATuringAward/MCPaxosTiny: profiled
      (set canonicalisation 62% inclusive building
      sort-key strings by repeated String appends);
      sort keys now build into a reserved UTF-8 byte
      buffer decoded once, dictionary/array keys
      memoised in a bounded cache. >60s timeout ->
      46.3s -> 38.4s, 3,921 states, verdict unchanged;
      model now matches
- [x] EWD998ChanTrace: CausalOrder is a native builtin
      (topological order of happened-before, smallest
      ready entry in TLC value order, one-entry memo by
      log+clock; sequence clocks handled). Function-set
      enumeration crash gone; model reaches a
      postcondition verdict in ~31s but trace search
      stops at 5 explored states and TraceAccepted is
      violated vs manifest success -- remaining gap
      recorded in Conformance/README.md
- [x] Slice113Tests (sort-key bytes pinned, CausalOrder
      beyond the function-set cap, concurrent entries,
      VIEW level characterisation), written first:
      CausalOrder tests red (enumeration crash) before
      the fix. Existing Slice102 vectorClocks test
      caught sequence-clock handling, fixed in the
      builtin, assertion unchanged
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-113 pending)
- [ ] Next candidates: EWD998ChanTrace trace acceptance
      (search stops at 5 states), widened-batch clusters
      (parse gaps, unknown names, temporal PROPERTY
      shapes, MCBinarySearch function set, 60s timeouts),
      Isabelle/Zenon backends proper


## Slice 114: Examples residual clusters

- [x] Widened Examples batch (runtime <= 5s, 60s
      per-model timeout): 100/120 -> 107/120 match
- [x] EWD998ChanTrace trace accepted (661 states,
      55.0s in batch): VIEW evaluated at the state's
      own TLCGet("level") with the caller's level
      restored for the action constraint; step
      predicates convert <<A>>_e / [A]_e instead of
      crashing; ndJsonDeserialize/JsonDeserialize
      memoised by path + exact file text
- [x] MCLiveWriteThroughCache matches (5,196 states):
      []<>P \/ []<><<A>>_e classifies with P restricting
      the violating cycle; quantified conjunction of
      fairness keeps every instance (synthetic combined
      actions reused only when identical)
- [x] Temporal shapes: IF-then-else eventually
      (CoffeeCan100Beans 5,150), P => []Q and
      ([]P) => <>Q (nbacg 24,922), []<>P \/ []<>Q,
      <>P \/ <>Q
- [x] Action extraction: UNCHANGED of a tuple
      definition expands (SDP both match); binder
      domains collect state reads transitively through
      definitions (AllocatorRefinement 1,690;
      SimplifiedFastPaxos parses, 60s timeout)
- [x] LeastCircularSubstring matches (8,554):
      definable backslash infix from EXTENDed modules;
      scoped standard-operator cfg override falls back
      to unscoped when merged by EXTENDS (broader than
      TLC scoping, recorded)
- [x] atoi builtin, BY DEF operator symbol,
      WellFoundedInduction bundle, incremental
      conjunction-solver budget (TestGraphs /
      MCQuicksort / byzpaxos / MCBinarySearch move to
      their next gaps, recorded in Conformance/README)
- [x] Slice114Tests, 15 tests written first (each red
      before its fix; two temporal tests' models needed
      WF added, assertion intent unchanged). VM full
      suite 1134 tests pass (1119 + 15); corpus 900
      batch 895/900 (99.4%) unchanged, failures still
      the 5 verdict-differences; site generation
      succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; 2026-12-24 covered slices 41-90, slice
      91 docs only, slices 92-114 pending)
- [ ] Next candidates: subexpression !(args)
      (MCQuicksort, byzpaxos), nested INSTANCE chains
      (EWD998ChanID), operator-constant INSTANCE
      substitution (TestGraphs), cfg = [Module] scoped
      override (NanoBlockchain), \cdot composition
      (FiniteMonotonic), lazy binder/function-set
      enumeration (MCBinarySearch, YoYo,
      TransitiveClosure), timeout performance
      (GameOfLife, SlidingPuzzles, SimplifiedFastPaxos),
      Isabelle/Zenon backends proper

## Slice 115: Examples residual clusters (112/120)

- [x] Parse gaps: \cdot action composition,
      subexpression !(args) instantiation
      (MCQuicksort, byzpaxos match), cfg = [Module]
      scoped override (NanoBlockchain matches)
- [x] Unknown names: nested INSTANCE chains
      (EWD998ChanID 14 states), operator-constant
      INSTANCE substitution (TestGraphs runs, 60s
      timeout in fairness-enabled exploration)
- [x] Lazy function-set enumeration (MCBinarySearch
      matches)
- [x] Regressions found and fixed test-first:
      constant folding must not fold expressions
      reading binder-bound names free (Paxos false
      safety violations, four segfaults); predicate
      solver must not truncate partial assignments
      mid-search (ACP fairness-enabled misjudged)
- [x] Slice115Tests, 26 tests written first. VM full
      suite 1160 tests pass (1134 + 26); corpus 900
      batch 895/900 (99.4%) unchanged; Examples
      112/120, remaining 8 all 60s timeouts; site
      generation succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-115 pending)
- [ ] Next candidates: timeout performance
      (GameOfLife, SlidingPuzzles,
      SimplifiedFastPaxos, TransitiveClosure,
      YoYoAllGraphs, MCCRDT, TestGraphs fairness,
      EWD998ChanTrace), Isabelle/Zenon backends proper

## Slice 116: timeout performance (115/120)

- [x] Symmetry canonicalisation: candidate sort keys
      computed without building the permuted candidate
      (fused key walk, early prefix abandonment,
      prepared lookup tables gated by key kind,
      dictionary entries sorted by the scalar fast path
      instead of valueOrderKey strings per comparison).
      SimplifiedFastPaxos (1,207 states, 144-permutation
      group) >65 s -> 46.4 s, verdict and state count
      unchanged; canonical identity pinned against the
      brute-force least-permuted form incl. orbit members
- [x] IOEnv is a closed constant (constant folding and
      operator memoisation treat it like Nat/STRING) and
      its record is built once per process. TestGraphs
      (2,590 states) >65 s -> 16.8 s
- [x] Deserialize cache validated by size+mtime stamp,
      so an unchanged trace file is not re-read per
      successor; edited files still re-parse (pinned).
      EWD998ChanTrace (661 states) 60.7 s -> 16.8 s
- [x] Predicate-solver enumeration sorts by a precomputed
      variable index map, not firstIndex scans
- [x] Slice116Tests, 4 tests. VM full suite 1164 tests
      pass (1160 + 4); corpus 900 batch 895/900 (99.4%)
      unchanged; Examples 115/120, remaining 5 all 60 s
      timeouts (MCCRDT, GameOfLife, SlidingPuzzles,
      TransitiveClosure, YoYoAllGraphs); site generation
      succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-116 pending)
- [ ] Next candidates: remaining timeout performance
      (MCCRDT, GameOfLife, SlidingPuzzles,
      TransitiveClosure, YoYoAllGraphs),
      Isabelle/Zenon backends proper

## Slice 117: timeout performance, common bottlenecks (115/120)

- [x] Profiled the 5 remaining timeouts (gprofng, release):
      set canonicalisation / comparability validation of
      already-canonical values, sort-key building, name
      collection per substitution and LET evaluation, and
      YoYoAllGraphs' Init (98.7% in solveInit:
      IsStronglyConnected over all 1,024 edge subsets via
      path enumeration)
- [x] Bundled UndirectedGraphs AreConnectedIn /
      ConnectedComponents are reachability closures
      (equivalent on finite graphs; pinned incl. empty and
      loop-edge graphs). YoYoAllGraphs Init: >45 s at a
      100-state bound -> 2.3 s; 1,000 states in 9.4 s
- [x] canonicalSetElements scalar already-canonical fast
      path + memoised canonical forms; sortedDictionaryEntries
      already-sorted fast path; sort-key cache covers sets;
      validateComparableElements memoises successes;
      areTriviallyComparable covers structural pairs
      (edge sets, message records) soundly
- [x] namesAppearing accumulates into one set (and counts
      memberAccess bases); substituting scans names once,
      returns the expression untouched when no assignment
      name appears, and precomputes assignment value names
      for capture checks; capturedBindings collects names
      once for environment + operators
- [x] Same-session interleaved A/B, release, bounded runs:
      SlidingPuzzles 1,000 states 7.3 s -> 4.4 s (-40%),
      MCCRDT 1,000 states 2.07 s -> 1.92 s, YoYoAllGraphs
      as above; GameOfLife 2,000 states 1.79 s -> 1.95 s
      (no improvement; evaluator retain/release and
      name interning dominate there). None of the 5
      reaches the 60 s cap yet: MCCRDT 25,000 states,
      GameOfLife 65,536, SlidingPuzzles (Klotski),
      TransitiveClosure (ASSUME equivalence over all
      relations), YoYoAllGraphs 26,731 at ~9 ms/state
- [x] Slice117Tests, 10 tests. VM full suite 1174 tests
      pass (1164 + 10); corpus 900 batch 895/900
      (99.4%) unchanged; Examples 115/120, remaining 5
      the same 60 s timeouts; no verdict or state count
      changed anywhere
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-117 pending)
- [ ] Next candidates: evaluator-level performance
      (retain/release, captured-binding installation,
      name interning) for the remaining timeouts,
      Isabelle/Zenon backends proper

## Slice 118: evaluator-level performance (115/120)

- [x] Profiled the 5 remaining timeouts and the
      benchmarks (gprofng, release): retain/release,
      Hasher seeding/SipHash in Value's synthesised
      Hashable, name interning under lock on captured
      binding installation, string-set name collection
      per LET/operator argument, sort-key building for
      tuple sets and tuple-keyed dictionaries
- [x] Value.hash(into:) is the fast structural mix
      (one combine); set/dictionary semantics pinned
      incl. cross-representation distinctness
- [x] Captured bindings collected and installed by
      interned id (collectNameIDs mirrors collectNames;
      captures sorted by id for deterministic equality);
      no string hashing or interner lock per invocation
- [x] Scalar-tuple order is structural (exactly the
      sort-key order, pinned against built keys):
      tuple sets canonicalise and tuple-keyed
      dictionary entries sort without sort keys;
      sequence-dictionary hash check fails fast on a
      non-int first key instead of allocating
- [x] Same-session interleaved A/B, release: GameOfLife
      4,000 states 1.91 s -> 1.34 s (-30%),
      SlidingPuzzles 1,000 states 4.56 s -> 4.28 s,
      MCCRDT 1,000 states 1.91 s -> 1.88 s (within
      noise), YoYoAllGraphs 1,000 states 9.63 s ->
      9.63 s (no improvement). Benchmarks: commit
      282,251 states 33.9/31.6 s -> 29.7/29.9 s,
      philosophers 128,889 states 4.87 s -> 4.97 s
      (within noise), queue 44,044 states 0.46 s ->
      0.45 s. Verdicts and state counts unchanged
      everywhere; none of the 5 reaches the 60 s cap
- [x] Slice118Tests, 5 tests. VM full suite 1179 tests
      pass (1174 + 5); corpus 900 batch 895/900
      (99.4%) unchanged; Examples 115/120, remaining 5
      the same 60 s timeouts
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-118 pending)
- [ ] Next candidates: remaining timeout performance
      (retain/release in the tree-walking evaluator,
      TransitiveClosure ASSUME enumeration),
      Isabelle/Zenon backends proper

## Slice 119: Isabelle/Zenon backend invocation

- [x] `BY Isabelle` / `BY Isa("blast")` / `BY Zenon`
      invoke external backends (ProofBackends.swift)
      under the SMT soundness contract: obligation
      translated to an Isabelle/HOL theory session
      (`isabelle build`) or a TPTP problem for Zenon
      (ordered-ring axioms for arithmetic), only the
      success response proves, failure/absence/timeout/
      untranslatable goal stay unproven with the reason,
      never a refutation
- [x] Discovery $TLA_ISABELLE / $TLA_ZENON then PATH,
      explicit options, --isabelle[=PATH] /
      --zenon[=PATH] CLI flags; Isabelle tactic
      allowlist (no `sorry` smuggling); bare backend
      asks it alone, beside facts built-in fallback
      with both reasons named; expression facts
      attempted too; shared external-process runner
- [x] Slice119Tests, 11 tests (fake backends; real
      tests gated on PATH discovery). VM full suite
      1190 tests pass (1179 + 11); corpus 900 batch
      895/900 (99.4%) unchanged; site builds
      (9 pages + llms.txt). Real Zenon from
      the TLAPS 1.5.0 bundle (temp, uncommitted) proves
      `n + 0 = n` and stays unproven naming its error
      on the nonlinear obligation; the bundle's
      Isabelle 2011-1 has no `build` tool and the
      official archive download failed, so real modern
      Isabelle is unverified
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-119 pending)
- [ ] Next candidates: remaining timeout performance,
      real modern Isabelle verification, LS4/PTL
      backend proper

## Slice 120: remaining timeout performance (116/120)

- [x] Profiled TransitiveClosure's ASSUME enumeration:
      TC3 = TC4 was 74.5 s of the 76.5 s first ASSUME
      (TC1 = TC2 1.1 s, TC2 = TC3 0.3 s). Two memoisation
      refusals caused it: a call to a LET operator read as
      a caller-supplied operator parameter, so TC1/TC4
      could not memoise by argument; and a parameterless
      LET value referencing a sibling binding (TC4's
      RR == TCR(T \ {r}) reads r) counted as recursive,
      so RR re-evaluated TCR at every read in the
      comprehension predicate, branching exponentially
      down the recursion
- [x] LET operator calls are pure exactly when the
      binding body, checked in definition scope, is
      (binder/parameter shadowing still refuses); a LET
      value referencing a sibling may cache its first
      evaluation, only a self-read stays uncached (the
      cache is stored after success, so a mutually
      recursive pair that never produces a value caches
      nothing)
- [x] Same-session interleaved A/B, release:
      TransitiveClosure >70 s (timeout; 96.1 s with the
      LET-operator fix alone) -> 9.5/9.4 s, verdict and
      0 explored states unchanged. Bounded 1,000-state
      runs of the other four timeouts unchanged within
      noise (MCCRDT ~1.9 s, GameOfLife ~1.3 s,
      SlidingPuzzles ~4.3 s, YoYoAllGraphs ~9.4 s);
      none reaches the 60 s cap yet
- [x] Slice120Tests, 10 tests. VM full suite 1200 tests
      pass (1190 + 10); corpus 900 batch 895/900
      (99.4%) unchanged; Examples 116/120, remaining 4
      the same 60 s timeouts (MCCRDT, GameOfLife,
      SlidingPuzzles, YoYoAllGraphs)
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-120 pending)
- [ ] Next candidates: remaining timeout performance
      (evaluator retain/release), real modern Isabelle
      verification, LS4/PTL backend proper

## Slice 121: remaining timeout performance (116/120)

- [x] Profiled the four remaining 60 s timeouts
      (gprofng, release): substitution's entry scan
      dominated YoYoAllGraphs (substituting 52%
      inclusive, collectAppearingNames 35%, Set<String>
      insertion 19%) and SlidingPuzzles
      (collectAppearingNames 16%). Every substituting
      call built the full appearing-name Set<String>
      plus a name set per assignment value, and the
      shadow-narrowed recursive calls omitted
      valueNames, re-entering that scan over the whole
      subtree at every binder body
- [x] Entry scan now decides relevance, renaming, and
      binder presence in one walk with no name set
      built (linear candidate compare, early exit);
      value name sets are collected only when a binder
      could capture; narrowed calls keep assignments
      and valueNames paired; the captured-name union
      is built only when a binder name actually
      appears in an inserted value; name scans walk
      children through a visitor instead of allocating
      a child array per node
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs each: YoYoAllGraphs 1,000 states
      9.89/9.73 s -> 6.54/6.48 s (-34%),
      SlidingPuzzles 1,000 states 4.14/4.20 s ->
      3.76/3.69 s (-11%), MCCRDT 2,000 states and
      GameOfLife 8,000 states unchanged within noise.
      Benchmarks: philosophers 128,889 states and
      queue 44,044 states unchanged within noise.
      Verdicts and state counts unchanged everywhere;
      none of the four reaches the 60 s cap yet
      (YoYoAllGraphs still ~6.5 ms/state over 26,731
      states, GameOfLife's cost is successor
      evaluation over 65,536 initial states)
- [x] Slice121Tests, 7 tests. VM full suite 1207 tests
      pass (1200 + 7); corpus 900 batch 895/900
      (99.4%) unchanged; Examples 116/120, remaining 4
      the same 60 s timeouts (MCCRDT, GameOfLife,
      SlidingPuzzles, YoYoAllGraphs)
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-121 pending)
- [ ] Next candidates: remaining timeout performance
      (evaluator retain/release, substitution tree
      rebuild per successor), real modern Isabelle
      verification, LS4/PTL backend proper

## Slice 122: remaining timeout performance (116/120)

- [x] Profiled YoYoAllGraphs (gprofng, release):
      `substituting` 34% inclusive, retain/release
      dominating; every relevant substitution rebuilt
      the whole tree including subtrees mentioning none
      of the substituted/renamed names, and target
      rewriting rebuilt definition bodies whole per
      expansion
- [x] Expressions carry a construction-time summary:
      56-bit bloom of names read as identifier, operator
      call, or member-access base, plus prime/binder/
      ENABLED flags. Substitution and its entry scan
      prune disjoint subtrees (binder presence from the
      flag; a candidate occurring only as a binder name
      is not a read and drops out), target rewriting
      prunes prime-free subtrees in actions and
      variable-free subtrees in Init, `containsEnabled`
      is a flag read. Bloom false positives only cost
      the rebuild
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: YoYoAllGraphs 1,000 states
      6.67/6.63 s -> 6.25/5.78 s, SlidingPuzzles 1,000
      states 3.68/3.82 s -> 3.33/3.49 s, MCCRDT 2,000
      states and GameOfLife 8,000 states unchanged
      within noise; philosophers 128,889 states and
      queue 44,044 states unchanged. Verdicts and state
      counts unchanged; none of the four reaches the
      60 s cap yet
- [x] Slice122Tests, 8 tests (written first; red on the
      missing summary, semantics pinned for pruning:
      member-access base, operator-call substitution,
      shadowed-only occurrence, capture avoidance,
      renaming, each binder shape). VM full suite 1215
      tests pass (1207 + 8); corpus 900 batch 895/900
      (99.4%) unchanged, failures still the 5
      verdict-differences; Examples 116/120, remaining 4
      the same 60 s timeouts (MCCRDT, GameOfLife,
      SlidingPuzzles, YoYoAllGraphs)
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-122 pending)
- [ ] Next candidates: remaining timeout performance
      (evaluator retain/release, mentionsTargets
      definition expansion), real modern Isabelle
      verification, LS4/PTL backend proper

## Slice 123: remaining timeout performance (116/120)

- [x] Profiled all four remaining 60 s timeouts
      (gprofng, release): retain/release everywhere,
      `substituting` ~33% inclusive on YoYoAllGraphs,
      `mentionsTargets` re-expanding definitions and
      `expandCallsMentioningTargets` asking it up to
      four times per layer, every identifier/call
      construction hashing its name again for the bloom
      summary, `operators[name]` interning (lock +
      SipHash) per node in the solver, and
      `internAwareSortKey` rebuilding dictionary key
      sort keys per comparison
- [x] Bloom bit derived from the interned name id
      (splitmix), so construction hashes no string for
      the summary; solver operator/environment lookups
      by expression name id; mentions computed once per
      side in `expandCallsMentioningTargets`;
      `mentionsTargets` walk uses the child visitor and
      insert/remove expanding set instead of child
      arrays and union copies; substitution entry scan
      tracks a remaining count instead of `allSatisfy`
      per node; dictionary sort key decorates once
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: YoYoAllGraphs 1,000 states
      5.58/5.82 s -> 5.14/5.21 s, MCCRDT 2,000 states
      4.20/4.52 s -> 4.09/3.91 s, SlidingPuzzles 1,000
      states 3.63/3.52 s -> 3.35/3.46 s, GameOfLife
      8,000 states unchanged within noise. Verdicts and
      state counts unchanged; none of the four reaches
      the 60 s cap yet
- [x] Slice123Tests, 5 tests. VM full suite 1220 tests
      pass (1215 + 5); corpus 900 batch 895/900
      (99.4%) unchanged; Examples 116/120, remaining 4
      the same 60 s timeouts (MCCRDT, GameOfLife,
      SlidingPuzzles, YoYoAllGraphs)
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-123 pending)
- [ ] Next candidates: remaining timeout performance
      (evaluator retain/release, mentionsTargets
      definition expansion), real modern Isabelle
      verification, LS4/PTL backend proper

## Slice 124: LS4/PTL backend

- [x] `BY LS4` / `BY LS4T(seconds)` / `BY PTL` (bare and
      beside cited facts) request the external LS4
      propositional-temporal-logic decision procedure,
      the same backend TLAPM names by both spellings;
      discovery `$TLA_LS4` -> PATH `ls4`, explicit
      `LS4BackendOptions` / `--ls4[=PATH]` /
      `--ls4-timeout SECONDS`
- [x] Same soundness contract as Isabelle/Zenon: the
      negated obligation (initial facts, cited proved
      steps/theorems/library lemmas held always, negated
      goal) is translated to separated normal form (TRP
      initial/always/next/sometime clauses, state
      predicates abstracted as atoms by syntactic shape,
      WF/SF expanded with ENABLED atomic, UNCHANGED
      preservation clauses for atoms reading only covered
      variables) and only LS4's UNSAT proves; SAT (a
      model of the abstraction, not a counterexample),
      absence, timeout, and untranslatable goals stay
      unproven with the reason named under the spelling
      the script used; the backend never refutes
- [x] Bare `BY LS4` tries that backend alone (never
      substituted silently); beside cited facts the
      built-in prover is the fallback; `BY PTL` keeps
      the built-in temporal rules as fallback in both
      forms, preserving the slice-107 contract
- [x] Always-lifting is withheld under ASSUME/CASE
      hypotheses (a step proved under `ASSUME x = 1`
      must not yield `[](x = 1)`); context facts stay
      initial, named assumptions and expression facts
      are never always-lifted
- [x] Slice124Tests, 9 tests (fake backend: UNSAT
      discharge with TRP shape pinned, PTL beside steps
      attempts LS4, SAT/absent/timeout stay unproven,
      beside-facts fallback, discovery order; real LS4
      when discoverable: induction QED and fairness
      goal prove, assumptions not always-lifted)
- [x] VM full suite 1229 tests pass (1220 + 9); corpus
      900 batch 895/900 (99.4%) unchanged, remaining 5
      the intentional verdict-differences
- [x] Real LS4 verified on the VM (built from
      ianhomer/ls4 HEAD 530d67a after recompiling the
      bundled Mach-O `core/aiger.o` for Linux; binary
      not committed, build steps in README); CLI smoke:
      `tla tlapm` induction QED proves with real ls4
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-124 pending)
- [ ] Next candidates: remaining Examples timeout
      performance (evaluator retain/release,
      mentionsTargets definition expansion), real modern
      Isabelle verification

## Slice 125: real modern Isabelle verification

- [x] Official Isabelle2026 Linux bundle downloaded to
      temp (1.4 GB, sha256
      858c995b32216b3876bf395c3be843147d1f1eee404bc6c958d7534ee335e48d,
      not committed; acquisition steps in README) and
      the generated theory checked against it: plain,
      quantified, and div/mod obligations prove, a
      nonlinear obligation the tactic cannot close
      stays unproven with the reason named
- [x] Defect found and fixed: cited facts were stated
      as unnamed `assumes` and the tactic ran on the
      goal alone, so a goal following from its facts
      failed to finish -- Isar tactics do not use
      unnamed assumptions. The generated proof now
      supplies them (`using assms by <tactic>`) whenever
      the obligation carries assumptions; `nlinarith`
      added to the tactic allowlist
- [x] Defect found and fixed: the external-process
      runner spawned its child with the host thread's
      signal mask, and under the Swift Testing runner
      (which blocks most signals) real Isabelle hung
      until the backend timeout while the same
      obligation proved in ~20 s from the CLI. The
      runner now spawns with a cleared mask and
      restores the host mask immediately after launch
- [x] Slice125Tests, 5 tests (fake backend: assumptions
      supplied to the tactic, omitted when none,
      child signal mask cleared; real Isabelle when
      discoverable: cited-fact and quantified
      obligations prove, ~20 s each serially; the
      slice-119 real test given the same generous
      timeout)
- [x] VM full suite 1234 tests pass (1229 + 5); corpus
      900 batch 895/900 (99.4%) unchanged, remaining 5
      the intentional verdict-differences; site builds
      (9 pages + llms.txt); CLI smoke with real
      Isabelle2026: range/quantified/div-mod prove
      (exit 0), nonlinear unproven (exit 3)
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-125 pending)
- [ ] Next candidates: remaining Examples timeout
      performance (evaluator retain/release,
      mentionsTargets definition expansion)

## Slice 126: remaining timeout performance

- [x] Profiled the four remaining 60 s Examples
      timeouts again: `substituting` about a third of
      YoYoAllGraphs inclusive, `mentionsTargets`
      expanding and substituting every definition call
      per ask, `evaluateLeaf` re-expanding its
      expression per candidate assignment, sort-key
      construction allocating a digits array per
      integer, and the canonical-set caches hashing
      every element of a domain-sized set (GameOfLife's
      65,536 functions) only to miss
- [x] Definition mentions are computed once per solver
      from the target-rewritten body (mentions plus the
      parameters the body actually reads, so an unread
      parameter's argument is not mentioned, exactly as
      substitution dropping it decided) and cached;
      recursion cycles, a parameter called as an
      operator, a nested fallback, a binder shadowing
      a variable or a referenced definition, and the
      depth guard all keep the expanding walk. The
      cache clears when LET operators register or
      restore. Candidate loops hoist the leaf expansion
      out of the per-candidate evaluation, and two
      double `mentionsTargets` asks are computed once
- [x] Sort-key integer and count digits are written in
      place (key bytes unchanged); canonicalisation of
      a large set bypasses the whole-set and per-element
      key caches whose lookups hash every record only
      to miss; binder copies keep their interned id
      instead of re-interning per rebuild
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: SlidingPuzzles 1,000 states
      3.53/3.38 s -> 3.01/2.56 s, GameOfLife 8,000
      states 1.65/1.56 s -> 1.00/1.21 s, YoYoAllGraphs
      1,000 states and MCCRDT 2,000 states unchanged
      within noise. Verdicts and state counts
      unchanged; none of the four reaches the 60 s cap
      yet, honestly recorded rather than claimed
- [x] Slice126Tests, 8 tests. VM full suite 1242 tests
      pass (1234 + 8); Examples 116/120,
      remaining 4 the same 60 s timeouts (MCCRDT,
      GameOfLife, SlidingPuzzles, YoYoAllGraphs);
      corpus 900 batch 895/900 (99.4%) unchanged
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-126 pending)
- [ ] Next candidates: remaining timeout performance
      (evaluator retain/release)

## Slice 127: remaining timeout performance

- [x] Profiled the four remaining 60 s Examples
      timeouts (gprofng, bounded runs): YoYoAllGraphs
      `substituting` 30% inclusive with alpha-renaming
      and captured-name unions prominent, GameOfLife
      canonicalisation 47% building a sort key per
      `[Pos -> BOOLEAN]` function, MCCRDT function
      application/EXCEPT paying the generic
      comparability/equality walk per entry, and
      retain/release prominent throughout
- [x] Capture avoidance now uses the substituted
      value's free names, not every appearing name: a
      name bound inside the value (YoYo's LET
      `downMsgs == {msg \in mailbox[n] : ...}`) no
      longer renames same-named binders in the target
      or rebuilds the body per successor. Alpha
      renaming prunes binder-free subtrees untouched
      (source column preserved)
- [x] Fixed-shape dictionaries/arrays (Bool/Int leaves,
      entries already in key order) canonicalise by a
      structural order mirroring the sort key exactly,
      without building a key per function; unsorted or
      variable-shape parts keep the built-key path
- [x] Scalar dictionary keys (Bool/Int/String/model
      value) search by direct comparison in function
      application and EXCEPT, preserving TLC's
      linear-search failure order (an incomparable
      typed model value reached before the match still
      fails; EXCEPT still only searches by equality)
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: YoYoAllGraphs 1,000 states
      13.10/12.85 s -> 11.86/11.62 s, SlidingPuzzles
      1,000 states 6.67/6.62 s -> 6.44/6.41 s,
      GameOfLife 8,000 states 2.23/2.07 s ->
      1.52/1.78 s, MCCRDT 2,000 states 9.39/9.40 s ->
      8.82/8.66 s. Verdicts and explored counts
      unchanged; none of the four reaches the 60 s cap
      yet, honestly recorded rather than claimed
- [x] Slice127Tests, 6 tests. VM full suite 1248 tests
      pass (1242 + 6); corpus 900 batch 895/900
      (99.4%) unchanged. Examples batch this session
      115/120: the same four 60 s timeouts plus
      SimplifiedFastPaxos/Paxos, which also exceeds
      the cap with the pre-slice binary this session
      (88.14/87.64 s before, 89.04/89.94 s after,
      1,207 states both), so the fifth timeout is
      session load, not a slice regression; the
      recorded 116/120 stands on the earlier session
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-127 pending)
- [ ] Next candidates: remaining timeout performance
      (evaluator retain/release)

## Slice 128: remaining timeout performance (2026-12-26)

- [x] Profiled the four remaining timeouts (gprofng,
      bounded runs): fixed-shape canonicalisation
      comparing GameOfLife's shared domain keys entry
      by entry per function pair, tuple binder
      component ids re-interned per binder evaluation,
      EXCEPT repeating its linear key search after a
      direct-index hit, operator calls collecting a
      memoisation argument array when already known
      ineligible, retain/release throughout
- [x] Identical value buffers decide equality,
      dictionary-key trivial comparability, and
      fixed-shape sort order without a structural
      walk (callers validate the fixed shape first)
- [x] Tuple binder component ids interned once when
      the names are set; EXCEPT trusts its
      direct-index hit; ineligible operator calls
      collect no argument array; memoisation node cap
      stops at the cap; saved-binding lookups build
      no id array per call; environment reads scan
      from the most recent binding (ids are unique)
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: GameOfLife 20,000 states
      2.09/2.14 s -> 1.98/1.92 s; YoYoAllGraphs 1,000
      states, SlidingPuzzles 1,000 states, MCCRDT
      2,000 states unchanged within session noise.
      Verdicts and explored counts unchanged; none
      of the four reaches the 60 s cap yet, honestly
      recorded rather than claimed
- [x] Slice128Tests, 6 tests. VM full suite 1254 tests
      pass (1248 + 6); corpus 900 batch 895/900
      (99.4%) unchanged. Examples batch this session
      115/120, as in the previous session under load;
      the recorded 116/120 stands on the earlier
      session
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-128 pending)
- [ ] Next candidates: remaining timeout performance
      (evaluator retain/release, Expr copying in
      substitution and child walks)

## Slice 129: remaining timeout performance (2026-12-26)

- [x] Profiled YoYoAllGraphs (gprofng, bounded run):
      retain/release throughout, `substituting` about
      25% inclusive, `forEachExpressionChild` about 14%
      inclusive, every walk copying the `Expr` it
      visits; `rewriteTargets` also rebuilt the
      variable-name bloom (an interner lookup per
      variable) on every call, and expanding a
      definition rebuilt its target-rewritten body per
      successor
- [x] The substitution, name-scan, alpha-renaming,
      rebuilding, and child walks take the expression
      `borrowing` (child closures too), as do the
      solver's mention walks; `rebuildingExpression`
      now preserves source columns it used to drop
      (pinned by a test that failed first)
- [x] Target-rewritten definition bodies are cached
      per solver by definition and bound set, cleared
      with the mentions cache when LET operators
      register or restore; the variable bloom is
      computed once per solver; LET-binding
      substitution decides identity from the name
      bloom instead of a structural equality walk per
      pass, and expanding calls no longer pays a
      structural equality walk to learn nothing
      changed
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: GameOfLife 8,000 states
      1.73/1.77 s -> 1.55/1.46 s; YoYoAllGraphs 1,000
      states, SlidingPuzzles 1,000 states, and MCCRDT
      2,000 states unchanged within session noise.
      Verdicts and explored counts unchanged; none of
      the four reaches the 60 s cap yet, honestly
      recorded rather than claimed
- [x] Slice129Tests, 7 tests. VM full suite 1261 tests
      pass (1254 + 7); corpus 900 batch 895/900
      (99.4%) unchanged. Examples batch this session
      115/120, as in the previous sessions under load
      (SimplifiedFastPaxos/Paxos also exceeds the cap);
      the recorded 116/120 stands on the earlier
      session
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-129 pending)
- [ ] Next candidates: remaining timeout performance
      (evaluator retain/release)

## Slice 130: remaining timeout performance (2026-12-26)

- [x] Profiled YoYoAllGraphs and MCCRDT (gprofng,
      bounded runs): retain/release throughout,
      `substituting` about 22% inclusive on YoYo (its
      entry scan walking the whole tree even after
      every candidate was found, because binder
      presence was still undecided), `mentionsWalk`
      about 13% inclusive building and unioning a
      fresh `Set<String>` at every node and copying
      the bound set at every binder, environment
      reads copying each scanned entry
- [x] Binder presence comes from the expression
      summary flag, so the substitution entry scan
      stops once every candidate and renaming name
      is decided, and a bloom-disjoint substitution
      returns without a walk; `mentionsWalk`
      accumulates into one set and trails the bound
      set (insert binder names, remove after);
      environment reads index entries instead of
      copying them
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: YoYoAllGraphs 1,000 states
      12.93/12.03 s -> 12.21/11.81 s; SlidingPuzzles
      1,000 states 6.29/6.79 s -> 6.35/6.34 s;
      MCCRDT 2,000 states and GameOfLife 8,000 states
      unchanged within session noise. Verdicts and
      explored counts unchanged; none of the four
      reaches the 60 s cap yet, honestly recorded
      rather than claimed
- [x] Slice130Tests, 6 tests. VM full suite 1267 tests
      pass (1261 + 6); corpus 900 batch 895/900
      (99.4%) unchanged. Examples batch this session
      115/120, as in the previous sessions under load;
      the recorded 116/120 stands on the earlier
      session
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-130 pending)
- [ ] Next candidates: remaining timeout performance
      (evaluator retain/release)

## Slice 131: remaining timeout performance (2026-12-26)

- [x] Profiled the four remaining timeouts (gprofng,
      bounded runs): retain/release throughout, the
      operator table's SipHash dictionary lookup on
      every operator call (Hasher seeding/finalising
      in every profile), and GameOfLife canonicalising
      its function set through two validation walks
      (merge-safety, then fixed shape) over every grid
- [x] The operator table is an open-addressing slot
      array keyed by interned id (multiplicative
      scramble, linear probing, tombstones), so calls
      hash nothing; environment reads and writes scan
      by manual reverse index; fixed-shape validation
      is one fused walk (a fixed-shape element is
      key-faithful by construction, so merge safety
      only adds same container kind), and the
      fixed-shape order/shape walks and value mixing
      take values borrowing and index elements
      instead of copying them
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: GameOfLife 8,000 states
      1.70/1.48 s -> 1.06/1.06 s; YoYoAllGraphs 1,000
      states 13.68/12.27 s -> 12.38/12.04 s; MCCRDT
      2,000 states 9.62/9.33 s -> 9.11/9.17 s;
      SlidingPuzzles 1,000 states 6.48/6.64 s ->
      6.47/6.50 s. Verdicts and explored counts
      unchanged; none of the four reaches the 60 s
      cap yet (GameOfLife full run still exceeds
      75 s), honestly recorded rather than claimed
- [x] Slice131Tests, 5 tests. VM full suite 1272 tests
      pass (1267 + 5); corpus 900 batch 895/900
      (99.4%) unchanged. Examples batch this session
      115/120, as in the previous sessions under load;
      the recorded 116/120 stands on the earlier
      session
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-131 pending)
- [ ] Next candidates: remaining timeout performance
      (evaluator retain/release)

## Slice 132: remaining timeout performance (2026-12-26)

- [x] Profiled the four remaining timeouts (gprofng,
      bounded runs): retain/release throughout --
      GameOfLife's TypeOK scanning its 16-element
      domain per entry through copying comparisons,
      SlidingPuzzles' CHOOSE building intern-aware
      sort keys for sets of tuples, YoYoAllGraphs'
      substitution and name sets, MCCRDT's EXCEPT /
      constructor / binding traffic
- [x] Environment and operator-table binding tokens:
      a binder loop rebinds through one located
      token, an operator call installs captured and
      parameter bindings in the pass that saves the
      previous ones, and captured operators install
      their existing box (no fresh box, memoised
      value kept). LET bindings carry interned ids;
      captured-name collection is id arrays, not
      hashed name sets
- [x] Borrowing structured comparisons
      (`valuesEqual`, `areTriviallyComparable`)
      without derived equality or zip copies;
      scalar-container order decided structurally,
      so CHOOSE over sets of scalar tuples and
      function-set enumeration skip sort keys and
      canonicalisation walks; function/record sets
      enumerate by backtracking, each field domain
      evaluated once
- [x] Function-set membership with entries already
      in domain order skips the per-entry domain
      scan, only where every key compares with
      every domain element, so an incomparable
      domain still fails in TLC's order; membership
      pre-checks skip size estimates for values
      already materialised; EXCEPT's `@` id is
      interned once; constructor keys accumulate
      append/pop
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: GameOfLife 8,000 states
      1.16/1.08 s -> 0.67/0.63 s, 40,000 states
      2.17/2.09 s -> 1.04/0.96 s; SlidingPuzzles
      1,000 states 6.32/6.67 s -> 4.43/4.17 s;
      MCCRDT 2,000 states 9.06/9.04 s ->
      7.99/8.07 s; YoYoAllGraphs 1,000 states
      12.13/12.08 s -> 11.65/11.64 s. Verdicts and
      explored counts unchanged; none of the four
      reaches the 60 s cap yet, honestly recorded
      rather than claimed
- [x] Slice132Tests, 10 tests. VM full suite 1282
      tests pass (1272 + 10); corpus 900 batch
      895/900 (99.4%) unchanged, failures the same
      5 verdict-differences. Examples batch this
      session 115/120 (the four timeouts plus
      SimplifiedFastPaxos/Paxos under load), as in
      the previous sessions; the recorded 116/120
      stands on the earlier session
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-132 pending)
- [ ] Next candidates: remaining timeout performance
      (YoYoAllGraphs substitution walks)

## Slice 133: remaining timeout performance (2026-12-26)

- [x] Profile first (gprofng, YoYoAllGraphs 1,000
      states, 12.4 s): substituting inclusive 23.5%,
      mentionsWalk 12.3%, swift_retain/release about
      17% combined, name-string hashing a few percent
      more. The substitution scan and rebuild and
      the mention walk compared and hashed name
      strings at every node
- [x] Substitution by interned id end to end: the
      relevance scan, the rebuild's identifier/call
      lookup, renaming, binder shadowing, and capture
      avoidance all compare ids (binder ids from the
      precomputed boundNameIDs); captured ids convert
      back to names only when a capture actually
      happens. Assignment order semantics kept
      (identifier/call take the first assignment, a
      memberAccess base the last). The solver's hot
      callers pass ids they already carry through a
      new entry, so assignment names are not
      re-interned per successor
- [x] Mention walk by id: bound/tracked/expanding/
      used/referenced sets, the rewritten-definition
      cache key, and target-key lookup all by
      interned id; the walk prunes subtrees whose
      name bloom reads no target, tracked, or
      operator name (operator bloom cached until LET
      registration clears it). rewriteTargets walks
      by bound ids with cached variable pairs
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: YoYoAllGraphs 1,000 states
      12.50/11.80 s -> 11.84/11.67 s; SlidingPuzzles
      1,000 states 4.41/4.22 s -> 4.27/4.18 s;
      MCCRDT 2,000 states 7.89/7.96 s ->
      8.12/8.01 s (no improvement, within noise);
      GameOfLife 8,000 states 0.78/0.63 s ->
      0.71/0.76 s (noise). Verdicts and explored
      counts unchanged; none of the four reaches
      the 60 s cap yet. An intermediate build
      without the bloom pruning and id entry showed
      no YoYoAllGraphs improvement at all; the
      gains here are small and honestly recorded
- [x] Slice133Tests, 7 tests. VM full suite 1289
      tests pass on rerun (1282 + 7); the first full
      run reported 1 issue whose identity the tail
      output did not capture, and the rerun passed
      clean. Corpus 900 batch 895/900 (99.4%)
      unchanged, failures the same 5
      verdict-differences. Examples batch this
      session 115/120 (the four timeouts plus one
      under load), as in the previous sessions; the
      recorded 116/120 stands on the earlier session
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-133 pending)
- [ ] Next candidates: remaining timeout performance
      (retain/release and Expr copying now dominate;
      YoYoAllGraphs successor generation)

## Slice 134: remaining timeout performance (2026-12-26)

- [x] Profile first (gprofng, release): YoYoAllGraphs
      1,000 states 12.14 s -- swift_release 8.4%,
      swift_retain 7.8%, Expr copy witness inclusive
      5.5%, substitutingByID 15.2%, mentionsWalk
      9.4%; MCCRDT 2,000 states 8.02 s --
      retain/release about 20% combined. Copying an
      `Expr` copied its whole kind payload (the
      indirect box, strings, child arrays), and the
      rebuild walks reconstructed every node on a
      spine even when no child changed
- [x] `Expr` payload boxed once at construction: a
      copy is one retain and shares the immutable
      tree; identity decides equality for the
      unchanged tree a walk hands back, and the
      generic rebuild, substitution (binary/unary/
      conditional/call), and target rewriting keep
      the original node when every child comes back
      identical. Structural equality and hashing
      (line/column/nameID/bloom/kind) unchanged
- [x] Regression caught by the full suite and fixed:
      the boxed form's synthesized description
      collapsed every child expression to the same
      text, and the prover keys fresh abstract
      variables by the interpolated kind, so distinct
      conditional terms merged into one proof
      variable and a drain theorem no variant
      discharges was "proved"
      (`theoremWithoutVariantStaysUnproven`).
      `Expr` now carries the structural description
      the stored-property form synthesized, pinned
      by `descriptionStillDistinguishesTrees`
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: YoYoAllGraphs 1,000 states
      12.27/11.70 s -> 10.21/10.47 s;
      SlidingPuzzles 1,000 states 4.29/4.24 s ->
      3.97/3.89 s; MCCRDT 2,000 states
      8.13/8.28 s -> 7.55/7.54 s; GameOfLife 8,000
      states 0.78/0.65 s -> 0.66/0.76 s (noise).
      Verdicts and explored counts unchanged; none
      of the four reaches the 60 s cap yet
- [x] Slice134Tests, 7 tests. VM full suite 1296
      tests with 1 issue identified this time:
      `proveTemporalWithNoPropertiesIsEmpty`
      exceeded its 10 s elapsed bound under
      full-suite parallel load (675 s wall); isolated
      it passes in 2.6 s. This is the likely identity
      of slice 133's unidentified issue too. Corpus
      900 batch 895/900 (99.4%) unchanged, the same
      5 verdict-differences. Examples batch this
      session 115/120 (the four timeouts plus
      SimplifiedFastPaxos/Paxos under load), as in
      the previous sessions; the recorded 116/120
      stands on the earlier session
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-134 pending)
- [ ] Next candidates: remaining timeout performance
      (evaluate/EXCEPT traffic and successor
      generation now dominate; YoYoAllGraphs still
      about 10 ms per state)

## Slice 135: remaining timeout performance (2026-12-26)

- [x] Profile first (gprofng, release): YoYoAllGraphs
      1,000 states 10.3 s -- retain/release about 19%
      combined, mentionsWalk 12.1% inclusive,
      substitutingByID 11.7%; MCCRDT 2,000 states
      7.9 s -- retain/release about 23%,
      scalarKeyIndex 4.5% exclusive copying every
      entry key it scanned past. A predicate solver
      is built per successor, so its per-solver
      mention cache recomputed every definition's
      target mentions in every state, and LET
      registration cleared it outright
- [x] Mention cache shared on the operator table:
      entries and rewritten bodies keyed by
      definition box, variables fingerprint, primed
      mode, and a 128-bit table fingerprint (bound
      names and boxes), so LET registration changes
      the fingerprint instead of clearing, and solver
      LET boxes are cached by binding identity so the
      fingerprint is stable across successors. The
      walk hoists its variable/target tables once per
      solve (the cache lock was taken twice per
      identifier node) and reads definitions through
      their box (parameter count decided once)
      instead of copying the operator out. Scalar
      key search reads entry keys borrowed
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: YoYoAllGraphs 1,000 states
      10.22/10.01 s -> 10.23/10.06 s (no improvement);
      MCCRDT 2,000 states 7.37/7.66 s ->
      7.39/7.49 s; SlidingPuzzles 1,000 states
      4.02/3.87 s -> 3.94/3.77 s; GameOfLife 8,000
      states within noise. Verdicts and explored
      counts unchanged; none of the four reaches
      the 60 s cap yet. The first cut keyed entries
      by the variables array and hashed every name
      string per lookup, eating the gain; the
      fingerprint key above is the measured form,
      and the remaining cost is evaluation itself
      (evaluate 86% inclusive on YoYoAllGraphs)
- [x] Slice135Tests, 5 tests. VM full suite 1301
      tests pass (1296 + 5). Corpus 900 batch
      895/900 (99.4%) unchanged, the same 5
      verdict-differences. Examples batch this
      session 115/120 (the four timeouts plus one
      under load), as in the previous sessions; the
      recorded 116/120 stands on the earlier session
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-135 pending)
- [ ] Next candidates: remaining timeout performance
      (evaluation and successor generation now
      dominate; YoYoAllGraphs still about 10 ms
      per state)

## Slice 136: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): YoYoAllGraphs
      3,000 states -- retain/release about 23%
      combined, substitutingByID 14.5% inclusive,
      mentionsWalk 8.3%, Hasher about 10%;
      SlidingPuzzles -- memoisationRelevantNames
      7.3% inclusive from LET cache eligibility
      recomputed at every LET evaluation;
      GameOfLife successor generation (max-states
      above the 65,536 initial states) --
      binderCombinations 19.9% inclusive through
      Sum's CHOOSE, evaluate 94.6%
- [x] State-dependent operator memoisation:
      a parameterised pure operator (no impure names,
      primes, temporal forms, operator parameters,
      or captures, checked transitively through
      definitions, LET operators, and operator
      arguments supplied inside the body) memoises by
      argument values plus the environment values of
      every free name its body transitively reads,
      keyed by a 128-bit fingerprint with the same
      documented collision risk as the state
      fingerprint store. The plan records the
      definition box each read name resolved to; a
      table resolving one differently (a LET shadow)
      skips the cache. The cache clears whole at
      16,384 entries; hits are temporal. Relevant-name
      expansion now goes through operator parameters
      too, so a callee reading state beside its
      operator argument is keyed on that read
- [x] Solver expansion caches on the shared mentions
      cache, keyed by expression identity (retaining
      the keyed trees) plus bound set, variables
      fingerprint, primed mode, and table
      fingerprint: target rewriting of the whole
      predicate, LET folding in `expand`, and
      argument substitution into a definition body.
      LET first-value eligibility caches the same
      way instead of walking relevant and rebound
      names at every LET evaluation
- [x] Same-session interleaved A/B, release, bounded
      runs, two pairs: YoYoAllGraphs 1,000 states
      3.56/3.44 s -> 2.44/2.40 s (about -31%);
      MCCRDT 2,000 states 3.12/3.28 s ->
      3.09/3.02 s; SlidingPuzzles 1,000 states
      1.40/1.32 s -> 1.33/1.26 s; GameOfLife N=3
      full (512 states) 0.84/0.85 s -> 0.87/0.82 s
      (no improvement: `score(p)` runs once per cell
      per state, so the memo has no second call to
      serve). Verdicts and explored counts unchanged.
      This session's load is far below the slice
      127-135 sessions (YoYoAllGraphs bounded was
      10-12 s then), so absolute times are not
      comparable across sessions; the A/B pairs are
- [x] Slice136Tests, 7 tests. VM full suite 1308
      tests pass (1301 + 7). Corpus 900 batch
      895/900 (99.4%) unchanged, the same 5
      verdict-differences. Examples batch this
      session 117/120: SlidingPuzzles is inside the
      60 s cap this session both before (36.2 s) and
      after (32.8 s) the slice, so the fourth
      recorded timeout is a load effect, not a slice
      gain; MCCRDT, GameOfLife, and YoYoAllGraphs
      still time out
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-136 pending)
- [ ] Next candidates: remaining timeout performance
      (GameOfLife's Sum/CHOOSE binder combinations,
      MCCRDT's EXCEPT evaluation, YoYoAllGraphs
      evaluation itself)

## Slice 137: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): GameOfLife
      N=3 full (512 states) -- binderCombinations
      22.0% inclusive through Sum's CHOOSE,
      retain/release about 38% combined; MCCRDT
      2,000 states -- retain/release about 31%
      combined, scalarKeyIndex 3.5% exclusive,
      validateComparableElements 3.5% inclusive
- [x] A plain-binder CHOOSE iterates its domain
      directly instead of materialising one binding
      array per candidate before the first witness
      test (Sum's `CHOOSE x \in S : TRUE` per
      neighbour point per cell per state), keeping
      domain evaluation, normalisation failure,
      CHOOSE order, and the enumeration cap.
      Removing one scalar tuple from a canonical
      scalar-tuple set (`S \ {x}` in the same
      recursion) is decided in place, returning the
      set itself when the tuple is absent, instead
      of equality canonicalisation, per-element
      membership, and re-canonicalisation
- [x] Scalar key search (EXCEPT and function
      application) is one loop per probe kind
      instead of a nested probe/entry switch through
      a throwing closure per entry, keeping the
      linear-search failure order and the unhandled
      structured-entry fallback. One-kind scalar
      domains (MCCRDT's Node) and scalar-tuple
      domains (GameOfLife's positions) validate
      without the generic comparability walk or the
      validated-elements cache hash; a typed
      model-value type change still falls through
      to the generic failure
- [x] LET and lazy-constructor capture name ids
      cache by expression identity on the shared
      mentions cache (retaining the keyed tree;
      only names, never captured values), instead
      of walking the binding body at every
      evaluation. Scalar-tuple and scalar-container
      order walks no longer collect their two sides
      into an array of arrays per comparison
- [x] Same-session interleaved A/B, release,
      bounded runs, two pairs: GameOfLife N=3 full
      (512 states) 1.00/0.81 s -> 0.66/0.58 s
      (about -30%); MCCRDT 2,000 states
      3.30/3.40 s -> 3.04/3.09 s (about -9%);
      YoYoAllGraphs 1,000 states 2.33/2.27 s ->
      2.22/2.24 s. Verdicts and explored counts
      unchanged; MCCRDT, GameOfLife, and
      YoYoAllGraphs still exceed the 60 s cap
- [x] Slice137Tests, 7 tests. VM full suite 1315
      tests pass (1308 + 7). Corpus 900 batch
      895/900 (99.4%) unchanged, the same 5
      verdict-differences. Examples batch this
      session 117/120, as in slice 136's session:
      SlidingPuzzles inside the cap is the same
      load effect, not a slice gain, and the
      recorded 116/120 stands
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-137 pending)
- [ ] Next candidates: remaining timeout performance
      (retain/release and evaluation itself now
      dominate all three remaining timeouts)

## Slice 138: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): YoYoAllGraphs
      3,000 states -- retain/release about 21%
      combined, mentionsWalk 9.6% inclusive with
      mentionsTargets 25.0% inclusive re-asked for
      the same conjuncts at every successor, Hasher
      about 10%; MCCRDT 4,000 states --
      retain/release about 34% combined,
      evaluateExceptAndControl 67.3% inclusive,
      Environment reads 9.8% inclusive; GameOfLife
      N=3 full -- retain/release about 33% combined.
      Every evaluator switch copied the `Expr` kind
      payload out of its box, and the operator
      table fingerprint rescanned every slot at
      every solve
- [x] Whole-expression target mentions cache by
      expression identity on the shared mentions
      cache (top-level asks only; the answer is a
      pure function of the expression, bound set,
      variables, primed mode, and operator table,
      which is the existing `ExpansionKey`, and
      entries retain the keyed expression). The
      operator table fingerprint is maintained
      incrementally: each binding XORs its entry
      mix in on install and out on removal or
      replacement, so it depends only on the
      bindings, not insertion order, slot layout,
      or growth, and trail restore returns to the
      saved value. `Expr.kind` is a borrowed
      (`_read`) access yielding the box's stored
      kind, so a switch matches in place instead of
      copying child expressions, strings, and
      arrays per node. A solver resolves its
      variables fingerprint and mention tables once,
      not once per solve
- [x] Same-session interleaved A/B, release,
      bounded runs, two pairs: YoYoAllGraphs 1,000
      states 2.58/2.30 s -> 1.96/1.91 s (about
      -21%); GameOfLife N=3 full (512 states)
      0.66/0.76 s -> 0.57/0.58 s; MCCRDT 2,000
      states 3.18/3.01 s -> 3.03/3.13 s (within
      noise, recorded honestly). Verdicts and
      explored counts unchanged; MCCRDT,
      GameOfLife, and YoYoAllGraphs still exceed
      the 60 s cap
- [x] Slice138Tests, 7 tests. VM full suite 1322
      tests pass (1315 + 7). Corpus 900 batch
      895/900 (99.4%) unchanged, the same 5
      verdict-differences. Examples batch this
      session 117/120, as in slices 136-137:
      SlidingPuzzles inside the cap is the same
      load effect, not a slice gain, and the
      recorded 116/120 stands; the three timeouts
      are MCCRDT, GameOfLife, and YoYoAllGraphs.
      Site generation succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-138 pending)
- [ ] Next candidates: remaining timeout performance
      (retain/release and evaluation itself still
      dominate all three remaining timeouts;
      MCCRDT's EXCEPT evaluation and Environment
      reads are its largest named costs)

## Slice 139: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- retain/release about 30%
      combined, evaluateExceptAndControl 67.6%
      inclusive, Environment reads 8.5% inclusive.
      The call path also re-interned every
      identifier argument's name (lock plus string
      hash) and copied the whole operator to ask
      whether its definition is a function
      constructor, took the memoisation lock twice
      per call, and regrew both binding arrays per
      call; an indexed identifier copied the whole
      bound function out of the environment per
      lookup; a multi-update EXCEPT copy-on-wrote
      the entry array per update
- [x] The operator box decides
      isFunctionConstructorDefinition once, and the
      lazy-constructor argument check asks the box
      by the argument's interned id, reading the
      definition only when it is a constructor.
      Both memoisation eligibility answers come
      under one lock acquisition; binding arrays
      are sized once. An indexed plain identifier
      applies borrowed in place (entry index
      revalidated after the key evaluates, deferred
      errors rethrow before the key, the lazy
      marker still applies its constructor), and
      Environment scans read ids through the buffer
      pointer. EXCEPT consumes its base, so a
      multi-update result's entry buffer is uniquely
      referenced and later updates mutate in place;
      a no-op leaf (same buffer or equal scalar)
      keeps the original buffer instead of
      copy-on-writing identical entries
- [x] Same-session interleaved A/B, release,
      bounded runs, two pairs: MCCRDT 6,000 states
      11.18/11.26 s -> 10.28/10.43 s (about -8%);
      YoYoAllGraphs 3,000 states 4.57/4.57 s ->
      4.59/4.59 s (flat, recorded honestly);
      GameOfLife 8,000 states within noise.
      Verdicts and explored counts unchanged;
      MCCRDT, GameOfLife, and YoYoAllGraphs still
      exceed the 60 s cap
- [x] Slice139Tests, 7 tests. VM full suite 1329
      tests pass (1322 + 7). Corpus 900 batch
      895/900 (99.4%) unchanged, the same 5
      verdict-differences. Examples batch this
      session 117/120, as in slices 136-138:
      SlidingPuzzles inside the cap is the same
      load effect, not a slice gain, and the
      recorded 116/120 stands; the three timeouts
      are MCCRDT, GameOfLife, and YoYoAllGraphs.
      Site generation succeeds (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-139 pending)
- [ ] Next candidates: remaining timeout performance
      (retain/release and evaluation itself still
      dominate all three remaining timeouts)

## Slice 140: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): YoYoAllGraphs
      3,000 states -- collectDomains 30.7% inclusive,
      retain/release about 28% combined, Hasher about
      5%; MCCRDT 6,000 states -- EXCEPT evaluation
      64.1% inclusive, retain/release about 28%
      combined. collectDomains rebuilt a substituted
      tree per conjunct and re-walked its target
      mentions (a fresh tree misses the mentions
      cache), evaluated a singleton equality's
      right-hand side twice, and deduplication hashed
      the single common assignment per conjunct
- [x] Substituting singletons into a target-free
      expression is the identity, decided through the
      original tree's cached mentions; a singleton
      equality records the value already evaluated
      for that conjunct instead of evaluating again;
      deduplication returns a lone assignment as-is
      and only sorts extras when a name outside the
      variables is present; interval-domain direct
      index (application and EXCEPT) reads earlier
      keys borrowed by index instead of copying each
      scanned entry through a slice closure
- [x] Same-session interleaved A/B, release,
      bounded runs, two pairs: YoYoAllGraphs 3,000
      states 4.74/4.43 s -> 3.78/3.57 s (about -20%);
      MCCRDT 6,000 states flat (10.38/10.33 s ->
      10.28/10.37 s, recorded honestly); GameOfLife
      8,000 states 0.41/0.45 s -> 0.38/0.35 s.
      Verdicts and explored counts unchanged.
      YoYoAllGraphs full run, same session: before
      binary over 75 s, after 55.8 s exhausted
      (26,731 states), so it is inside the 60 s cap
      as a slice gain, not a load effect
- [x] Slice140Tests, 7 tests. VM full suite 1336
      tests pass (1329 + 7). Corpus 900 batch
      895/900 (99.4%) unchanged, the same 5
      verdict-differences. Examples batch this
      session 118/120: YoYoAllGraphs inside the cap
      is the slice gain above, SlidingPuzzles inside
      the cap remains the load effect of slices
      136-139, so the recorded count rises to
      117/120; MCCRDT and GameOfLife still time out
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-140 pending)
- [ ] Next candidates: remaining timeout performance
      (MCCRDT's EXCEPT evaluation and GameOfLife's
      successor generation; retain/release still
      dominates both)

## Slice 141: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- retain/release about 28%
      combined, EXCEPT evaluation 66.1% inclusive;
      GameOfLife full run -- retain/release about
      32% combined, capturedBindings 8.7%
      inclusive. GameOfLife's recursive
      Sum(sc, points) re-captured the lazy
      function-constructor argument at every
      recursion level: a fresh operator box and
      sorted capture arrays per level, and the
      constructor's free names re-resolved in the
      passing scope, so a shadowing binding there
      changed its value (a semantics bug the new
      test caught red: x = 99 instead of 7)
- [x] A lazy-constructor argument box is marked
      at creation and passed onward as-is, keeping
      the captures from where the constructor was
      written; a LET binding's box is not marked,
      since its captures leave the LET names
      dynamic and passing it still captures them
      at the passing scope. Captured bindings
      install directly without tuple maps, capture
      collection builds no concatenated/filtered
      arrays and sorts in place, and environment
      and operator installs save and install in
      one scan each
- [x] Same-session interleaved A/B, release, two
      pairs: GameOfLife full (65,536 states)
      123.90/128.07 s -> 108.45/109.21 s (about
      -13%, both pairs, under load); MCCRDT 6,000
      states flat (10.60/11.00 s -> 10.72/10.40 s,
      recorded honestly). Verdicts and explored
      counts unchanged; MCCRDT and GameOfLife
      still exceed the 60 s cap
- [x] Slice141Tests, 4 tests. VM full suite 1340
      tests pass (1336 + 4). Corpus 900 batch
      895/900 (99.4%) unchanged, the same 5
      verdict-differences. Examples batch this
      session 118/120, as in slice 140:
      SlidingPuzzles inside the cap remains the
      load effect of slices 136-139, so the
      recorded count stays 117/120; MCCRDT and
      GameOfLife still time out
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-141 pending)
- [ ] Next candidates: remaining timeout performance
      (MCCRDT's EXCEPT evaluation and GameOfLife's
      successor generation; retain/release still
      dominates both)

## Slice 142: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- retain/release about 31%
      combined, EXCEPT evaluation 67% inclusive;
      GameOfLife full run -- retain/release about
      31% combined, function application 92%
      inclusive. Every neighbour point
      re-evaluated the closed-constant set
      expressions in `score` (the neighbour-offset
      product, `{2, 3}`), materialised each range
      of the constructor's product domain to test
      membership, and looked `grid[<<x, y>>]` up
      by a generic comparability-plus-equality
      walk per entry
- [x] A closed-constant set construction
      (set literal/builder, function/record set,
      product/range/union/intersect/set-minus,
      DOMAIN/SUBSET/UNION) memoises its value on
      the expression node: eligibility is the
      closed-constant check the operator memo
      uses, and a hit requires every relevant
      name to still resolve to the same
      definition box and read clean in the
      environment, so a shadowing binder or LET
      never reads the cached value. Domain-sized
      values are not retained. The candidate flag
      is decided at node construction and the
      cache lock is shared: asking the kind per
      evaluation and a lock object per node each
      regressed MCCRDT about 7% before being
      removed. Scalar-tuple dictionary keys
      search by one structural order walk per
      entry (generic fallback per non-tuple entry
      keeps TLC's linear failure order), in both
      function application and EXCEPT. Range
      membership decides from its bounds, with
      the empty-range and incomparable-probe
      failure shapes of the materialised search.
      Operator bindings reserve capacity only
      when captures exist
- [x] Same-session interleaved A/B, release, two
      pairs: GameOfLife full (65,536 states)
      128.78/131.29 s -> 127.38/128.79 s (about
      -1.5%, under load); MCCRDT 6,000 states
      flat (13.22/12.78 s -> 13.11/12.97 s,
      recorded honestly). Verdicts and explored
      counts unchanged; MCCRDT and GameOfLife
      still exceed the 60 s cap
- [x] Slice142Tests, 7 tests. VM full suite 1347
      tests pass (1340 + 7). Corpus 900 batch
      895/900 (99.4%) unchanged, the same 5
      verdict-differences. Examples batch this
      session 117/120 (MCCRDT, GameOfLife, and
      SlidingPuzzles under load timeout; the
      recorded count stays 117/120). Website
      builds (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-142 pending)
- [ ] Next candidates: remaining timeout performance
      (MCCRDT's EXCEPT evaluation and GameOfLife's
      successor generation; retain/release still
      dominates both)

## Slice 143: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      3,000 states -- EXCEPT evaluation 63%
      inclusive, retain/release about 14%
      combined; GameOfLife full run -- function
      application 89% inclusive, retain/release
      about 14% combined. Two memoisation paths
      cost more than they saved: `score(p)` runs
      once per cell per state (the boolean chain
      short-circuits; the slice-136 comment
      claiming twice was wrong), so its state
      memo fingerprinted the whole grid per call
      and never hit, and MCCRDT's LET
      `Max(a, b)` is a single IF, cheaper than
      the call memo's locks and argument hashing.
      The call path also built binding tuple
      arrays per call, boolean chains an operand
      array per evaluation, single-binder
      builders / constructors / quantifiers a
      domains array plus a recursion closure per
      element, and a lazy constructor application
      (`sc[point]`) a synthetic index/literal
      expression plus capture tuple maps per
      neighbour point
- [x] Memoisation is adaptive: a box whose call
      or state cache misses 512 times with no hit
      disables that cache for good (a hit resets
      the run, so the temporal second-call
      pattern never accumulates one), and a
      straight-line cheap body (no call, binder,
      constructor, or index, at most 16 nodes)
      never call-memoises. Correctness never
      depends on either cache. A call with no
      captures, no operator parameters, and no
      lazy-constructor argument installs its
      parameters through tokens directly, the
      lazy shapes decided before any argument
      evaluates so the fallback never
      re-evaluates a side effect; the memoised
      tail is shared with the general path.
      OperatorBox caches its call-path fields
      (expression, return type, parameter ids
      and types, has-captures) instead of
      copying the operator struct per read.
      Boolean chains of at most 64 operands
      evaluate by left-spine recursion with the
      same order and short-circuit (longer
      chains keep the array form). Single-binder
      set builders, function constructors, and
      quantifiers iterate their domain directly,
      sharing the general path's domain
      evaluation and failure shapes. A lazy
      constructor definition applies through a
      shared helper with captures installed
      as-is, building no synthetic expression
- [x] Same-session interleaved A/B (release):
      MCCRDT 6,000 states 13.47/13.10 s ->
      12.60/12.25 s (about -7%, two pairs);
      GameOfLife full (65,536 states) 127.55 s
      -> 119.76 s (about -6%, one pair; an
      earlier pair before the lazy-application
      work was flat at 128.77/128.73 s, recorded
      honestly). Verdicts and explored counts
      unchanged; MCCRDT and GameOfLife still
      exceed the 60 s cap
- [x] Slice143Tests, 8 tests. VM full suite 1355
      tests pass (1347 + 8). Corpus 900 batch
      895/900 (99.4%) unchanged, the same 5
      verdict-differences. Examples batch this
      session 117/120, matching the recorded
      count; MCCRDT and GameOfLife still time
      out. Website builds (9 pages + llms.txt)
- [ ] macOS verification of this slice (next build-Mac
      permission; slices 92-143 pending)
- [ ] Next candidates: remaining timeout performance
      (MCCRDT's EXCEPT evaluation and GameOfLife's
      successor generation; retain/release still
      dominates both)

## Slice 144: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- EXCEPT evaluation 65%
      inclusive, retain/release about 31%
      combined; GameOfLife full run (65,536
      states) -- function application 89%
      inclusive, retain/release about 32%
      combined, the AnalyzedOperator copy
      witness among the retain callers, and the
      structural order walks re-walking tuple
      leaves per neighbour point. The order
      walks copied both operands' arrays out of
      the borrowed values (`copy right` per
      recursion level), scalarTupleOrder
      validated every leaf before comparing,
      chooseOrdered traversed the domain twice
      (adjacent order, then an `allSatisfy`
      scalar-container walk that copied each
      element), the general call path and lazy
      application read captures and parameters
      through `box.value` (copying the whole
      operator struct per read), and LET
      evaluation mapped its binding ids three
      times
- [x] The order walks (scalarTupleOrder,
      scalarContainerOrder, fixedSortKeyOrder,
      sameValueBuffer) nest cases over the
      borrowed operands with one fused walk;
      the nil shapes are unchanged (a
      non-scalar leaf past a decided prefix is
      still nil). `isScalarTuple` replaces the
      `scalarTupleOrder(x, x)` tests, set and
      dictionary-entry sorts sort indices
      instead of copying elements into the
      comparator, and chooseOrdered decides
      scalar-container and adjacent order in
      one borrowed index pass. OperatorBox
      caches parameters, captured bindings, and
      cacheFirstValue beside the slice-143
      fields, and the call, lazy-application,
      and identifier paths read the cache.
      LET evaluation builds its binding-id
      list once
- [x] Same-session interleaved A/B (release):
      load variance dominated the long runs
      and is recorded as such. GameOfLife full
      before-first pairs 99.07 -> 101.91 s and
      100.44 -> 102.20 s, but the reversed
      pair 93.34 s (after) vs 100.04 s
      (before); GameOfLife N=3 (512 states,
      10 runs per side, three rounds)
      4.68/4.74/4.57 s -> 4.34/4.39/4.52 s
      (about -5%). MCCRDT 6,000 states flat
      in one session (10.27/10.23 ->
      10.26/10.91 s), faster in the next
      (11.35/10.55 -> 10.25/10.04 s).
      Verdicts and explored counts unchanged;
      MCCRDT and GameOfLife still exceed the
      60 s cap
- [x] Slice144Tests, 7 tests. VM full suite
      1362 tests pass (1355 + 7). Corpus 900
      batch 895/900 (99.4%) unchanged, the
      same 5 verdict-differences. Examples
      batch this session 118/120
      (SlidingPuzzles inside the cap, the load
      effect of slices 140-141, so the
      recorded count stays 117/120); MCCRDT
      and GameOfLife still time out. Website
      builds (9 pages + llms.txt)
- [ ] macOS verification of this slice (next
      build-Mac permission; slices 92-144
      pending)
- [ ] Next candidates: remaining timeout
      performance (MCCRDT's EXCEPT evaluation
      and GameOfLife's successor generation;
      retain/release still dominates both)

## Slice 145: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- EXCEPT evaluation 66%
      inclusive, retain/release about 31%
      combined; GameOfLife full run (65,536
      states, 97 s under profile) --
      retain/release about 33% combined, with
      LET evaluation, operator-box allocation,
      and environment / operator-table
      installs among the retain callers. Every
      `score(p)` built fresh operator boxes
      for its LET bindings, so a parameterless
      binding's memoised value died with the
      scope (`nbrs` rebuilt per cell per
      state), and every MCCRDT Gossip attempt
      rebuilt the LET `Max` box, each box
      allocating its own lock object
- [x] A capture-free LET binding's box is kept
      on the LET node and reused across
      evaluations when the captured operator
      boxes and the sibling boxes it mentions
      are the very same boxes, retained in the
      entry (identity alone is an ABA hazard:
      a sibling box freed after its scope can
      be reallocated at the same address for a
      different capture, which the full suite
      caught as a stale reuse before the
      boxes were retained). A binding
      capturing environment values is not
      reused -- hashing/comparing the captures
      per evaluation (GameOfLife's `points`,
      keyed on the cell) measured
      flat-to-slower than rebuilding. A
      self-mention or a later sibling never
      reuses. LET markers/boxes install
      through tokens and the saving replace
      instead of snapshot arrays and restore
      scans; the operator box's memoisation
      lock is inline; empty operator-parameter
      and parameter fields allocate nothing
- [x] Same-session interleaved A/B (release),
      load variance recorded honestly:
      MCCRDT 6,000 states faster after in most
      pairs across three sessions
      (10.33/10.08 -> 9.76/9.38 s;
      11.12/10.30 -> 9.66/9.62 s; final
      session mixed 10.44/10.15 ->
      9.86/10.63 s); GameOfLife flat (full
      94.53 -> 94.73 s one pair; N=3 x10
      three rounds within noise both ways).
      Verdicts and explored counts unchanged;
      MCCRDT and GameOfLife still exceed the
      60 s cap
- [x] Slice145Tests, 6 tests. VM full suite
      1368 tests pass (1362 + 6). Corpus 900
      batch 895/900 (99.4%) unchanged, the
      same 5 verdict-differences. Examples
      batch this session 118/120
      (SlidingPuzzles inside the cap remains
      the load effect, so the recorded count
      stays 117/120); MCCRDT and GameOfLife
      still time out. Website builds (9 pages
      + llms.txt)
- [ ] macOS verification of this slice (next
      build-Mac permission; slices 92-145
      pending)
- [ ] Next candidates: remaining timeout
      performance (MCCRDT's EXCEPT evaluation
      and GameOfLife's successor generation;
      retain/release still dominates both)

## Slice 146: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states in 10.8 s -- retain/release
      about 27% combined plus the deinit slow
      path, EXCEPT evaluation 64% inclusive,
      scalar-key search 5%; GameOfLife N=3
      repeated -- retain/release about 35%
      combined, the CHOOSE-order walks
      (isScalarContainer, scalarContainerOrder,
      scalarTupleOrder) re-walking tuple leaves
      per neighbour point, operator-table
      replace/box and the shared cache locks
      among the callers
- [x] An already-ordered scalar-tuple set's
      CHOOSE order is decided by the one fused
      tuple walk (which validates every leaf)
      instead of a scalar-container walk plus
      an order walk; one element is its own
      order; strings / payload-free
      enumerations / model values order by
      decorated intern rank instead of built
      padded sort-key strings (ranks taken in
      element order, so first-use assignment
      is unchanged). A body's collected
      call/identifier names cache on the
      expression node instead of a locked
      dictionary keyed by node identity.
      Operator-table slot reads go through the
      buffer pointer, and the fingerprint /
      LET-box hashes mix the box address
      directly instead of
      `ObjectIdentifier.hashValue`. The
      fingerprint test caught a latent defect:
      the entry mix crossed two independent
      lanes after finalising, so the XOR over
      bindings was unchanged when two names
      swapped boxes; the box lane is now
      seeded with the id lane
- [x] Same-session interleaved A/B (release),
      load variance recorded honestly (load
      average above 2 during the session):
      GameOfLife N=3 x10 faster after in two
      pairs (4.23 -> 4.10 s; 4.44 -> 4.05 s)
      and flat in a reversed pair
      (4.30 vs 4.32 s); MCCRDT 6,000 states
      flat (9.84 -> 10.40 s; 9.36 -> 9.34 s;
      reversed 9.61 vs 9.56 s). Verdicts and
      explored counts unchanged; MCCRDT and
      GameOfLife still exceed the 60 s cap
- [x] Slice146Tests, 6 tests. VM full suite
      1374 tests pass (1368 + 6). Corpus 900
      batch 895/900 (99.4%) unchanged, the
      same 5 verdict-differences. Examples
      batch this session 118/120
      (SlidingPuzzles inside the cap remains
      the load effect, so the recorded count
      stays 117/120); MCCRDT and GameOfLife
      still time out. Website builds (9 pages
      + llms.txt)
- [ ] macOS verification of this slice (next
      build-Mac permission; slices 92-146
      pending)
- [ ] Next candidates: remaining timeout
      performance (MCCRDT's EXCEPT evaluation
      and GameOfLife's successor generation;
      retain/release still dominates both)

## Slice 147: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- retain/release about 28%
      combined, EXCEPT evaluation 64% inclusive,
      scalar-key search about 3%; GameOfLife N=3
      repeated -- retain/release about 33%
      combined plus the deinit slow path, the
      operator-table replace/box and the shared
      cache locks among the callers. The direct
      operator-call path built an argument-value
      array, a binding-token array, and a
      memo-eligibility lock round trip per call
      (score(p), Max(a, b), Min(...)), EXCEPT
      copied its update at every path level, and
      an untyped model-value probe asked whether
      every scanned entry key was typed
- [x] One- and two-parameter direct calls keep
      argument values and binding tokens in
      locals (install order, deferred-error
      shape, and restore unchanged); a box whose
      memoisation caches are both known disabled
      answers eligibility from an atomic flag
      without the lock (a plain Bool on WASI,
      where there is one thread; the flag is a
      hint, a stale false takes the locked
      path); EXCEPT updates are read by index
      and borrowed through the path recursion;
      an untyped model-value probe searches by
      name comparison alone, since nothing it
      scans can fail
- [x] Same-session interleaved A/B (release),
      load variance recorded honestly: MCCRDT
      6,000 states faster after in every pair
      (9.60/9.63/9.51 -> 9.02/9.16/9.05 s, about
      -5%); GameOfLife N=3 x10 flat across four
      pairs (before 4.16/4.10/4.10/4.21 s, after
      4.25/4.22/4.18/4.17 s). Verdicts and
      explored counts unchanged; MCCRDT and
      GameOfLife still exceed the 60 s cap
- [x] Slice147Tests, 5 tests. VM full suite
      1379 tests pass (1374 + 5). Corpus 900
      batch 895/900 (99.4%) unchanged, the
      same 5 verdict-differences. Examples
      batch this session 118/120
      (SlidingPuzzles inside the cap remains
      the load effect, so the recorded count
      stays 117/120); MCCRDT and GameOfLife
      still time out. Website builds (9 pages
      + llms.txt)
- [ ] macOS verification of this slice (next
      build-Mac permission; slices 92-147
      pending)
- [ ] Next candidates: remaining timeout
      performance (MCCRDT's EXCEPT evaluation
      and GameOfLife's successor generation;
      retain/release still dominates both)

## Slice 148: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- retain/release about 26%
      combined plus the deinit slow path,
      EXCEPT evaluation 68% inclusive;
      GameOfLife N=3 repeated -- retain/release
      about 36% combined plus the deinit slow
      path, the scalar-tuple order walks, the
      shared cache locks (closed-constant
      candidates, LET eligibility, operator
      cached values), and the operator-table
      box/replace paths among the callers. The
      direct-call lazy-argument check copied a
      plain identifier's environment value and
      retained two box lookups per identifier
      argument (`score(p)` per cell), and
      `grid[<<x, y>>]` paid the scalar-tuple
      order walk per entry
- [x] Int-pair tuple keys scan by equality
      alone (a non-pair entry keeps the general
      per-entry decision, so TLC's linear
      failure order is unchanged), canonical /
      CHOOSE order of int-pair sets reads each
      element's leaves once, closed-constant
      candidates answer from lock-free hints
      (a stored ineligible plan, and a ready
      value whose plan has no relevant names;
      plain Bools on WASI), an operator box
      that never cached a value answers
      `cachedValue()` without its lock, the
      operator-table slot carries the box's
      packed shape so the direct-call check
      retains no box and reads a plain
      identifier's value only where a
      lazy-constructor argument is possible,
      the LET-eligibility key drops the
      parameter lists the guard already
      decided empty, and the typed-model-value
      test reads its second byte by index
- [x] Same-session interleaved A/B (release),
      load variance recorded honestly:
      GameOfLife N=3 x10 faster after in most
      pairs across two sessions
      (4.14/4.26/4.16 -> 3.98/4.00/3.94 s;
      4.18/4.08/4.16 -> 3.97/3.98/4.21 s, the
      last pair a load spike); MCCRDT 6,000
      states flat (9.18/9.11/9.02 ->
      10.01/9.02/9.03 s, the first after-run a
      load spike). Verdicts and explored
      counts unchanged; MCCRDT and GameOfLife
      still exceed the 60 s cap
- [x] Slice148Tests, 5 tests. VM full suite
      1384 tests pass (1379 + 5). Corpus 900
      batch 895/900 (99.4%) unchanged, the
      same 5 verdict-differences. Examples
      batch this session 118/120
      (SlidingPuzzles inside the cap remains
      the load effect, so the recorded count
      stays 117/120); MCCRDT and GameOfLife
      still time out. Website builds (9 pages
      + llms.txt)
- [ ] macOS verification of this slice (next
      build-Mac permission; slices 92-148
      pending)
- [ ] Next candidates: remaining timeout
      performance (MCCRDT's EXCEPT evaluation
      and GameOfLife's successor generation;
      retain/release still dominates both)

## Slice 149: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- EXCEPT evaluation 63%
      inclusive, retain/release about 25%
      combined plus the deinit slow path,
      scalar-key search about 5%, the
      environment index scan and the
      typed-model-value tests among the
      callers; GameOfLife N=3 repeated --
      retain/release about 34% combined plus
      the deinit slow path, with
      canonicalisation, CHOOSE ordering, and
      comparability validation walking the
      same neighbour-point tuples per cell
      per state. The comparison walks
      (`areTriviallyComparable`, `valuesEqual`)
      matched the borrowed right value with
      if-case, which consumes it, so a copy
      retained the right buffer per candidate;
      binder domains asked Nat/Int/STRING by
      string comparison and copied the bound
      value out only to test it for nil; typed
      model values compared by first grapheme;
      a binder shadowing a constructor
      operator at a nested index read the
      operator's body instead of the bound
      function
- [x] The comparison walks switch the borrowed
      right value instead of if-case matching a
      copy, as do the identifier-binding
      classification and the interval/sequence
      index probes; binder domains (and the
      other infinite-set sites) decide an
      unbound Nat/Int/STRING by interned id
      and an environment index probe that
      copies no value; typed model values
      compare by type byte, the model-value
      comparison splits only after an
      underscore byte test, and an EXCEPT
      model-value probe skips the typed test
      entirely; a canonical int-pair domain
      decides CHOOSE validation and order in
      one fused pass, and removing one int
      pair from such a set verifies order and
      finds the pair in the same pass; a
      nested index applies a constructor
      operator lazily only where no plain or
      deferred binding shadows it (the slot
      shape decides first, so a plain state
      function pays no environment scan), and
      the lazy-application path no longer
      rescans the environment for a bound
      value the earlier classification already
      decided
- [x] Same-session interleaved A/B (release),
      load variance recorded honestly: MCCRDT
      6,000 states faster after in every pair
      (10.31/9.04/8.94 -> 9.18/8.86/8.67 s, the
      first before-run a load spike, about
      -2-3% on the rest); GameOfLife N=3 x10
      faster after in every pair
      (3.92/4.00/3.93 -> 3.90/3.83/3.90 s).
      An intermediate build measured MCCRDT
      about 1.5% slower, which the slot-shape
      probe order and the EXCEPT typed-test
      skip then reversed. Verdicts and
      explored counts unchanged; MCCRDT and
      GameOfLife still exceed the 60 s cap
- [x] Slice149Tests, 8 tests. VM full suite
      1392 tests pass (1384 + 8). Corpus 900
      batch 895/900 (99.4%) unchanged, the
      same 5 verdict-differences. Examples
      batch this session 118/120
      (SlidingPuzzles inside the cap remains
      the load effect, so the recorded count
      stays 117/120); MCCRDT and GameOfLife
      still time out. Website builds (9 pages
      + llms.txt)
- [ ] macOS verification of this slice (next
      build-Mac permission; slices 92-149
      pending)
- [ ] Next candidates: remaining timeout
      performance (MCCRDT's EXCEPT evaluation
      and GameOfLife's successor generation;
      retain/release still dominates both)

## Slice 150: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- retain/release about 20%
      combined plus the deinit slow path, with
      `evaluateExceptAndControl` the caller of
      about 43% of the retain time and 40% of
      the release time; GameOfLife N=3 repeated
      -- retain/release about 34% combined,
      spread over the same evaluation paths.
      The nested index `counter[n][o]`
      evaluated the inner index generically,
      copying the inner function value out
      (retaining its entry buffer) only to apply
      the outer key and release it, and every
      identifier read if-case matched the bound
      value, copying a bound model value's name
- [x] A plain bound function at a nested index
      decides the inner entry index in the
      borrowed bound value (`tlaApplyIndex`,
      extracted from `tlaApply`) and applies
      the outer key to that entry borrowed in
      place, with the generic evaluation order
      kept (inner lookup fails before the outer
      key evaluates; the outer key evaluates
      before a non-function inner value fails)
      and a reshaped-environment fallback;
      identifier reads classify the bound value
      borrowing; the model-value key search
      switches borrowed instead of if-case
      matching each scanned key, and the
      interval candidate key is read borrowed
- [x] Same-session interleaved A/B (release),
      load variance recorded honestly (load
      average above 1.3 during the session, the
      VM restarted mid-slice and the before
      binary was rebuilt from a HEAD worktree):
      an intermediate build measured MCCRDT
      about 1-3% slower, which the scalar
      revalidation and borrowed identifier
      classification then reversed to flat
      (9.04/9.01/8.72 -> 8.73/9.04/8.89 s);
      GameOfLife N=3 x10 flat (3.75/3.94/3.80
      -> 4.06/3.88/3.87 s, the first after-run
      a load spike). Verdicts and explored
      counts unchanged; MCCRDT and GameOfLife
      still exceed the 60 s cap
- [x] Slice150Tests, 8 tests. VM full suite
      1400 tests pass on rerun (1392 + 8; the
      first full run reported 1 uncaptured
      issue, the rerun was clean). Corpus 900
      batch 895/900 (99.4%) unchanged, the
      same 5 verdict-differences. Examples
      batch this session 118/120
      (SlidingPuzzles inside the cap remains
      the load effect, so the recorded count
      stays 117/120); MCCRDT and GameOfLife
      still time out. Website builds (9 pages
      + llms.txt)
- [ ] macOS verification of this slice (next
      build-Mac permission; slices 92-150
      pending)
- [ ] Next candidates: remaining timeout
      performance (MCCRDT's EXCEPT evaluation
      and GameOfLife's successor generation;
      retain/release still dominates both)

## Slice 151: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- retain/release about 25%
      combined plus the deinit slow path,
      EXCEPT evaluation 66% inclusive;
      GameOfLife N=3 repeated -- retain/release
      about 37% combined plus the deinit slow
      path. Both models repeat two-plain-binder
      forms per successor (MCCRDT's
      `\A n, o \in Node` invariants and Min
      set-builder, GameOfLife's `Pos`
      set-builder), and the general
      multi-binder quantifier / set-builder /
      function-constructor paths allocated a
      domains array and binding-token arrays
      per binder node and recursed through a
      capturing closure per node
- [x] Two plain binders iterate as nested loops
      over tokens located once in all three
      forms, with domains evaluated up front in
      binder order and the combination cap
      decided after each domain as the general
      paths decide it (an over-cap first domain
      throws before the second evaluates; an
      empty domain lifts the cap); binder
      order, short-circuiting, predicate and
      element/entry caps, and shadowing
      restore are unchanged, and tuple binders
      keep the general path
- [x] Same-session interleaved A/B (release),
      load variance recorded honestly: MCCRDT
      6,000 states faster after in every pair
      (9.09/9.16/9.94 -> 8.91/8.89/8.91 s, the
      last before-run a load spike, about
      -2-3% on the rest); GameOfLife N=3 x10
      flat (3.93/4.00/3.81 -> 3.90/3.95/3.95
      s). Verdicts and explored counts
      unchanged; MCCRDT and GameOfLife still
      exceed the 60 s cap
- [x] Slice151Tests, 9 tests. VM full suite
      1409 tests pass (1400 + 9). Corpus 900
      batch 895/900 (99.4%) unchanged, the
      same 5 verdict-differences. Examples
      batch this session 118/120
      (SlidingPuzzles inside the cap remains
      the load effect, so the recorded count
      stays 117/120); MCCRDT and GameOfLife
      still time out. Website builds (9 pages
      + llms.txt)
- [ ] macOS verification of this slice (next
      build-Mac permission; slices 92-151
      pending)
- [ ] Next candidates: remaining timeout
      performance (MCCRDT's EXCEPT evaluation
      and GameOfLife's successor generation;
      retain/release still dominates both)

## Slice 152: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- retain/release about 27%
      combined plus the deinit slow path,
      EXCEPT/control evaluation 67% inclusive;
      GameOfLife N=3 repeated --
      retain/release about 38% combined. The
      single-binder set-builder and function
      constructor forms (MCCRDT's gossip view
      and result constructors, GameOfLife's
      neighbour points and next grid), the
      single tuple-binder quantifier, and
      applying a lazy constructor at a point
      (GameOfLife's `sc[point]`) located their
      binding tokens through
      `bindings(forIDs:)`, allocating a token
      array -- and, for a plain binder, the
      one-element id array behind it -- per
      evaluation
- [x] The first two bound ids read without
      building the id array
      (`firstBoundNameID` /
      `secondBoundNameID`), and those forms
      bind through token locals, keeping
      tokens only for tuple components past
      the second; domain evaluation,
      destructure failure order, domain
      membership decided before binding,
      shadowing restore (also on a throw),
      and the multi-binder paths are
      unchanged
- [x] Same-session interleaved A/B (release),
      load variance recorded honestly: MCCRDT
      6,000 states flat (8.94/8.82/9.01 ->
      9.30/8.88/8.85 s, the first after-run a
      load spike); GameOfLife N=3 x10 faster
      after in every pair (4.06/3.97/3.97 ->
      4.01/3.95/3.93 s, about -1%). Verdicts
      and explored counts unchanged; MCCRDT
      and GameOfLife still exceed the 60 s cap
- [x] Slice152Tests, 9 tests. VM full suite
      1418 tests pass (1409 + 9). Corpus 900
      batch 895/900 (99.4%) unchanged, the
      same 5 verdict-differences. Examples
      batch this session 118/120
      (SlidingPuzzles inside the cap remains
      the load effect, so the recorded count
      stays 117/120); MCCRDT and GameOfLife
      still time out. Website builds (9 pages
      + llms.txt)
- [ ] macOS verification of this slice (next
      build-Mac permission; slices 92-152
      pending)
- [ ] Next candidates: remaining timeout
      performance (MCCRDT's EXCEPT evaluation
      and GameOfLife's successor generation;
      retain/release still dominates both)

## Slice 153: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- retain/release about 24%
      combined plus the deinit slow path,
      EXCEPT/control evaluation 65% inclusive;
      GameOfLife N=3 repeated --
      retain/release about 34% combined, with
      the boolean-chain, LET-install, and
      operator-call paths among the retain
      callers. The boolean chain re-walked its
      left spine copying every node before
      evaluating, and bound both operands
      before a short-circuit could spare the
      right one; `CHOOSE x \in S : TRUE`
      (GameOfLife's Sum, once per neighbour
      point) bound the first candidate and
      evaluated the literal body through the
      general path; LET evaluation rebuilt its
      binding-id array per evaluation; and
      every operator call normalised its
      result through the declared return type
      even where that type is a scalar the
      normaliser returns unchanged
- [x] The chain spine length (capped at 31)
      rides in the name bloom's free top bits,
      decided at construction -- growing the
      expression box with fields for it
      regressed MCCRDT in an intermediate
      build, whose solver rebuilds expression
      trees per successor, so the packed form
      is what landed -- and the right operand
      binds only once the left has not
      decided; a plain-binder CHOOSE with a
      literal Bool body returns the first
      candidate in CHOOSE order (or the
      no-witness failure) after domain
      evaluation, validation, and the cap, in
      that order; LET binding ids are decided
      on the node at construction; a scalar
      return type skips normalisation, decided
      once on the operator box
- [x] Same-session interleaved A/B (release),
      load variance recorded honestly: MCCRDT
      6,000 states faster or equal after in
      every pair (9.48/8.90/9.25 -> 9.10/8.90/
      9.01 s, the first before-run a load
      spike); GameOfLife N=3 x10 faster after
      in every pair (3.93/3.98/4.09 -> 3.83/
      3.70/3.72 s). Verdicts and explored
      counts unchanged; MCCRDT and GameOfLife
      still exceed the 60 s cap
- [x] Slice153Tests, 8 tests. VM full suite
      1426 tests pass (1418 + 8). Corpus 900
      batch 895/900 (99.4%) unchanged, the
      same 5 verdict-differences. Examples
      batch this session 118/120
      (SlidingPuzzles inside the cap remains
      the load effect, so the recorded count
      stays 117/120); MCCRDT and GameOfLife
      still time out. Website builds (9 pages
      + llms.txt)
- [ ] macOS verification of this slice (next
      build-Mac permission; slices 92-153
      pending)
- [ ] Next candidates: remaining timeout
      performance (MCCRDT's EXCEPT evaluation
      and GameOfLife's successor generation;
      retain/release still dominates both)

## Slice 154: remaining timeout performance (2026-12-27)

- [x] Profile first (gprofng, release): MCCRDT
      6,000 states -- retain/release about 22%
      combined plus the deinit slow path,
      EXCEPT/control evaluation 68% inclusive;
      GameOfLife N=3 repeated --
      retain/release about 30% combined plus
      the deinit slow path. Every operator
      call normalised each argument through
      its declared parameter type even where
      that type is a scalar the normaliser
      returns unchanged (the return-type half
      landed in slice 153); every binder
      domain that is a plain bound set
      (MCCRDT's `Node`, GameOfLife's LET
      `nbrs` and Sum's `S`) evaluated the
      identifier generically, copying the set
      value out of the environment only to
      extract its elements; and comparability
      validation re-walked the same domain
      element buffer (GameOfLife's `Pos`
      tuples) at every binder per state
- [x] A scalar parameter type skips argument
      normalisation on all three call paths
      (all-scalar decided once on the operator
      box, per-parameter on the general
      path); a plain bound set domain reads
      its elements from the environment entry
      in `evaluateBinderDomain` -- which the
      general multi-binder loops and
      `binderCombinations` now share instead
      of duplicating -- and at both CHOOSE
      domain sites, with a bound non-set
      (deferred/lazy marker, scalar) keeping
      the generic evaluation and its exact
      failure; a validated element buffer of
      eight or more is memoised by buffer
      address with the list retained, so a
      copy-on-write mutation validates from
      scratch and only successes are kept
- [x] Same-session interleaved A/B (release),
      load variance recorded honestly: MCCRDT
      6,000 states flat within load (the
      first three pairs after slower,
      9.12/8.78/8.87 -> 9.06/9.06/9.07 s; the
      reverse-order three pairs after faster,
      9.01/9.20/8.92 -> 8.98/9.09/8.88 s);
      GameOfLife N=3 x10 faster after in
      every pair (3.66/3.77/3.75 ->
      3.45/3.45/3.50 s, about -7%). Verdicts
      and explored counts unchanged; MCCRDT
      and GameOfLife still exceed the 60 s cap
- [x] Slice154Tests, 6 tests. VM full suite
      1432 tests pass (1426 + 6). Corpus 900
      batch 895/900 (99.4%) unchanged, the
      same 5 verdict-differences. Examples
      batch this session 118/120
      (SlidingPuzzles inside the cap remains
      the load effect, so the recorded count
      stays 117/120); MCCRDT and GameOfLife
      still time out. Website builds (9 pages
      + llms.txt)
- [ ] macOS verification of this slice (next
      build-Mac permission; slices 92-154
      pending)
- [ ] Next candidates: remaining timeout
      performance (MCCRDT's EXCEPT evaluation
      and GameOfLife's successor generation;
      retain/release still dominates both)

## Slice 155: upstream follow-up (2026-12-27)

User asked to check TLA upstream and tla-ts for updates and do
everything worthwhile, and granted build-Mac use for 2026-12-27.
Push stays with the user (the GitHub repository now exists with
only an initial commit; nothing was pushed from here).

- [x] tla-ts checked: d0c5be4cb (2026-12-20, 0.0.23) ->
      c15c4251a (2026-12-27, 0.0.30), 805 commits. Mostly
      TypeScript/Node frontend, npm studies, -coverage count
      parity, and performance; the TLC corpus changed in exactly
      one commit (5f61a42ed, #2627). Followed that one: SANY
      checks only the last parameter against a RECURSIVE
      declaration's plain slots, so an operator parameter
      before a plain last one is accepted and runs (the two
      updated corpus files now pass; the slice-19/37 tests that
      pinned the old rejection now pin the acceptance, with
      the reason recorded). Soundness cases from the same
      window were checked and do not reproduce here: the PTL
      `ASSUME NEW f \in {x} PROVE [](f = x)` false theorem is
      unproven (outside the fragment), and a PROPERTY
      quantifier over a variable-mentioning empty set is
      rejected as unsupported, not reported as success.
      CommunityModules override short-circuiting (SelectInSeq)
      is TLC evaluation-order behaviour, which this checker
      deliberately does not reproduce (logical semantics
      deviation, unchanged).
- [x] TLA upstream checked: tla2tools v1.8.0 is a rolling
      release and its jar had moved (fetched 2026-12-27:
      rev 52a6ba2d, built 2026-12-27T01:43Z, sha256
      660e7b33...; the slice-106 jar was 9b36e67c...).
      Real TLC/SANY re-verification on the new jar: 70/70
      models agree, liveness 46/46. Two semantic fixes in the
      window are followed, test-first: Bags!BagIn follows its
      definition `e \in DOMAIN B` (a121004b, 2026-12-24; a
      zero/negative count is in the bag), and `\div` rejects
      a negative divisor like `%` (fb60cad5 / 52a6ba2d,
      2026-12-27; TLC's exact message). Swift `/` and `%`
      keep truncating semantics for a negative divisor, so
      codegen now divides absolute values and restores
      Swift's sign instead of handing TLC a negative divisor.
      TLAPS: no semantic change since 2026-12-20 (tests only;
      stable still 1.5.0). CommunityModules: no commits since
      2026-12-16. tlaplus/Examples: HEAD 59fd4c8 unchanged,
      the checkout in use.
- [x] Slice155Tests, 8 tests; VM full suite 1440 tests
      pass (1432 + 8). Corpus 900 batch is now
      889/900 (98.8%) against the tla-ts corpus as fetched:
      the 5 long-standing verdict-differences, plus 6 corpus
      files whose recorded outcomes predate the BagIn and
      negative-divisor TLC changes above (5 division, 1
      bags_instance_named) -- the checker follows current
      TLC, verified directly against the new jar, and the
      corpus has not caught up. Examples batch this session
      118/120 (SlidingPuzzles inside the cap is the load
      effect, recorded 117/120 stands); MCCRDT and
      GameOfLife still time out. Website builds (9 pages +
      llms.txt).
- [x] macOS verification of slices 92-155: NOT done this
      slice (the git bundle prepared for sync failed an
      execution-risk check and was not transferred), closed
      in slice 156 below via SSH direct push instead. No
      push to GitHub was made.
- [ ] Next candidates: ambiguous-precedence rejection
      (SANY rejects `x % 2 + 1`, `8 \div 2 * 2`, chained
      relations; this parser groups them -- tla-ts #3180
      followed tlapm here, and a range-table parser change
      wants its own slice), remaining timeout performance
      (MCCRDT, GameOfLife), CI/Pages first run after the
      user's push.

## Slice 156: macOS verification of slices 92-155 (2026-12-27)

- [x] Mac repository updated without a git bundle: the user
      chose SSH direct push instead (2026-12-27 23:46 JST).
      The VM pushed HEAD to a temporary branch
      `vm-sync-slice156` on the build Mac
      (erikamac-mini-1, ~/Developer/tla-swift, clean tree,
      6265053), fast-forwarded `main` to c548f9c there, and
      deleted the temporary branch. No push to GitHub was
      made; the user pushes from the Mac later. Origin
      `yuukiw00w/tla-swift` was already added on the Mac.
- [x] macOS verification closed for slices 92-155: full
      parallel `swift test` on the Mac (macOS 27.2.1,
      Xcode 27.3, Apple Swift 6.4.4) passed 1439 tests in
      72 suites (79.3 s). The VM count is 1440; the one-test
      difference is the Linux-only test in Slice125Tests.
      Release CLI smoke on the Mac: `--help` exit 0,
      bounded-counter check exit 0 (4 states), `--json`
      exit 0, bank-transfer counterexample exit 1,
      bank-transfer-guarded exit 0, while-loops exit 0
      (68 states), multi-file exit 0 (5 states),
      payload-enum exit 0 (72 states), lint exit 0,
      prove exit 0, `prove --smt` exit 3 undecided (no z3
      or cvc5 on the Mac, so real solvers remain
      unverified there).
- [ ] Next candidates: ambiguous-precedence rejection,
      remaining timeout performance (MCCRDT, GameOfLife),
      CI/Pages first run after the user's push.

## Slice 157: ambiguous-precedence rejection and borrowing (2026-12-28)

- [x] Ambiguous precedence is now rejected as SANY rejects
      it, test-first (Slice157Tests, 13 tests; the rejection
      cases were red before the parser change). TLA+
      operators carry precedence ranges, and adjacent infix
      operators whose ranges overlap are a parse error
      unless they are the same associative operator:
      `x % 2 + 1` (% 10-11 against + 10-10),
      `8 \div 2 * 2` (both 13-13), chained relations
      (5-5), mixed `/\` with `\/` (3-3), `\cup` with
      `\cap` (8-8), chained `^` / `..` / `=>` / `<=>`,
      and a negated right operand after an operator
      binding tighter than prefix minus (12), as in
      `2 * -3`. The parser keeps its single grouping
      precedence for the forms SANY accepts and checks
      conflicts against a SANY range table in the
      precedence-climbing loop; `=>` and `^` are no
      longer right-associative in the table so a chained
      second operator returns to the loop and is seen.
      Codegen parenthesises against the parent operator
      by the same ranges, so generated TLA+ never emits
      a form the parser (or SANY) rejects -- `count * -1`
      is now `count * (-1)`, pinned by a round-trip test.
      Two existing tests wrote the ambiguous forms
      (`TRUE /\ FALSE \/ TRUE`, `a * (a - 1) \div 2`);
      their inputs are parenthesised to the grouping they
      always meant, with the reason recorded in place --
      no assertion was weakened. Known approximation,
      unchanged in kind: user-defined infix symbols off
      the SANY table fall back to the grouping precedence
      mapped onto SANY's scale, and prefix-operator /
      prime conflicts (`ENABLED x'`) are not yet checked.
- [x] Remaining-timeout performance, profile-led:
      MCCRDT (6,000 states, deadlock on) and GameOfLife
      (N=3) profiles are dominated by evaluator
      retain/release (`swift_retain`/`swift_release`
      roughly 27% / 40% of samples) around
      `evaluateExceptAndControl` and the operator-call
      path. The call/binder path now borrows instead of
      copying: `Environment.set` / `installOne` take
      borrowed values (the entry store makes the one
      necessary copy), the operator-call helpers take a
      borrowed `OperatorBox`, the call-cache argument
      check no longer captures the box in a flatMap
      closure, and capture lists of at most one entry
      skip their sort. Same-session interleaved A/B
      (release, verdicts and explored counts unchanged):
      MCCRDT 6,000 states median 8.824 -> 8.555 s
      (-3.0%, 5 pairs); GameOfLife N=3 x20 median
      7.053 -> 7.100 s (+0.7%, 6 pairs, inside load
      noise -- recorded as flat, not an improvement).
      Neither model reaches the 60 s Examples cap;
      both still time out there.
- [x] Verification: VM full suite 1453 tests in 73
      suites pass (1440 + 13; one parallel run flaked
      on Slice123Tests' dictionary sort key, whose
      intern ranks are process-global and can be reset
      by a concurrent test -- targeted reruns and the
      full rerun are green). Corpus 900 batch unchanged
      at 889/900 (98.8%; the 5 deliberate
      verdict-differences plus 6 recordings predating
      the slice-155 TLC changes). Examples batch
      118/120 this session (SlidingPuzzles inside the
      cap is the load effect; recorded 117/120 stands;
      MCCRDT and GameOfLife still time out). Website
      builds (9 pages + llms.txt). Mac repository
      updated by SSH direct push to a temporary branch
      `vm-sync-slice157`, fast-forwarded `main` to
      cd59353, temporary branch deleted; full parallel
      `swift test` on the Mac (macOS 27.2.1, Xcode 27.3,
      Apple Swift 6.4.4) passed 1452 tests in 73 suites
      (79.8 s; the one-test difference from the VM is
      the Linux-only Slice125Tests test). No push to
      GitHub was made; the user pushes from the Mac.
- [ ] Next candidates: remaining timeout performance
      (MCCRDT EXCEPT evaluation, GameOfLife successor
      generation), prefix-operator/prime precedence
      conflicts, CI/Pages first run after the user's
      push.

## Slice 158: prefix precedence conflicts and scalar borrowing (2026-12-28)

- [x] Prefix-operator/prime precedence conflicts are now
      rejected as SANY rejects them, test-first
      (Slice158Tests, 7 tests; the rejection cases were
      red before the parser change). SANY prefix ranges:
      `~` 4-4, `[]`/`<>`/`ENABLED`/`UNCHANGED` 4-15,
      `SUBSET`/`UNION` 8-8, `DOMAIN` 9-9, `-`/`-.` 12-12,
      postfix 15-15 (ranges measured against SANY in
      tla2tools rev 52a6ba2d). A prefix operand is parsed
      above its range's high end and a following operator
      whose range reaches the prefix low end is a parse
      error: `ENABLED x'`, `UNCHANGED x'`, `[]x'`,
      `ENABLED x = 1`, `[]x = 1`, `SUBSET s \cup t`,
      `DOMAIN f .. 3`, `-x \X s`. Parenthesised and
      nested forms still parse (`ENABLED (x' = 1)`,
      `ENABLED <<x' = 1>>_x`, `[]~x = 1`, `[]DOMAIN f'`,
      `[]x /\ y`), and a proof-step label after a theorem
      statement (`THEOREM Spec => []Inv` then `<1>1.`)
      is not read as an infix `<` -- the full suite
      caught that one (Slice101Tests) and a regression
      test pins it. Codegen parenthesises primed/binary
      operands of wide prefixes and set prefixes
      (`UNCHANGED (x')` is never emitted bare; `DOMAIN
      (s \cup t)`), so generated TLA+ round-trips. Known
      approximation, recorded in the parser: `DOMAIN
      f \X s` is rejected although SANY accepts it,
      because this parser's grouping scale puts `..`
      above `\X` where SANY's low ends are 9 and 10;
      rejecting `DOMAIN f .. 3` as SANY does was kept
      over accepting the `\X` form.
- [x] Remaining-timeout performance, profile-led, no
      improvement claimed: MCCRDT (6,000 states) and
      GameOfLife (N=3) profiles are retain/release bound
      (`swift_retain`/`swift_release` roughly 26% / 38%
      of samples) around EXCEPT evaluation and operator
      calls. Kept changes are borrowing hygiene on scalar
      paths: identifier reads no longer bind the name
      string on the hot path (cold paths read it from
      the interner), `intPair`/`intOperation` and the
      model-value comparison borrow their values (nested
      switches, since a guard-case over two borrowed
      values consumes the second), and the typed
      model-value byte test borrows its name. Measured
      and reverted in the same session: a `withUTF8`
      typed-name test, a top-level boolean-chain operand
      function, and `@inline(__always)` on the
      environment/operator-table lookups each made
      MCCRDT slower (the batch as first built was
      +6% median on MCCRDT 6,000 states). Final
      same-session interleaved A/B (release, verdicts
      and explored counts unchanged): MCCRDT 6,000
      states median 8.960 -> 9.077 s (+1.3%, 5 pairs);
      GameOfLife N=3 x10 median 3.599 -> 3.561 s
      (-1.1%, 6 pairs) -- both inside load noise,
      recorded flat. Neither model reaches the 60 s
      Examples cap; both still time out there. The
      dominant cost remains evaluator retain/release
      on child-node pattern bindings, which Swift has
      no borrowed-pattern syntax to avoid.
- [x] Verification: VM full suite 1460 tests in 74
      suites pass (1453 + 7; the first full run caught
      the proof-step-label regression above, fixed and
      rerun green). Corpus 900 batch unchanged at
      889/900 (98.8%; the 5 deliberate
      verdict-differences plus 6 recordings predating
      the slice-155 TLC changes; the corpus
      `unchanged_prime_precedence` case now matches as
      a parse error). Examples batch 118/120 this
      session (SlidingPuzzles inside the cap is the
      load effect; recorded 117/120 stands; MCCRDT
      and GameOfLife still time out at 60 s). Website
      builds (9 pages + llms.txt). Mac repository
      updated by SSH direct push to a temporary branch
      `vm-sync-slice158`, fast-forwarded `main` to
      1e8b4fb, temporary branch deleted; full parallel
      `swift test` on the Mac (macOS 27.2.1, Xcode 27.3,
      Apple Swift 6.4.4) passed 1459 tests in 74 suites
      (79.4 s; the one-test difference from the VM is
      the Linux-only Slice125Tests test). No push to
      GitHub was made; the user pushes from the Mac.
- [ ] Next candidates: remaining timeout performance
      (MCCRDT EXCEPT evaluation, GameOfLife successor
      generation), CI/Pages first run after the user's
      push.

## Slice 159: EXCEPT/constructor borrowing (2026-12-28)

- [x] Remaining-timeout performance, profile-led, no
      improvement claimed. Profiles (gprofng, release):
      MCCRDT 6,000 states 8.8 s with `swift_release`
      14.2% / `swift_retain` 11.5% / deinit slow path
      5.7%, `evaluateExceptAndControl` inclusive 68%
      and the caller of roughly 53-60% of retain/release
      time, `applyingExcept` inclusive 36.9%;
      GameOfLife N=3 x20 6.8 s with retain 23.5% /
      release 13.8%, `evaluateExceptAndControl`
      inclusive 96%, `applyFunctionConstructor`
      inclusive 22%. Kept changes borrow on those
      paths: constructor binders/body, binder domains,
      LET-cache eligibility inputs, and the
      runtime-marker test no longer copy their
      arguments; multi-binder loops walk by index
      instead of zipping binder copies; EXCEPT writes
      a dictionary entry's value in place instead of
      rebuilding the entry and copying its key per
      update (`DictionaryEntry.value` gains an internal
      setter; external readers still see a let).
      Measured and reverted in the same session:
      borrowed child accessors on `Expr` (a `_read`
      yield of the kind payload, dispatch switching on
      the tag alone) made MCCRDT about +12% and
      GameOfLife about +5% despite winning a
      microbenchmark -- the accessor switch/coroutine
      per child read costs more in the real dispatch
      than the pattern-binding retains removed, and
      `@inline(__always)` on the accessors was worse
      again; borrowing `isMember`'s element/set
      expression made GameOfLife about +3%. Final
      same-session interleaved A/B (release, verdicts
      and explored counts unchanged): MCCRDT 6,000
      states median 8.820 -> 8.843 s (+0.3%, 3 pairs);
      GameOfLife N=3 x10 median 3.503 -> 3.511 s
      (+0.2%, 3 pairs) -- flat inside load noise.
      Neither model reaches the 60 s Examples cap;
      both still time out there. The dominant cost
      remains evaluator retain/release on child-node
      pattern bindings; the accessor experiment shows
      the obvious borrowed-read spelling does not pay
      in this dispatch shape.
- [x] Verification: Slice159Tests (5) pin nested
      EXCEPT/`@`, tuple-key index, LET/lazy-constructor
      index bases, CHOOSE/quantifiers, and
      binary/conditional shapes. VM full suite 1465
      tests in 75 suites pass. Corpus 900 batch
      unchanged at 889/900 (98.8%). Examples batch
      118/120 this session (SlidingPuzzles inside the
      cap is the load effect; recorded 117/120 stands;
      MCCRDT and GameOfLife still time out at 60 s).
      Website builds (9 pages + llms.txt). Mac
      repository updated by SSH direct push to a
      temporary branch `vm-sync-slice159`,
      fast-forwarded `main` to b0c7cf5, temporary
      branch deleted; full parallel `swift test` on
      the Mac (macOS 27.2.1, Xcode 27.3, Apple Swift
      6.4.4) passed 1464 tests in 75 suites (79.0 s;
      the one-test difference from the VM is the
      Linux-only Slice125Tests test). No push to
      GitHub was made; the user pushes from the Mac.
- [ ] Next candidates: remaining timeout performance
      (MCCRDT EXCEPT evaluation, GameOfLife successor
      generation), CI/Pages first run after the user's
      push.

## Slice 160: existential disjunct memoisation (2026-12-28)

- [x] Remaining-timeout performance, structural this
      time: MCCRDT's `ReductionNext` binds `n, o`
      existentially and disjoins four actions, two
      of which (`Increment(n)`,
      `IncrementAndReduction(n)`) never read `o`, so
      the solver re-solved them for every `o`. The
      existential solver now memoises each disjunct's
      solutions on the binder values it actually
      reads -- transitively through operator
      definitions and LET bindings, respecting
      shadowing, and never for a disjunct mentioning
      an impure name -- within one existential solve.
      Combinations are still enumerated in full, so
      an empty or failing unused domain behaves as
      before, and solution order is the
      combination-then-disjunct order. The disjunct
      plan itself is cached on the shared mentions
      cache by body identity. GameOfLife's LET
      `points` box reuse for captured-environment
      bindings was re-enabled and re-measured with
      the capture hash and multi-entry cache: still
      slower (N=3 x10 about +1%), reverted in the
      same slice. Same-session interleaved A/B
      (release, verdicts and explored counts
      unchanged): MCCRDT 6,000 states median
      8.921 -> 8.856 s (-0.7%, 3 pairs, inside load
      noise -- the Gossip attempts dominate what is
      left); GameOfLife N=3 x10 median 3.532 ->
      3.486 s (-1.3%, 3 pairs). Neither reaches the
      60 s Examples cap; both still time out there.
- [x] Verification: Slice160Tests (7) pin the
      disjunct shapes (binder-ignoring disjunct,
      empty and failing unused domains, LET reading
      the binder, inner binder, order/dedup, LET
      capturing a varying parameter). VM full suite
      1472 tests in 76 suites pass. Corpus 900 batch
      unchanged at 889/900 (98.8%). Examples batch
      118/120 this session (SlidingPuzzles inside
      the cap is the load effect; recorded 117/120
      stands; MCCRDT and GameOfLife still time out
      at 60 s). Website builds (9 pages + llms.txt).
      Mac repository updated by SSH direct push to a
      temporary branch `vm-sync-slice160`,
      fast-forwarded `main` to 45fed82, temporary
      branch deleted; full parallel `swift test` on
      the Mac (macOS 27.2.1, Xcode 27.3, Apple Swift
      6.4.4) passed 1471 tests in 76 suites (76.8 s;
      the one-test difference from the VM is the
      Linux-only Slice125Tests test). No push to
      GitHub was made; the user pushes from the Mac.
- [ ] Next candidates: remaining timeout performance
      (MCCRDT EXCEPT evaluation, GameOfLife successor
      generation), CI/Pages first run after the user's
      push.

## Slice 161: env-first nested index, buffer-pointer key search (2026-12-28)

- [x] Remaining-timeout performance. Profiles
      (gprofng, release): MCCRDT 6,000 states
      10.9 s under load with
      `evaluateExceptAndControl` inclusive 66%,
      retain/release about 22% combined plus deinit
      slow path, `scalarKeyIndex` inclusive 6.1%;
      GameOfLife N=3 x10 4.2 s with retain/release
      about 15% combined. The nested-index path
      (`counter[n][o]` per MCCRDT successor) probed
      the operator table for a constructor shape
      and then rescanned the environment for the
      plain bound function it actually reads; it now
      classifies the binding from one environment
      scan, reuses that entry index for the plain
      path, and only asks the table when the name
      is unbound or the lazy marker. The scalar-key,
      scalar-tuple-key, and interval-direct searches
      read entries through the buffer pointer, and
      environment token writes / operator-table slot
      rewrites mutate through the mutable buffer,
      dropping the bounds and exclusivity checks per
      scanned entry and per install/restore.
      Same-session interleaved A/B (release,
      verdicts and explored counts unchanged):
      MCCRDT 6,000 states median 10.780 -> 10.556 s
      (-2.1%, faster in all 3 pairs); GameOfLife
      N=3 x10 median 4.353 -> 4.349 s (flat).
      Neither reaches the 60 s Examples cap; both
      still time out there.
- [x] Verification: Slice161Tests (7) pin nested
      plain/shadowed/lazy index reads, scalar-key
      failure order, EXCEPT model-key search,
      int-pair lookup, and binding-token restore
      after a reshape. VM full suite 1479 tests in
      77 suites pass. Corpus 900 batch unchanged at
      889/900 (98.8%). Examples batch 117/120 this
      session (recorded 117/120 stands; MCCRDT and
      GameOfLife still time out at 60 s). Website
      builds (9 pages + llms.txt). Mac repository
      updated by SSH direct push to a temporary
      branch `vm-sync-slice161`, fast-forwarded
      `main` to 2822c9e, temporary branch deleted;
      full parallel `swift test` on the Mac
      (macOS 27.2.1, Xcode 27.3, Apple Swift 6.4.4)
      passed 1478 tests in 77 suites (78.9 s; the
      one-test difference from the VM is the
      Linux-only Slice125Tests test). No push to
      GitHub was made; the user pushes from the Mac.
- [ ] Next candidates: remaining timeout performance
      (MCCRDT EXCEPT evaluation, GameOfLife successor
      generation), CI/Pages first run after the user's
      push.

## Slice 162: generator step derivation (2026-12-28)

- [x] Remaining-timeout performance, structural:
      MCCRDT's temporal overhead was about 22% of
      the 6,000-state run (9.64 s with the property,
      7.37 s without it, 7.54 s with the property
      but no fairness/assumption, same session):
      nine `WF_vars(Gossip(n, o))` instances were
      enabled-solved per state and taken-evaluated
      per generated edge, and the
      `<>[][\E n, o : Gossip(n, o)]_vars` assumption
      re-evaluated its existential per edge
      (`formulaStepSatisfiesBox` inclusive 10.8% of
      the profile; retain/release about 24% plus
      deinit, `evaluateExceptAndControl` inclusive
      65%). A step predicate that is a generator --
      existentials, disjunctions, and conjunctions
      of equalities assigning variables from
      before-state values and before-state guards,
      under LETs reading no after state, with a
      variable-tuple subscript and no impure name --
      now solves once per state; enabled, taken,
      and assumption-satisfies read off that
      solution set by successor fingerprint. Every
      other shape keeps the per-edge evaluation and
      its exact failure: partial assignment or over
      256 solutions disables derivation for that
      step, a crashing right-hand side falls back
      (the enabled/per-edge path reports the crash
      as before), and VIEW/SYMMETRY, refinements,
      mapped fairness instances, and the parallel
      search are excluded. The fallback paths also
      compare a variable-tuple subscript by state
      slices instead of two environment builds and
      evaluations, and bind `before.<variable>` by
      precomputed interned id. GameOfLife's profile
      remains retain/release/deinit about 42%, LET
      eligibility/capture about 6% inclusive
      (overlapping), mutex unlock 2.4%; a spin lock
      for both hot cache locks measured GameOfLife
      N=3 x10 median -2.7% (4 pairs, all faster)
      but MCCRDT +2.8% (3 pairs, all slower), and
      the expression-node lock alone measured
      GameOfLife about +1% against the pre-slice
      binary in two sessions, so both were reverted
      in the same slice. Same-session interleaved
      A/B (release, verdicts and explored counts
      unchanged): MCCRDT 6,000 states median
      8.606 -> 8.143 s (-5.4%, faster in all
      3 pairs); GameOfLife N=3 x10 median
      3.511 -> 3.521 s (+0.3%, flat). Neither
      reaches the 60 s Examples cap; both still
      time out there.
- [x] Verification: Slice162Tests (7) pin the
      gossip fairness+assumption shape,
      nondeterministic and before-guard fairness,
      partial-assignment and after-state-guard
      fallbacks, and crashing fairness/assumption
      steps; written and green before the change.
      VM full suite 1486 tests in 78 suites pass.
      Corpus 900 batch unchanged at 889/900
      (98.8%). Examples batch 118/120 this session
      (SlidingPuzzles inside the cap is the load
      effect; recorded 117/120 stands; MCCRDT and
      GameOfLife still time out at 60 s). Website
      builds (9 pages + llms.txt). README
      unchanged: no user-facing behaviour change.
      Mac repository updated by SSH direct push to
      a temporary branch `vm-sync-slice162`,
      fast-forwarded `main` to bc23316, temporary
      branch deleted; full parallel `swift test`
      on the Mac (macOS 27.2.1, Xcode 27.3, Apple
      Swift 6.4.4) passed 1485 tests in 78 suites
      (82.0 s; the one-test difference from the VM
      is the Linux-only Slice125Tests test; the
      first Mac run reported one unidentified
      issue and two reruns were green). No push to
      GitHub was made; the user pushes from the Mac.
- [ ] Next candidates: remaining timeout performance
      (MCCRDT EXCEPT evaluation, GameOfLife successor
      generation), CI/Pages first run after the user's
      push.
