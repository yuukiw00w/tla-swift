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
- [ ] Verify on Linux (VM) and macOS (Mac mini): `swift test` green on both,
      CLI run shows the `increment` x3 counterexample with exit code 1

## Swift -> TLA+ language coverage (grow toward tla-ts)

- [ ] Decide the modelling surface: top-level declarations only, or also a
      `struct` / type that holds state and actions? (Undecided; needs a
      design note before code.)
- [ ] Action parameters and nondeterministic inputs (finite domains)
- [ ] `guard` statements, early `return`, `switch`, `for` / `while` loops
      (bounded unrolling vs. TLA+ quantification)
- [ ] Enums (with associated values), optionals, tuples
- [ ] Arrays, dictionaries, sets: literals, indexing, mutation, iteration;
      map to TLA+ sequences / functions / sets
- [ ] String operations beyond equality and concatenation; interpolation
- [ ] `/`, `%`, floating point (decide: reject, or map to Reals)
- [ ] Helper functions (pure, inlined or emitted as TLA+ operators),
      closures, methods, computed properties
- [ ] Multiple files, imports, and a story for real app code vs. separate
      `[name].tla.swift` model files
- [ ] Access control, attributes, and other Swift surface syntax: accept and
      ignore where harmless, error clearly elsewhere
- [ ] Source locations and diagnostics quality (column numbers, snippets,
      "did you mean" suggestions)

## Types and bounds

- [ ] Full type checking of the subset (today: lightweight inference only)
- [ ] Bounds annotations so unbounded Int / String domains become finite,
      mirroring tla-ts "types and bounds"
- [ ] Type invariants generated from declared types
- [ ] Decide how Swift types map to TLA+ sets (Int ranges, Bool, String,
      enum cases, collections) and document the mapping

## Temporal properties

- [ ] Tag syntax in comments or attributes, mirroring tla-ts tags such as
      `@always`, `@eventually`, `@fair` (decide Swift spelling first)
- [ ] Safety vs. liveness distinction in results and CLI output
- [ ] Fairness assumptions (weak / strong) in `Spec`

## TLA+ parser (SANY equivalent)

- [ ] Lexer and parser for TLA+ modules (`.tla` input to the CLI)
- [ ] Semantic analysis: scoping, operator arity, level checking
- [ ] `.cfg` file support (CONSTANTS, SPECIFICATION, INVARIANT, PROPERTY)
- [ ] Match SANY diagnostics where practical; note deviations explicitly

## Model checker (TLC equivalent)

- [ ] Deadlock detection and reporting
- [ ] Liveness checking (temporal properties, fairness, SCC / tableau)
- [ ] Symmetry reduction, view, action constraints, state constraints
- [ ] Fingerprinting and memory-efficient state storage; disk-backed queue
- [ ] Parallel checking across workers with deterministic results
- [ ] Counterexample traces in TLC format; trace exploration / replay
- [ ] Coverage and profiling output

## Prover (TLAPM equivalent)

- [ ] Proof syntax parsing (`THEOREM`, `PROOF`, steps, `OBVIOUS`, `OMITTED`)
- [ ] Obligation generation and backends (decide: port, or shell out is
      explicitly not acceptable for parity with tla-ts rules)
- [ ] `tla tlapm Module.tla` CLI entry point

## CLI, API, errors

- [ ] `prove` API alongside `compile` / `check`
- [ ] CLI options parity: output formats (human / JSON), `--workers`,
      config file discovery, watch mode
- [ ] Error taxonomy parity with tla-ts `errors.ts`, documented per class
- [ ] Exit code table documented and tested end to end

## Conformance, benchmarks, ecosystem

- [ ] Conformance corpus: tlaplus/Examples and TLC's own tests, with
      recorded expected state counts and verdicts
- [ ] Differential testing against TLC / SANY / TLAPM on the corpus
- [ ] Benchmarks against TLC on the same models tla-ts reports
- [ ] Self-check: run tla-swift on its own model files
- [ ] Lint plugin / SwiftLint rules for model files (tla-ts has a lint
      plugin; decide the Swift equivalent)
- [ ] Documentation site and guides (quickstart, state and actions,
      invariants, types and bounds, temporal properties, CLI, API, errors)
- [ ] GitHub repository creation (currently blocked: the Muse GitHub App
      gets 403 on create; the user creates the repo, then we push)
- [ ] CI (Linux + macOS), GitHub Action, release process, Homebrew formula
