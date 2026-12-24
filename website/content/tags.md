# Tags

Doc-comment tags, mirroring tla-ts's JSDoc tags, state rules about the
future. A tag sits immediately above the declaration it annotates; an
unknown or misplaced tag is a semantic error, so a typo cannot
silently become prose. The DSL and Macros frontends have equivalents
for each tag. With `@refines`, every tla-ts tag is supported.

```swift
/// @fair
func finish() { ... }

/// @eventually
func finishes() -> Bool { status == .done }
```

## Temporal properties

- `@eventually` (`<>P`), `@alwaysEventually` (`[]<>P`),
  `@eventuallyAlways` (`<>[]P`), and `@leadsTo other` (`P ~> other`)
  on a parameterless `Bool` predicate. The predicate is not also an
  invariant. `@invariant` spells the default classification
  explicitly; on a computed property it is how the derived operator
  becomes an invariant.
- `@fair` (weak) and `@strongFair` (strong) on an action: runs that
  could call the action forever but never do are ignored. Fairness is
  per argument instance, and only steps that change a variable count,
  as in `WF_vars` / `SF_vars`.
- A violation is a lasso: a prefix trace, then `Back to state N` for
  a loop or a `Stuttering` step for a run that stalls. If the
  `--max-states` bound cuts the search off, liveness is reported
  undecided rather than proved.

`Examples/job.swift` stalls without fairness,
`Examples/job-fair.swift` finishes, `Examples/flap.swift` needs the
strong fairness of `Examples/flap-strong-fair.swift`, and
`Examples/signal.swift` repeats but never settles.

## Parameter domains

- `@bounded <parameter> <domain>` on an action narrows a parameter
  to an explicit finite domain: a closed range
  (`/// @bounded amount 1...2`) or a list of values of the
  parameter's type (`/// @bounded amount [0, 5, 100]`, reaching
  outside the default Int bounds), once per parameter and
  combinable with `@fair` / `@strongFair`. The domain is a constant
  expression -- it may read the model's constants, not its state --
  and `Next` and fairness quantify over exactly the values written.
  The DSL spells it `Param(..., in:)`, the macros `@Bounded`.
  `Examples/bounded-deposit.swift` exhausts 4 states.

## Step rules and pruning

- `@always` is a rule about each step. It takes the state before the
  step as a labelled tuple; plain names read the state after it:
  `func neverDecreases(before: (count: Int)) -> Bool { count >= before.count }`.
  In TLA+ it is the action property `[][count' >= count]_vars`, so a
  step that changes no variable is exempt.
- `@actionConstraint` prunes transitions, with the same `before`
  parameter. A pruned transition is not enabled: it does not count
  against deadlock, and fairness does not force it.
- `@constraint` on a `Bool` predicate cuts the search: states where
  it is false are not explored.

## State-space reduction

- `@view` on a parameterless function or computed property projects
  the state for deduplication (TLC's `VIEW`): states with the same
  view value count as one distinct state, and only the first
  representative is explored. `Examples/view-nonce.swift` explores 3
  states instead of 5. A record view (`[String: Any]`) is typed by
  its fields and other predicates read them by name (`view.count`,
  `view["open"]`); `Examples/record-view.swift` explores 5 states.
- `@symmetric` on an enum declares its cases interchangeable (TLC's
  `SYMMETRY`): states equal up to a permutation of the cases merge,
  so `Examples/symmetric-users.swift` explores 4 states instead of 8
  subsets.

## Refinement

- `@refines <path> [Spec]` on a mapping function returning a
  `[String: Any]` dictionary keyed by the abstract variables declares
  refinement of an abstract contract — a hand-written `.tla` or
  another Swift model. Every concrete step must project to a
  stuttering step or an abstract `Next` step; a named abstract `Spec`
  also transfers its fairness and temporal conjuncts.
  `Examples/refines-bank.swift` is a two-phase ledger refining
  `Examples/AbstractBank.tla`; preparing is the stuttering step.
