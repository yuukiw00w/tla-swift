# Bug showcase

Classic bugs that model checking finds before your users do, each
as a pair: the broken model with the counterexample trace the
checker produces, and the fixed twin whose state space exhausts
with no violation. Every model is a shipped file under
`Examples/` in the repository, and every trace below is captured
from a real `tla` run and pinned against the library by the test
suite, so this page cannot show a counterexample the current
checker would not produce — or a fix it would not accept.

{{showcase}}

## Reading a trace

A counterexample trace is a shortest path from the initial state
to the bug: each line is the action that fired and the state it
left behind. Read it as a story — which step made the bug
inevitable, and which guard, order, or fairness assumption rules
that step out in the fixed twin? The [Playground](playground.html)
lets you edit several of these models and download them to check
your own variant locally; the [Tags](tags.html) page covers the
fairness and temporal tags the starvation pair relies on.
