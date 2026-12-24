# Playground

Pick a model, read its Swift source, the TLA+ tla-swift generates
from it, and the checker's verdict with its counterexample trace.
The examples are the shipped files under `Examples/` in the
repository. The generated TLA+ and check results shown first are
captured from real `tla` runs and pinned against the library by the
test suite, so this page cannot show a result the current checker
would not produce — and **Run checker in browser** runs that same
checker, compiled to WebAssembly, on whatever source is in the
editor right now.

{{playground}}

## Editing

The source above is editable. Editing marks the generated TLA+ and
the check result as stale — they describe the previous version, not
yours — until you run the checker again. **Run checker in browser**
sends the edited source to the checker running as WebAssembly in a
Web Worker and replaces both outputs with its verdict, exactly as
the CLI would print it (same rendering code, same exit codes; a
model that does not parse reports the error and leaves the previous
result in place). The check explores at most 10,000 states, the
CLI's default bound, and runs off the main thread, so the page
stays responsive while it works.

You can also download the edited model and check it locally:

```shell
swift run tla model.tla.swift
```

That prints the regenerated TLA+ module and either a
counterexample trace or an exhausted state space, exactly as in
the [Quickstart](quickstart.html). The [Bug showcase](showcase.html)
pairs several of these examples with their fixed twins and the
counterexample trace for each bug. The [CLI](cli.html) page covers
`prove`, `lint`, and checking `.tla` modules directly.

## How the live checker works

The module behind the run button is the checker's core library
plus a small stdin/stdout filter (`Sources/tla-wasm`), compiled to
`wasm32-unknown-wasip1` with the official Swift Wasm SDK and run
behind a dependency-free JS/WASI shim in a Web Worker. It became
shippable in two steps: the macro declarations were split out of
the core so a source-only build never compiles the SwiftSyntax
plugin, and the core's Foundation dependency was removed, which
shrank the stripped module from about 56 MB (mostly Foundation
data, roughly 20 MB gzipped) to about 12 MB, roughly 3.5 MB
gzipped. Threading is off in the Wasm build — the search stays
serial, since a browser page cannot assume SharedArrayBuffer and
GitHub Pages cannot send the headers it needs — and the SMT
backend reports obligations unproven instead of spawning a solver
process, which does not exist there. Before deployment, CI runs
the built module through the same shim under Node and pins its
verdicts against the pre-generated results above, so the live and
static paths cannot quietly disagree. Without JavaScript, or if
the module fails to load, the pre-generated results remain as the
fallback.
