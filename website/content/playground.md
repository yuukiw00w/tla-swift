# Playground

Pick a model, read its Swift source, the TLA+ tla-swift generates
from it, and the checker's verdict with its counterexample trace.
The examples are the shipped files under `Examples/` in the
repository, and the generated TLA+ and check results shown here are
captured from real `tla` runs and pinned against the library by the
test suite, so this page cannot show a result the current checker
would not produce.

{{playground}}

## Editing

The source above is editable. This page is static — the checker
does not run in your browser (see below) — so editing marks the
generated TLA+ and the check result as stale: they describe the
unedited example, not your version. Download the edited model and
check it locally:

```shell
swift run tla model.tla.swift
```

That prints the regenerated TLA+ module and either a
counterexample trace or an exhausted state space, exactly as in
the [Quickstart](quickstart.html). The [Bug showcase](showcase.html)
pairs several of these examples with their fixed twins and the
counterexample trace for each bug. The [CLI](cli.html) page covers
`prove`, `lint`, and checking `.tla` modules directly.

## Why not live in the browser?

A live playground would mean compiling the checker to WebAssembly.
That was measured in the eighty-sixth slice: with the Swift Wasm
SDK the library builds for wasm32-unknown-wasip1 and `compile` /
`check` produce the host's verdicts under a WASI host, once
threading is off (the pipeline runs inline, the search stays
serial) and the SMT backend reports obligations unproven instead
of spawning a solver process. What blocks shipping it is size:
the release module is about 56 MB stripped, roughly 20 MB
gzipped, mostly Foundation data, which is too much for a static
page. Until the core drops that dependency (the integration
design is recorded in `website/README.md`), this page stays
dependency-free static HTML with pre-generated, test-pinned
results, and the honest stale marking above instead of
pretending an edit was checked.
