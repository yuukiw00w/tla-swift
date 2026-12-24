# tla-swift website

Static documentation site, modelled on the tla-ts website's docs
section (the original is a React/Vite app with a playground and bug
showcase; this is the dependency-free equivalent, with a live
Wasm playground and a static bug showcase).

- Sources: `content/*.md`, one page per file. Example code is
  embedded with `{{example:Name.swift}}` placeholders that resolve
  against `../Examples/` at build time, so pages cannot drift from
  the shipped examples. Conformance numbers are pinned against
  `../Conformance/README.md` by `Slice36Tests`.
- Build: `python3 website/build_site.py` (python3 standard library
  only). Renders a small Markdown subset to `website/dist/`, checks
  internal links, and writes an `llms.txt` concatenating the sources.
  Fails on a missing example, a broken internal link, or a content
  page missing from the navigation list in the script.
- Playground: `content/playground.md` plus `playground.json`, an
  example browser with a live checker. Pick one of eight shipped
  examples, read and edit its Swift source, and see the generated
  TLA+ and the check result (verdict, exit code, explored states,
  counterexample trace). The first paint is pre-generated;
  editing marks those outputs stale, and **Run checker in
  browser** runs the checker compiled to WebAssembly
  (`tla-playground.wasm`, below) in a Web Worker on the edited
  source and replaces both outputs with its verdict. Reset,
  download of the edited model, and copying the
  `swift run tla ...` command remain, so the local path is one
  run away. A `#example=<file>` hash deep-links an example;
  without JavaScript (or if the module fails to load) the
  pre-generated results are the fallback.
  `playground.json` is captured from real
  `tla` runs by `generate_playground.py` (`swift build` first, then
  `python3 website/generate_playground.py`); `build_site.py` fails
  if an entry's source drifted from `Examples/`, and `Slice63Tests`
  pins every entry's source, generated TLA+, check text, exit code,
  and explored-state count against the library's `compile`/`check`,
  so the page cannot show a result the current checker would not
  produce.
- Wasm feasibility (eighty-sixth slice, measured on the Linux
  VM, Swift 6.4.3): with the official Swift Wasm SDK
  (`swift-6.4.3-RELEASE_wasm`, 89 MB artifact bundle from
  download.swift.org, installed with `swift sdk install`),
  `swift build --swift-sdk swift-6.4.3-RELEASE_wasm --target
  TLASwift` builds the whole library for
  wasm32-unknown-wasip1 after three gates, all in the tree:
  threads off on WASI (`threadingAvailable`: the large-stack
  pipeline runs inline and the search stays serial, since a
  browser page cannot assume SharedArrayBuffer and GitHub
  Pages cannot send COOP/COEP), the SMT backend reporting
  the obligation unproven instead of spawning a solver
  process (`Process` does not exist on WASI), and two
  64-bit-Int assumptions made width-independent (the
  Fourier-Motzkin magnitude cap clamps to `Int.max`, the
  fingerprint seed multiplies in `Int64`). A spike executable
  calling `compile`/`check` on the bounded counter, the fair
  job, a violating bank, and a 200-term nested expression
  produced the host's verdicts under Node's WASI host
  (4 / 3 states exhausted, violation at 24, deep model
  exhausted), so the source-frontend surface is live-capable
  as-is. The blockers are size and build cost, not
  correctness: the release module is 71 MB (56 MB with
  `-Osize --strip-all`, ~20 MB gzipped; code ~20 MB and a
  ~38 MB data segment that is mostly Foundation's ICU data),
  against 5.4 MB / 1.6 MB gzipped for a stdlib-only hello
  world. Debug builds also overflow the default JS call
  stack in the recursive rewrite/evaluate paths (release
  frames fit; the linker stack size is set with
  `-Xlinker -z -Xlinker stack-size=8388608`). At the time,
  the `TLASwift` target also depended on the macro target,
  so any consumer build first compiled the SwiftSyntax
  macro plugin for the host (minutes, gigabytes) even for a
  source-only playground; the eighty-seventh slice split
  the declarations into their own product (`TLASwiftMacros`,
  re-exporting the core), so a core-only build -- host or
  Wasm, clean scratch -- compiles no SwiftSyntax at all
  (SwiftPM still fetches the checkout during resolution).
  Integration design, in order:
  (1) done, the macro-declaration split; (2) done in the
  eighty-eighth slice, the core's Foundation dependency:
  locks are a POSIX mutex (`CoreLock`, a no-op on
  single-threaded WASI), path trimming, string trimming
  and replacing, environment and executable lookup, and
  the JSON/Toolbox file corners are stdlib/POSIX
  equivalents in `Sources/TLASwift/Platform.swift`, and
  the two host-only facilities (worker threads, the SMT
  solver subprocess) import Foundation only behind
  `#if !os(WASI)`, so the Wasm build links no Foundation
  at all. Same spike, same flags (`-c release -Osize
  --strip-all`, linker stack size 8 MiB), measured on the
  Linux VM: 58,147,408 bytes -> 11,664,775 bytes, gzip -9
  20,425,702 -> 3,504,013 bytes, and the module still
  produces the host's verdicts under Node's WASI host
  (4 / 3 states exhausted, violation at 24, deep model
  exhausted). A source-frontend-only target split could
  shrink it further but is no longer needed to reach
  low-single-digit-MB gzipped; (3) done in the ninetieth
  slice: `Sources/tla-wasm` is the checker as a
  Foundation-free stdin/stdout filter (argv[1] = model
  file name, source on stdin, the CLI's exact output and
  exit code on stdout/stderr; the verdict rendering is
  the library's `renderCheckResult`, shared with the CLI
  so the two cannot drift), built by
  `website/build-playground-wasm.sh` (installs the pinned
  Swift 6.4.3 Wasm SDK if missing -- from
  download.swift.org with a pinned checksum, or a local
  bundle via `TLA_WASM_SDK_BUNDLE` -- then
  `-c release -Osize --strip-all`, linker stack 8 MiB;
  measured on the Linux VM: 11,673,046 bytes, 3,500,017
  gzipped) into `website/wasm/tla-playground.wasm`
  (gitignored). `build_site.py` copies it into `dist/`
  when present, with `website/playground-worker.js` (the
  Web Worker; compiled module cached, fresh instance per
  run) and `website/wasi-shim.js` (a dependency-free WASI
  preview1 host: args/stdin/stdout/stderr/clocks/random
  are real, filesystem and sockets report BADF/NOENT/
  NOSYS, the no-preopen surface). The pre-generated
  results stay as the no-JS/first-paint fallback, and
  `website/check-playground-wasm.mjs` pins the built
  module against `playground.json` -- every example's
  TLA+, check text, exit code, and state count, plus an
  edited model and an unparseable one -- running it
  through the same shim under Node, so what CI verifies
  is what the browser runs. What remains unverified is
  the browser itself (no browser run yet) and the GitHub
  workflows below.
- Bug showcase: `content/showcase.md` plus `showcase.json`, six
  classic bugs as broken/fixed pairs of shipped examples (negative
  balance, check-then-act race, lock-order deadlock, starvation
  without fairness, duplicate delivery, unbounded growth). Each
  broken twin shows its counterexample trace and exit code 1, each
  fixed twin its exhausted state space and exit code 0; twins that
  are playground examples deep-link into the playground
  (`playground.html#example=<file>`). Like the playground data,
  `showcase.json` is captured from real `tla` runs by
  `generate_showcase.py` (the deadlock pair with `-checkDeadlock`),
  `build_site.py` fails if a source drifted from `Examples/` or a
  twin's exit code is wrong, and `Slice64Tests` pins every pair
  against the library's `check`.
- CI builds the site on every push/PR (the `site` job in
  `.github/workflows/ci.yml`) and builds + pins the Wasm
  playground (the `wasm` job: setup-swift 6.4.3, the build
  script, the Node harness); `.github/workflows/pages.yml`
  does the same build and pin before deploying `website/dist`
  (module included) to GitHub Pages. Neither has run on
  GitHub yet — the repository does not exist there — and
  Pages needs enabling with "GitHub Actions" as the source.
- `dist/` is generated output and is gitignored; do not commit it.
