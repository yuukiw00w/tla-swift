# tla-swift website

Static documentation site, modelled on the tla-ts website's docs
section (the original is a React/Vite app with a playground and bug
showcase; this is the dependency-free equivalent, with static
versions of both).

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
- Playground: `content/playground.md` plus `playground.json`, a
  static example browser. Pick one of eight shipped examples, read
  and edit its Swift source, and see the generated TLA+ and the
  check result (verdict, exit code, explored states, counterexample
  trace). Editing marks those outputs stale — they describe the
  unedited example — and the page offers reset, download of the
  edited model, and copying the `swift run tla ...` command, so the
  honest path from an edit to a verdict is one local run. A
  `#example=<file>` hash deep-links an example; without JavaScript
  the first example renders statically.
  Why static instead of a live Wasm playground: compiling the
  checker to WebAssembly needs a Swift Wasm SDK build of a library
  that uses Foundation threading (a dedicated large-stack thread),
  subprocesses for the SMT backend, and a SwiftSyntax macro plugin.
  None of that maps onto a dependency-free static page without a
  porting effort of its own, so for now the results are
  pre-generated instead. `playground.json` is captured from real
  `tla` runs by `generate_playground.py` (`swift build` first, then
  `python3 website/generate_playground.py`); `build_site.py` fails
  if an entry's source drifted from `Examples/`, and `Slice63Tests`
  pins every entry's source, generated TLA+, check text, exit code,
  and explored-state count against the library's `compile`/`check`,
  so the page cannot show a result the current checker would not
  produce.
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
  `.github/workflows/ci.yml`); `.github/workflows/pages.yml` deploys
  `website/dist` to GitHub Pages. Neither has run on GitHub yet —
  the repository does not exist there — and Pages needs enabling
  with "GitHub Actions" as the source.
- `dist/` is generated output and is gitignored; do not commit it.
