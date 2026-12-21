# tla-swift website

Static documentation site, modelled on the tla-ts website's docs
section (the original is a React/Vite app with a playground and bug
showcase; this is the dependency-free equivalent for now).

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
- CI builds the site on every push/PR (the `site` job in
  `.github/workflows/ci.yml`); `.github/workflows/pages.yml` deploys
  `website/dist` to GitHub Pages. Neither has run on GitHub yet —
  the repository does not exist there — and Pages needs enabling
  with "GitHub Actions" as the source.
- `dist/` is generated output and is gitignored; do not commit it.
