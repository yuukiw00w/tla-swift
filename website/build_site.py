#!/usr/bin/env python3
"""Build the tla-swift static site. No dependencies beyond python3.

Reads website/content/*.md, embeds shipped examples where a page
says {{example:Name.swift}} (so the site cannot drift from
Examples/), renders a small Markdown subset to HTML, checks that
every internal link resolves, and writes website/dist/ plus an
llms.txt concatenating the Markdown sources. Fails loudly on a
missing example or a broken internal link.

Usage: python3 website/build_site.py [--out DIR]
"""

import html
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CONTENT = ROOT / "website" / "content"
EXAMPLES = ROOT / "Examples"

# Navigation order; every content page must be listed here.
PAGES = [
    ("index", "Overview"),
    ("quickstart", "Quickstart"),
    ("frontends", "Frontends"),
    ("tags", "Tags"),
    ("cli", "CLI"),
    ("conformance", "Conformance"),
    ("design", "Design"),
]

CSS = """
:root { color-scheme: light dark; }
body { font-family: -apple-system, "Segoe UI", Roboto, sans-serif;
       line-height: 1.6; margin: 0 auto; max-width: 46rem;
       padding: 1rem 1.25rem 4rem; }
nav { display: flex; flex-wrap: wrap; gap: 0.9rem; padding: 0.8rem 0;
      border-bottom: 1px solid #8884; margin-bottom: 1.5rem; }
nav a { text-decoration: none; }
nav a[aria-current] { font-weight: 700; text-decoration: underline; }
pre { overflow-x: auto; padding: 0.9rem 1rem; border-radius: 0.5rem;
      background: #8882; }
code { font-family: ui-monospace, SFMono-Regular, Menlo, monospace;
       font-size: 0.92em; }
table { border-collapse: collapse; }
th, td { border: 1px solid #8886; padding: 0.35rem 0.7rem;
         text-align: left; }
footer { margin-top: 3rem; border-top: 1px solid #8884;
         padding-top: 0.8rem; font-size: 0.9em; opacity: 0.8; }
"""


def fail(message):
    print(f"build_site: error: {message}", file=sys.stderr)
    sys.exit(1)


def inline(text):
    """Render inline Markdown: code spans, bold, links. Escape first."""
    parts = re.split(r"(`[^`]+`)", text)
    out = []
    for part in parts:
        if part.startswith("`") and part.endswith("`") and len(part) > 2:
            out.append(f"<code>{html.escape(part[1:-1])}</code>")
            continue
        part = html.escape(part)
        part = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", part)
        part = re.sub(
            r"\[([^\]]+)\]\(([^)]+)\)",
            lambda m: f'<a href="{m.group(2)}">{m.group(1)}</a>',
            part,
        )
        out.append(part)
    return "".join(out)


def render_markdown(text):
    lines = text.split("\n")
    out, i = [], 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("```"):
            block = []
            i += 1
            while i < len(lines) and not lines[i].startswith("```"):
                block.append(lines[i])
                i += 1
            i += 1  # closing fence
            out.append(f"<pre><code>{html.escape(chr(10).join(block))}\n</code></pre>")
        elif re.match(r"#{1,3} ", line):
            level = len(line) - len(line.lstrip("#"))
            heading = line[level + 1:].strip()
            slug = re.sub(r"[^a-z0-9]+", "-", heading.lower()).strip("-")
            out.append(f'<h{level} id="{slug}">{inline(heading)}</h{level}>')
            i += 1
        elif line.startswith("|"):
            rows = []
            while i < len(lines) and lines[i].startswith("|"):
                rows.append([c.strip() for c in lines[i].strip("|").split("|")])
                i += 1
            head, body = rows[0], rows[2:]  # rows[1] is the --- rule
            cells = "".join(f"<th>{inline(c)}</th>" for c in head)
            trs = "".join(
                "<tr>" + "".join(f"<td>{inline(c)}</td>" for c in row) + "</tr>"
                for row in body
            )
            out.append(f"<table><thead><tr>{cells}</tr></thead>"
                       f"<tbody>{trs}</tbody></table>")
        elif re.match(r"- ", line):
            items = []
            while i < len(lines) and (lines[i].startswith("- ")
                                      or lines[i].startswith("  ")):
                if lines[i].startswith("- "):
                    items.append(lines[i][2:])
                else:
                    items[-1] += " " + lines[i].strip()
                i += 1
            lis = "".join(f"<li>{inline(item)}</li>" for item in items)
            out.append(f"<ul>{lis}</ul>")
        elif line.strip() == "":
            i += 1
        else:
            paragraph = [line.strip()]
            i += 1
            while i < len(lines) and lines[i].strip() != "" \
                    and not re.match(r"(#{1,3} |```|- |\||\{\{example:)", lines[i]):
                paragraph.append(lines[i].strip())
                i += 1
            out.append(f"<p>{inline(' '.join(paragraph))}</p>")
    return "\n".join(out)


def embed_examples(name, text):
    def replace(match):
        example = EXAMPLES / match.group(1)
        if not example.is_file():
            fail(f"{name}.md embeds missing Examples/{match.group(1)}")
        source = example.read_text(encoding="utf-8").rstrip("\n")
        return f"```swift\n{source}\n```"
    return re.sub(r"\{\{example:([A-Za-z0-9._-]+)\}\}", replace, text)


def check_links(sources):
    known = {f"{slug}.html" for slug, _ in PAGES}
    for slug, text in sources.items():
        for target in re.findall(r"\]\(([a-z0-9-]+\.html)(?:#[a-z0-9-]+)?\)", text):
            if target not in known:
                fail(f"{slug}.md links to missing page {target}")


def page_html(slug, title, body):
    nav = "\n".join(
        f'<a href="{s}.html"'
        + (' aria-current="page"' if s == slug else "")
        + f">{label}</a>"
        for s, label in PAGES
    )
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)} · tla-swift</title>
<meta name="description" content="Formally verify Swift code with TLA+.">
<style>{CSS}</style>
</head>
<body>
<nav>
{nav}
</nav>
<main>
{body}
</main>
<footer>tla-swift — formally verify Swift code with TLA+.
Modelled on <a href="https://github.com/aidenybai/tla-ts">tla-ts</a>. MIT.</footer>
</body>
</html>
"""


def main():
    out_dir = ROOT / "website" / "dist"
    if "--out" in sys.argv:
        out_dir = Path(sys.argv[sys.argv.index("--out") + 1])

    on_disk = {p.stem for p in CONTENT.glob("*.md")}
    listed = {slug for slug, _ in PAGES}
    if on_disk != listed:
        fail(f"content pages {sorted(on_disk)} != navigation {sorted(listed)}")

    sources = {slug: (CONTENT / f"{slug}.md").read_text(encoding="utf-8")
               for slug, _ in PAGES}
    check_links(sources)

    out_dir.mkdir(parents=True, exist_ok=True)
    for slug, label in PAGES:
        text = embed_examples(slug, sources[slug])
        title = "tla-swift" if slug == "index" else label
        (out_dir / f"{slug}.html").write_text(
            page_html(slug, title, render_markdown(text)), encoding="utf-8")

    llms = "\n\n".join(
        embed_examples(slug, sources[slug]).strip() for slug, _ in PAGES)
    (out_dir / "llms.txt").write_text(llms + "\n", encoding="utf-8")
    print(f"built {len(PAGES)} pages + llms.txt into {out_dir}")


if __name__ == "__main__":
    main()
