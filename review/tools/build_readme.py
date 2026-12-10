#!/usr/bin/env python3
"""Regenerate the generated parts of the README files from RANKING.md, catalog.tsv and the
review reports.

Root README.md: the blocks between `<!-- generated:NAME:begin -->` and
`<!-- generated:NAME:end -->` (overview, rank-bands, ranking, fields, review-status).  Everything
outside the markers is left alone.

Folder READMEs (results/<field>/, partials/, self-posed/, bijections-and-methods/): the Rank
cell and the row order of the entry table are refreshed from RANKING.md, and in the field
READMEs the block `also-in-field` (entries of that field filed in other folders) is rebuilt.

Usage (repository root):  python3 review/tools/build_readme.py
"""
import re
from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WITHHELD = 12  # drafts listed in WITHHELD-Q4-2026.md
FIELDS = [  # catalog field, results/ subfolder, display name
    ("Permutations, words and enumeration", "enumerative-combinatorics", "Permutations, Words & Enumeration"),
    ("Graphs, algorithms and games", "graphs-and-algorithms", "Graphs, Algorithms & Games"),
    ("Discrete geometry and tilings", "discrete-geometry-and-tilings", "Discrete Geometry & Tilings"),
    ("Posets, set systems and topology", "posets-and-topology", "Posets, Set Systems & Topology"),
    ("Number theory and additive combinatorics", "number-theory-and-additive", "Number Theory & Additive Combinatorics"),
    ("Algebra and coding", "algebra-and-coding", "Algebra & Coding"),
    ("Analysis, probability and optimization", "analysis-probability-and-optimization", "Analysis, Probability & Optimization"),
]
COLLECTIONS = [  # label, folder, note
    ("Deep multi-theorem projects", "projects", ""),
    ("Results on externally posed problems", "results", " <i>(7 field folders)</i>"),
    ("Requested proofs, bijections and algorithms", "bijections-and-methods", ""),
    ("Partial theorems", "partials", ""),
    ("Self-posed follow-ups", "self-posed", ""),
]
LEAN = ["🟡", "🟢", "✅"]


def front(p):
    t = p.read_text(encoding="utf8")
    m = re.match(r"---\n(.*?)\n---", t, re.S)
    return dict(l.split(":", 1) for l in m.group(1).split("\n") if ":" in l) if m else {}


def ranking():
    rows, band, names = [], 0, {}
    for l in (ROOT / "RANKING.md").read_text(encoding="utf8").split("\n"):
        m = re.match(r"## Band (\d+)", l)
        if m:
            band = int(m.group(1)); continue
        m = re.match(r"\| \d+ \| \[(.+?)\]\(#band-(\d+)\) \|", l)
        if m:
            names[int(m.group(2))] = m.group(1); continue
        if not band:
            continue
        c = [x.strip() for x in l.split("|")]
        if len(c) < 7 or not c[1].isdigit():
            continue
        m = re.match(r"\[\*\*(.+?)\*\*\]\(([^)]+)\)", c[4])
        rows.append(dict(band=band, rank=int(c[1]), id=c[2], title=m.group(1), path=m.group(2), icon=c[-2]))
    return rows, names


def short(i):
    return re.sub(r"^Wave ", "W", re.sub(r"^Audit ", "A·", i))


def block(text, name, body):
    a, z = f"<!-- generated:{name}:begin -->", f"<!-- generated:{name}:end -->"
    if a not in text or z not in text:
        raise SystemExit(f"missing {name} markers")
    return text[:text.index(a) + len(a)] + "\n" + "\n".join(body).rstrip("\n") + "\n" + text[text.index(z):]


def rank_bands(rows, names):
    """Count ranked contributions, including individual project groups."""
    table = [
        "<table>", "<thead>",
        '<tr><th rowspan="2" align="left">Rank band</th>'
        '<th rowspan="2">Contributions</th><th colspan="4">Lean status</th></tr>',
        "<tr><th>⬜</th><th>🟡</th><th>🟢</th><th>✅</th></tr>",
        "</thead>", "<tbody>",
    ]

    def append(label, entries):
        counts = [sum(r["icon"] == icon for r in entries) for icon in LEAN]
        cols = [len(entries) - sum(counts), *counts]
        cells = "".join(f'<td align="right">{n}</td>' for n in cols)
        table.append(f'<tr><td>{label}</td><td align="right"><b>{len(entries)}</b></td>{cells}</tr>')

    for band, name in sorted(names.items()):
        entries = [r for r in rows if r["band"] == band]
        append(f'<a href="RANKING.md#band-{band}">{band}. {escape(name)}</a>', entries)
    append("<b>All ranked contributions</b>", rows)
    return table + ["</tbody>", "</table>"]


def main():
    rows, names = ranking()
    lines = (ROOT / "catalog.tsv").read_text(encoding="utf8").split("\n")
    col = {h: i for i, h in enumerate(lines[0].split("\t"))}
    cat = [l.split("\t") for l in lines[1:] if l]
    field = {c[col["id"]]: c[col["field"]] for c in cat}
    rank = {r["id"]: r["rank"] for r in rows}
    first = {}
    for p in (ROOT / "review/reports").glob("*.md"):
        f = front(p); first[f["id"].strip()] = (f.get("verdict", "").split()[0], p.name)
    second = {front(p)["id"].strip() for p in (ROOT / "review/second-reads").glob("*.md")}

    def mark(i, prefix=""):
        if i not in first:
            return "–"
        v, name = first[i]
        s = "✓✓" if i in second else "✓"
        if v != "VERIFIED":
            s += {"VERIFIED-AFTER-REPAIR": " 🔧", "SCOPE-CHANGED": " ✂️", "GAP-OPEN": " ⚠️", "REFUTED": " ❌"}.get(v, " " + v)
        return f"[{s}]({prefix}review/reports/{name})"

    def fld(i):
        return field.get(i) or field.get(i[:2], "")

    # --- overview: one row per folder, Lean status as a four-column group
    def lean(sel):
        c = [sum(1 for r in sel if r[col["status"]] == x) for x in LEAN]
        return [len(sel) - sum(c)] + c

    O = ["<table>", "<thead>",
         '<tr><th rowspan="2" align="left">Collection</th><th rowspan="2" align="left">Folder / file</th>'
         '<th rowspan="2">Entries</th><th colspan="4">Lean status</th></tr>',
         "<tr><th>⬜</th><th>🟡</th><th>🟢</th><th>✅</th></tr>", "</thead>", "<tbody>"]

    def tr(label, link, text, count, nums):
        cells = "".join(f'<td align="right">{n}</td>' for n in nums)
        O.append(f'<tr><td>{label}</td><td><a href="{link}"><code>{text}</code></a></td>'
                 f'<td align="right"><b>{count}</b></td>{cells}</tr>')
    for label, folder, note in COLLECTIONS:
        sel = [r for r in cat if r[col["path"]].startswith(folder + "/")]
        tr(f"<b>{label}</b>{note}", f"{folder}/README.md", folder + "/", len(sel), lean(sel))
    standalone = sum(1 for r in cat if not r[col["path"]].startswith("projects/"))
    tr("<b>All public entries</b>", "catalog.tsv", "catalog.tsv",
       f"{len(cat) - standalone} projects + {standalone} standalone", lean(cat))
    tr("<b>Withheld Q4-2026 preprints</b> <i>(SHA-256 hash only)</i>", "WITHHELD-Q4-2026.md",
       "WITHHELD-Q4-2026.md", f"{WITHHELD} <i>(withheld)</i>", ["–"] * 4)
    O += ["</tbody>", "</table>"]

    # --- compact ranking: one table, band names as separator rows
    R = ["| Result | ID | St. | Rev. |", "|---|---|:---:|:---:|"]
    for b in sorted(names):
        rs = [r for r in rows if r["band"] == b]
        R.append(f"| **Band {b} · {names[b]}** ({len(rs)}) | | | |")
        R += [f"| **{r['rank']}.** [{r['title']}]({r['path']}) | {short(r['id'])} | {r['icon']} | {mark(r['id'])} |" for r in rs]

    # --- fields
    F = ["| Field | Field page | Results | Methods | Partials | Self-posed | Project groups | All |",
         "|---|---|---:|---:|---:|---:|---:|---:|"]
    tot = [0] * 6
    for f, folder, disp in FIELDS:
        ids = [r for r in rows if fld(r["id"]) == f]
        def n(pre):
            return sum(1 for r in ids if r["path"].startswith(pre))
        c = [n("results/"), n("bijections-and-methods/"), n("partials/"), n("self-posed/"), n("projects/"), len(ids)]
        tot = [a + b for a, b in zip(tot, c)]
        F.append(f"| **{disp}** | [`results/{folder}/`](results/{folder}/README.md) | " + " | ".join(map(str, c)) + " |")
    F.append("| **Total** | | " + " | ".join(f"**{x}**" for x in tot) + " |")

    # --- review status
    done = sum(1 for r in rows if r["id"] in first)
    S = [f"**{done} of {len(rows)}** ranked contributions have had a line-by-line first read in the "
         f"December 2026 verification campaign, and **{sum(1 for r in rows if r['id'] in second)}** "
         "of those a second read. Everything else has only had the pre-release screen.",
         "", "| Band | Entries | First read | Second read |", "|---|---:|---:|---:|"]
    for b in sorted(names):
        rs = [r for r in rows if r["band"] == b]
        S.append(f"| {b}. {names[b]} | {len(rs)} | {sum(1 for r in rs if r['id'] in first)} | "
                 f"{sum(1 for r in rs if r['id'] in second)} |")
    verdicts = {}
    for v, _ in first.values():
        verdicts[v] = verdicts.get(v, 0) + 1
    S += ["", "First-read verdicts so far: " + ", ".join(
        f"{n} `{v}`" for v, n in sorted(verdicts.items(), key=lambda x: -x[1])) + ". "
        "Details, evidence and limitations: [`review/LEDGER.md`](review/LEDGER.md)."]

    p = ROOT / "README.md"
    t = p.read_text(encoding="utf8")
    for name, body in (("overview", O), ("rank-bands", rank_bands(rows, names)),
                       ("ranking", R), ("fields", F), ("review-status", S)):
        t = block(t, name, body)
    p.write_text(t, encoding="utf8")

    # --- folder READMEs: rank cell and row order; field pages: entries filed elsewhere
    row = re.compile(r"^\| \d+ \| (\[\*\*([^*]+)\*\*\].*)$")
    folders = [ROOT / "partials/README.md", ROOT / "self-posed/README.md", ROOT / "bijections-and-methods/README.md"]
    folders += [ROOT / "results" / folder / "README.md" for _, folder, _ in FIELDS]
    for q in folders:
        L = q.read_text(encoding="utf8").split("\n")
        ent = sorted(((rank[m.group(2)], m.group(2), m.group(1)) for m in map(row.match, L) if m))
        out, placed = [], False
        for l in L:
            if row.match(l):
                if not placed:
                    out += [f"| {r} | {rest}" for r, _, rest in ent]; placed = True
                continue
            out.append(l)
        t = "\n".join(out)
        for f, folder, disp in FIELDS:
            if q.parent.name == folder and "generated:also-in-field:begin" in t:
                other = [r for r in rows if fld(r["id"]) == f and not r["path"].startswith(f"results/{folder}/")]
                B = ["| Rank | ID | Result | Folder | Status | Review |", "|---:|---|---|---|:---:|:---:|"]
                B += [f"| {r['rank']} | {r['id']} | [{r['title']}](../../{r['path']}) | `{r['path'].split('/')[0]}/` | "
                      f"{r['icon']} | {mark(r['id'], '../../')} |" for r in other]
                t = block(t, "also-in-field", B)
        q.write_text(t, encoding="utf8")
    print(f"README blocks rebuilt: {done}/{len(rows)} first reads; {len(folders)} folder tables refreshed")


if __name__ == "__main__":
    main()
