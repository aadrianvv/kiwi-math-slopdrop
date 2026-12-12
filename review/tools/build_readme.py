#!/usr/bin/env python3
"""Build the combined README from integration/ranking.tsv and integration/PROJECTS.md.

The original folder indexes still use RANKING.md, catalog.tsv and the review reports.
Run python3 review/tools/build_readme.py from the repository root.
"""
import csv
import re
from collections import Counter
from itertools import groupby
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FIELDS = [  # catalog field, results/ subfolder, display name
    ("Permutations, words and enumeration", "enumerative-combinatorics", "Permutations, Words & Enumeration"),
    ("Graphs, algorithms and games", "graphs-and-algorithms", "Graphs, Algorithms & Games"),
    ("Discrete geometry and tilings", "discrete-geometry-and-tilings", "Discrete Geometry & Tilings"),
    ("Posets, set systems and topology", "posets-and-topology", "Posets, Set Systems & Topology"),
    ("Number theory and additive combinatorics", "number-theory-and-additive", "Number Theory & Additive Combinatorics"),
    ("Algebra and coding", "algebra-and-coding", "Algebra & Coding"),
    ("Analysis, probability and optimization", "analysis-probability-and-optimization", "Analysis, Probability & Optimization"),
]
COLLECTIONS = [  # label, folder
    ("Deep multi-theorem projects", "projects"),
    ("Results on externally posed problems", "results"),
    ("Requested proofs, bijections and algorithms", "bijections-and-methods"),
    ("Partial theorems", "partials"),
    ("Self-posed follow-ups", "self-posed"),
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


def block(text, name, body):
    a, z = f"<!-- generated:{name}:begin -->", f"<!-- generated:{name}:end -->"
    if a not in text or z not in text:
        raise SystemExit(f"missing {name} markers")
    return text[:text.index(a) + len(a)] + "\n" + "\n".join(body).rstrip("\n") + "\n" + text[text.index(z):]


def combined_overview():
    """Render the integration snapshot. A project can contain rows from both campaigns."""
    with (ROOT / "integration/ranking.tsv").open(encoding="utf8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    if not rows or any(not r["id"] for r in rows) or len({r["id"] for r in rows}) != len(rows):
        raise ValueError("Missing or duplicate contribution IDs")
    if {r["field"] for r in rows} != {field for field, _, _ in FIELDS}:
        raise ValueError("Check field names against the integration ranking")
    if {r["shelf"] for r in rows} != {shelf for _, shelf in COLLECTIONS}:
        raise ValueError("Check collection names against the integration ranking")
    for subset, rank, size in ((rows, "rank", "tie_size"),
                               ([r for r in rows if r["research_only_rank"]],
                                "research_only_rank", "research_tie_size")):
        offset = 1
        for key, group in groupby(subset, lambda r: int(r[rank])):
            tied = list(group)
            if (key != offset or len(tied) > 6 or len({r["tier"] for r in tied}) != 1
                    or any(int(r[size]) != len(tied) for r in tied)):
                raise ValueError(f"Invalid {rank} at position {offset}")
            offset += len(tied)

    def pending(entries):
        return sum(r["review"] == "PENDING" for r in entries)

    def sign(r):
        return r["rank"] + ("=" if int(r["tie_size"]) > 1 else "")

    overview = ["| Collection | Original records | Added records | Combined records | Ranked contributions |",
                "|---|---:|---:|---:|---:|"]
    for label, shelf in COLLECTIONS + [("**Total**", "")]:
        selected = [r for r in rows if not shelf or r["shelf"] == shelf]
        original = {r["catalog_id"] for r in selected if r["prior_main_rank"]}
        all_ids = {r["catalog_id"] for r in selected}
        overview.append(f"| {label} | {len(original)} | {len(all_ids - original)} | {len(all_ids)} | {len(selected)} |")

    tiers = ["| Tier | Places | Rows | Pending review | No Lean | 🟡 | 🟢 | ✅ |",
             "|---|---:|---:|---:|---:|---:|---:|---:|"]
    ranking = []
    position = 1
    for tier, group in groupby(rows, lambda r: r["tier"]):
        entries = list(group)
        heading = f"T{tier}. {entries[0]['tier_name']}"
        anchor = heading.lower().replace(".", "").replace(" ", "-")
        end = position + len(entries) - 1
        tiers.append(tier_line(f"[{heading}](#{anchor})", f"{position}–{end}", entries))
        position = end + 1
        ranking += [f"### {heading}", "", "| Rank | Contribution | ID | Status | Review |",
                    "|---:|---|---|:---:|---|"]
        for r in entries:
            title = re.sub(r"([\[\]|])", r"\\\1", r["contribution"])
            label = r["id"] + (" · " + r["project_part"] if r["project_part"] else "")
            if r["review"] == "PENDING":
                path, status, report = r["source"], "—", "Pending"
            else:
                path, status = r["proposed_path"], r["status"]
                verdict = {"VERIFIED": "Reviewed", "VERIFIED-AFTER-REPAIR": "Repaired",
                           "SCOPE-CHANGED": "Revised scope", "GAP-OPEN": "⚠ Open gap",
                           "REFUTED": "⚠ Refuted claims"}[r["review"]]
                report = f"[{verdict}](review/reports/{r['report'].rsplit('/', 1)[-1]})"
            ranking.append(f"| {sign(r)} | [{title}]({path}) | {label} | {status} | {report} |")
        ranking.append("")
    tiers.append(tier_line("**Total**", f"1–{len(rows)}", rows))

    fields = ["| Field | Results | Methods | Partials | Self-posed | Project groups | Total |",
              "|---|---:|---:|---:|---:|---:|---:|"]
    for field, folder, title in FIELDS + [("", "", "**Total**")]:
        counts = Counter(r["shelf"] for r in rows if not field or r["field"] == field)
        name = f"[{title}](results/{folder}/README.md)" if field else title
        fields.append(f"| {name} | {counts['results']} | {counts['bijections-and-methods']} | "
                      f"{counts['partials']} | {counts['self-posed']} | {counts['projects']} | {sum(counts.values())} |")

    projects = ["| Rank | ID | Project | Rows | Pending review | Highest contribution |",
                "|---:|---|---|---:|---:|---|"]
    order = (ROOT / "integration/PROJECTS.md").read_text(encoding="utf8")
    seen = set()
    for rank, key, title in re.findall(r"^\| (\d+=?) \| (P\d+) \| ([^|]+) \|", order, re.M):
        entries = [r for r in rows if r["catalog_id"] == key]
        if not entries or key in seen:
            raise ValueError(f"Missing or duplicate project {key}")
        seen.add(key)
        first = entries[0]
        link = f"[{first['id']}]({first['source']}) · {sign(first)}"
        projects.append(f"| {rank} | {key} | {title} | {len(entries)} | {pending(entries)} | {link} |")
    if seen != {r["catalog_id"] for r in rows if r["shelf"] == "projects"}:
        raise ValueError("Project index does not match the ranking")

    counts = Counter(r["review"] for r in rows)
    review = ["| Repository review | Contributions |", "|---|---:|"]
    review.extend(f"| {name} | {n} |" for name, n in counts.most_common())
    path = ROOT / "README.md"
    text = path.read_text(encoding="utf8")
    for name, body in (("overview", overview), ("rank-bands", tiers), ("ranking", ranking),
                       ("fields", fields), ("projects", projects), ("review-status", review)):
        text = block(text, name, body)
    path.write_text(text, encoding="utf8")
    print(f"Combined README rebuilt with {len(rows)} contributions and {len(seen)} projects")


def tier_line(label, places, entries):
    counts = Counter(r["status"] for r in entries)
    partial, assisted, full = (counts[icon] for icon in LEAN)
    no_lean = len(entries) - partial - assisted - full
    pending = sum(r["review"] == "PENDING" for r in entries)
    return f"| {label} | {places} | {len(entries)} | {pending} | {no_lean} | {partial} | {assisted} | {full} |"


def main():
    rows, _ = ranking()
    lines = (ROOT / "catalog.tsv").read_text(encoding="utf8").split("\n")
    col = {h: i for i, h in enumerate(lines[0].split("\t"))}
    cat = [l.split("\t") for l in lines[1:] if l]
    field = {c[col["id"]]: c[col["field"]] for c in cat}
    rank = {r["id"]: r["rank"] for r in rows}
    first = {}
    for p in (ROOT / "review/reports").glob("*.md"):
        f = front(p); first[f["id"].strip()] = (f.get("verdict", "").split()[0], p.name)

    def mark(i, prefix=""):
        if i not in first:
            return "–"
        v, name = first[i]
        s = "✓"
        if v != "VERIFIED":
            s += {"VERIFIED-AFTER-REPAIR": " 🔧", "SCOPE-CHANGED": " ✂️", "GAP-OPEN": " ⚠️", "REFUTED": " ❌"}.get(v, " " + v)
        return f"[{s}]({prefix}review/reports/{name})"

    def fld(i):
        return field.get(i) or field.get(i[:2], "")

    combined_overview()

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
    print(f"Original folder indexes refreshed: {len(folders)}")


if __name__ == "__main__":
    main()
