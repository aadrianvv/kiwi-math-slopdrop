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


def public_id(row):
    """Chapter aliases take precedence in reading views. R keys remain in the data."""
    return row["project_part"] or row["id"].replace("Wave ", "W").replace("Audit ", "A.")


def sign(row):
    return row["rank"] + ("=" if int(row["tie_size"]) > 1 else ".")


def report_mark(row, prefix):
    if row["review"] == "PENDING":
        return "-"
    extra = {"VERIFIED": "", "VERIFIED-AFTER-REPAIR": "🔧", "SCOPE-CHANGED": "✂️",
             "GAP-OPEN": "⚠️", "REFUTED": "❌"}[row["review"]]
    report = prefix + "review/reports/" + row["report"].rsplit("/", 1)[-1]
    return f"[✓]({report})" + ("<br>" + extra if extra else "")


def row_link(row, prefix):
    return row["source"] if row["review"] == "PENDING" else prefix + row["proposed_path"]


def table_row(row, prefix="", detail=""):
    title = re.sub(r"([\[\]|])", r"\\\1", row["contribution"])
    if detail:
        title = f"**{title}**"
    result = f"**{sign(row)}** [{title}]({row_link(row, prefix)})"
    if detail:
        result += " — " + detail.replace("|", r"\|")
    return f"| {result} | {public_id(row)} | {row['status']} | {report_mark(row, prefix)} |"


HEAD = ["| Result | ID | St. | Rev. |", "|---|---|:---:|:---:|"]
STATUS = {"⬜", "⚙️", "🖥️", *LEAN}


def public_text(text, by_id):
    return re.sub(r"\bR\d{3}\b", lambda m: public_id(by_id[m[0]]), text)


def ranking_table(rows, prefix="", anchors=False):
    lines = HEAD.copy()
    for tier, group in groupby(rows, lambda r: r["tier"]):
        entries = list(group)
        heading = f"T{tier}. {entries[0]['tier_name']}"
        anchor = heading.lower().replace(".", "").replace(" ", "-")
        tag = f'<a name="{anchor}"></a>' if anchors else ""
        lines.append(f"| {tag}**Tier {tier}. {entries[0]['tier_name']}** ({len(entries)}) | | | |")
        for r in entries:
            lines.append(table_row(r, prefix))
    return lines


def tier_summary(rows):
    table = [
        "<table>", "<thead>",
        '<tr><th rowspan="2" align="left">Rank tier</th><th rowspan="2">Entries</th>'
        '<th colspan="4">Lean status</th></tr>',
        "<tr><th>⬜</th><th>🟡</th><th>🟢</th><th>✅</th></tr>",
        "</thead>", "<tbody>",
    ]

    def append(label, entries):
        counts = Counter(r["status"] for r in entries)
        badges = [counts[icon] for icon in LEAN]
        cells = "".join(f'<td align="right">{n}</td>' for n in [len(entries) - sum(badges), *badges])
        table.append(f'<tr><td>{label}</td><td align="right"><b>{len(entries)}</b></td>{cells}</tr>')

    for tier, group in groupby(rows, lambda r: r["tier"]):
        entries = list(group)
        name = entries[0]["tier_name"]
        anchor = name.lower().replace(" ", "-")
        label = name.replace(" ", "&nbsp;")
        append(f'<a href="#t{tier}-{anchor}">{tier}.&nbsp;{label}</a>', entries)
    append("<b>Total</b>", rows)
    return table + ["</tbody>", "</table>"]


def write_index(folder, slug, heading, introduction, entries):
    dest = ROOT / "integration" / folder
    dest.mkdir(exist_ok=True)
    lines = [f"# {heading}", "",
             "[Overview](../../README.md) | [Ranking](../RANKING.md) | [Projects](../PROJECTS.md) | "
             "[Fields](../../README.md#results-by-field)", "", introduction, "",
             "**St.** shows proof status. **Rev.** links to an AI review where available. "
             "A dash means pending. [Key](../../README.md#reading-the-tables)", ""]
    lines += ranking_table(entries, "../../")
    (dest / f"{slug}.md").write_text("\n".join(lines) + "\n", encoding="utf8")


def detailed_ranking(rows):
    path = ROOT / "integration/RANKING.md"
    text = path.read_text(encoding="utf8")
    by_id = {r["id"]: r for r in rows}
    tiers = ["| First rank | Tier | Entries |", "|---:|---|---:|"]
    lines = []
    for tier, group in groupby(rows, lambda r: r["tier"]):
        entries = list(group)
        tiers.append(f"| {entries[0]['rank']} | [**{tier}. {entries[0]['tier_name']}**](#tier-{tier}) | {len(entries)} |")
        lines += [f"## Tier {tier}", "", f"**{entries[0]['tier_name']}** — {len(entries)} contributions "
                  " | [Back to tiers](#tiers)", "", *HEAD]
        for r in entries:
            detail = public_text(r["editorial_note"] or r["scope"], by_id)
            related = r["related_id"]
            if related:
                other = by_id[related]
                detail += f" [See {public_id(other)}]({row_link(other, '../')})."
            lines.append(table_row(r, "../", detail))
        lines.append("")
    tiers.append(f"| | **Total** | **{len(rows)}** |")
    text = block(text, "tiers", tiers)
    path.write_text(block(text, "details", lines), encoding="utf8")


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

    if len({public_id(r) for r in rows}) != len(rows):
        raise ValueError("Duplicate public ID")
    for r in rows:
        if r["status"] not in STATUS or bool(r["report"]) != (r["review"] != "PENDING"):
            raise ValueError(f"Check proof status and review for {r['id']}")

    overview = [
        "<table>", "<thead>",
        '<tr><th rowspan="2" align="left">Collection</th><th colspan="3">Catalog entries</th>'
        '<th rowspan="2">Ranked</th></tr>',
        "<tr><th>Original</th><th>Added</th><th>Total</th></tr>", "</thead>", "<tbody>",
    ]
    for label, shelf in COLLECTIONS + [("Total", "")]:
        selected = [r for r in rows if not shelf or r["shelf"] == shelf]
        original = {r["catalog_id"] for r in selected if r["prior_main_rank"]}
        all_ids = {r["catalog_id"] for r in selected}
        href = {"projects": "#project-ranking", "": "#all-results-by-rank"}.get(shelf, f"{shelf}/README.md")
        overview.append(f'<tr><td><a href="{href}"><b>{label}</b></a></td>'
                        f'<td align="right">{len(original)}</td><td align="right">{len(all_ids - original)}</td>'
                        f'<td align="right"><b>{len(all_ids)}</b></td><td align="right">{len(selected)}</td></tr>')
    overview += ["</tbody>", "</table>"]
    tiers = tier_summary(rows)
    ranking = ranking_table(rows, anchors=True)
    detailed_ranking(rows)

    fields = ["| Field | Results | Methods | Partials | Self-posed | Project groups | Total |",
              "|---|---:|---:|---:|---:|---:|---:|"]
    for field, folder, title in FIELDS + [("", "", "**Total**")]:
        entries = [r for r in rows if not field or r["field"] == field]
        counts = Counter(r["shelf"] for r in entries)
        name = f"[**{title}**](integration/fields/{folder}.md)" if field else title
        if field:
            intro = (f"**{len(entries)} contributions** including {counts['projects']} project chapters. "
                     f"[Original field index](../../results/{folder}/README.md)")
            write_index("fields", folder, title, intro, entries)
        fields.append(f"| {name} | {counts['results']} | {counts['bijections-and-methods']} | "
                      f"{counts['partials']} | {counts['self-posed']} | {counts['projects']} | **{len(entries)}** |")

    projects = ["| Project | ID | Chapters | Highest rank |", "|---|---|---:|---:|"]
    order = (ROOT / "integration/PROJECTS.md").read_text(encoding="utf8")
    with (ROOT / "catalog.tsv").open(encoding="utf8") as catalog:
        legacy = {r["id"]: r["path"] for r in csv.DictReader(catalog, delimiter="\t")}
    seen = set()
    for line in order.splitlines():
        if not re.match(r"^\| \d+=? \| \[P\d+\]", line):
            continue
        rank, project, name, size, highest, reason = line.strip("|").strip().split(" | ")
        key = project.split("]")[0][1:]
        title = name.split("]")[0].strip("[*")
        entries = [r for r in rows if r["catalog_id"] == key]
        if (not entries or key in seen or int(size) != len(entries)
                or highest.split("]")[0][1:] != public_id(entries[0])):
            raise ValueError(f"Check project row for {key}")
        seen.add(key)
        intro = f"**Project rank {rank}** — {size} chapters.\n\n{reason}"
        if key in legacy:
            intro += f"\n\n[Original project guide](../../{legacy[key]})"
        write_index("projects", key, f"{key}. {title}", intro, entries)
        first = entries[0]
        dest = f"integration/projects/{key}.md"
        rank_label = rank if rank.endswith("=") else rank + "."
        link = f"[{public_id(first)}]({row_link(first, '')}) (#{sign(first).rstrip('.')})"
        projects.append(f"| **{rank_label}** [**{title}**]({dest}) | [{key}]({dest}) | "
                        f"{size} | {link} |")
    if seen != {r["catalog_id"] for r in rows if r["shelf"] == "projects"}:
        raise ValueError("Project index does not match the ranking")

    counts = Counter(r["review"] for r in rows)
    review = [" | ".join(f"**{n}** {name}" for name, n in counts.most_common() if name != "PENDING")]
    path = ROOT / "README.md"
    text = path.read_text(encoding="utf8")
    for name, body in (("overview", overview), ("rank-bands", tiers), ("ranking", ranking),
                       ("fields", fields), ("projects", projects), ("review-status", review)):
        text = block(text, name, body)
    path.write_text(text, encoding="utf8")
    print(f"Combined README rebuilt with {len(rows)} contributions and {len(seen)} projects")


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
