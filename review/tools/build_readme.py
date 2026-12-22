#!/usr/bin/env python3
"""Build the ranking, project guides, field and shelf indexes and root README."""
import csv
import posixpath
import re
from collections import Counter
from itertools import groupby
from pathlib import Path
from urllib.parse import unquote

from check_links import links
from build_subjects import SUBJECTS, build_subject_pages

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


def records(name):
    with (ROOT / name).open(encoding="utf8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))


def put(name, lines):
    path = ROOT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines).rstrip() + "\n", encoding="utf8")


def block(text, name, body):
    a, z = f"<!-- generated:{name}:begin -->", f"<!-- generated:{name}:end -->"
    if a not in text or z not in text:
        raise SystemExit(f"missing {name} markers")
    return text[:text.index(a) + len(a)] + "\n" + "\n".join(body).rstrip("\n") + "\n" + text[text.index(z):]


def public_id(row):
    """Chapter aliases take precedence in reading views. Stable keys remain in the data."""
    return row["project_part"] or row["id"].replace("Wave ", "W").replace("Audit ", "A.")


DRAFT_NOTICE = "> **Research draft.** Not independently reviewed. No claim of priority or formal verification."


def check_draft(row):
    """Blank review fields are reserved for explicitly marked lower-tier drafts."""
    draft = row["review"] == ""
    prefix = "Partial draft: " if row["coverage"] == "partial" else "Draft: "
    marked = row["contribution"].startswith(("Draft: ", "Partial draft: "))
    if draft != marked:
        raise ValueError(f"Inconsistent draft label for {row['id']}")
    if not draft:
        return
    if (row["report"] or row["novelty"] or int(row["tier"]) <= 4
            or row["status"] not in {"⬜", "⚙️", "🖥️"}
            or not row["contribution"].startswith(prefix)):
        raise ValueError(f"Invalid draft scope or review for {row['id']}")
    path = ROOT / row["path"]
    if (not path.is_relative_to(ROOT) or path.resolve() != path
            or not path.is_file() or not re.match(r"^# [^\n]+\n\n" + re.escape(DRAFT_NOTICE) + r"\n",
                                                   path.read_text(encoding="utf8"))):
        raise ValueError(f"Missing draft notice for {row['id']}")


def ranking_with_novelty():
    """Match published assessments by ID and manuscript, independent of proof verdicts."""
    rows = records("integration/ranking.tsv")
    notes = (ROOT / "review/PRIOR-WORK.md").read_text(encoding="utf8")
    assessments = {}
    pattern = r'<a name="(novelty-[a-z0-9-]+)"></a>\[([^\]]+)\]\(\.\./([^)]+)\)'
    for anchor, code, path in re.findall(pattern, notes):
        if code in assessments or anchor != "novelty-" + code.lower().replace(".", "-"):
            raise ValueError(f"Duplicate or mismatched novelty anchor for {code}")
        assessments[code] = (path, f"review/PRIOR-WORK.md#{anchor}")
    for row in rows:
        code = public_id(row)
        row["novelty"] = ""
        if code in assessments:
            path, link = assessments[code]
            if path != row["path"]:
                raise ValueError(f"Novelty assessment refers to another manuscript for {code}")
            row["novelty"] = link
        check_draft(row)
        if row["report"]:
            report = (ROOT / row["report"]).read_text(encoding="utf8")
            section = report.partition("\n## 5. Prior work\n")[2].split("\n## ", 1)[0].strip()
            if section:
                row["novelty"] = row["report"] + "#5-prior-work"
    return rows


def novelty_mark(row, prefix):
    return f"[✓]({prefix}{row['novelty']})" if row["novelty"] else "-"


def row_link(row, prefix):
    return prefix + row["path"]


def table_row(row, prefix="", detail=""):
    title = re.sub(r"([\[\]|])", r"\\\1", row["contribution"])
    if detail:
        title = f"**{title}**"
    result = f"[{title}]({row_link(row, prefix)})"
    if detail:
        result += " — " + detail.replace("|", r"\|")
    return f"| **{row['rank']}.** | {result} | {public_id(row)} | {row['status']} | {novelty_mark(row, prefix)} |"


HEAD = ["| # | Result | ID | Status | Rev. |", "|---:|:---|:---:|:---:|:---:|"]
STATUS = {"⬜", "⚙️", "🖥️", *LEAN}


def public_text(text, by_id):
    return re.sub(r"\b(?:R[0-9]+|[S-T][0-9]{4,})\b", lambda m: public_id(by_id[m[0]]) if m[0] in by_id else m[0], text)


def ranking_table(rows, prefix="", anchors=False):
    lines = HEAD.copy()
    for tier, group in groupby(rows, lambda r: r["tier"]):
        entries = list(group)
        heading = f"T{tier}. {entries[0]['tier_name']}"
        anchor = heading.lower().replace(".", "").replace(" ", "-")
        tag = f'<a name="{anchor}"></a>' if anchors else ""
        lines.append(f"| | {tag}**Tier {tier}. {entries[0]['tier_name']}** ({len(entries)}) | | | |")
        for r in entries:
            lines.append(table_row(r, prefix))
    return lines


README_PREVIEW_RANK = 50


def preview_rows(rows):
    # Include every entry tied at rank 50.
    return [r for r in rows if int(r["rank"]) <= README_PREVIEW_RANK]


def tier_pages(rows):
    """Emit complete, renderable tier indexes and retain old root tier anchors."""
    index = ["# Browse by rank tier", "", "[Overview](../../README.md) | [Detailed ranking](../../RANKING.md)", ""]
    root_links = ["", "### Complete tier rankings", "",
                  "The root table is a preview; every ranked contribution appears in the detailed "
                  "ranking, the following tier pages, and the canonical ranking data.", ""]
    destination = ROOT / "integration/tiers"
    destination.mkdir(parents=True, exist_ok=True)
    names = {"README.md"}
    for tier, group in groupby(rows, lambda r: r["tier"]):
        entries = list(group)
        title = entries[0]["tier_name"]
        filename = f"tier-{tier}.md"
        names.add(filename)
        intro = f"**{len(entries)} entries** in global rank order."
        index_page(f"integration/tiers/{filename}", f"Tier {tier}. {title}", intro, entries)
        index.append(f"- [Tier {tier}. {title}]({filename}) ({len(entries)})")
        anchor = f"t{tier}-" + title.lower().replace(" ", "-")
        root_links.append(f'- <a name="{anchor}"></a>[Tier {tier}. {title}](integration/tiers/{filename}) ({len(entries)})')
    put("integration/tiers/README.md", index)
    for path in destination.glob("*.md"):
        if path.name not in names:
            path.unlink()
    return root_links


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


def index_page(dest, heading, introduction, entries):
    prefix = "../" * (len(Path(dest).parts) - 1)
    lines = [f"# {heading}", "",
             f"[Overview]({prefix}README.md) | [Ranking]({prefix}RANKING.md) | "
             f"[Projects]({prefix}projects/README.md) | [Fields]({prefix}README.md#results-by-field)", "",
             introduction, "", "A ✓ in **Rev.** opens the novelty assessment. **Status** shows proof method and Lean coverage. "
             f"[Status key]({prefix}README.md#reading-the-tables)", ""]
    lines += ranking_table(entries, prefix)
    if dest.startswith("projects/") and (ROOT / dest).is_file():
        guide = (ROOT / dest).read_text(encoding="utf8")
        marker = "<!-- original project guide -->"
        if marker in guide:
            lines += ["", "---", "", marker, "", guide.split(marker, 1)[1].strip()]
    put(dest, lines)


def redirect(previous, title, relative):
    put(previous, [f"# {title}", "", f"[Open {title}]({relative})"])


def detailed_ranking(rows):
    path = ROOT / "RANKING.md"
    text = path.read_text(encoding="utf8")
    by_id = {r["id"]: r for r in rows}
    text = re.sub(r"\*\*\d+ mathematical contributions\*\* across \d+ tiers",
                  f"**{len(rows)} mathematical contributions** across {len({r['tier'] for r in rows})} tiers", text)
    text = block(text, "notice", notice())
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
                detail += f" [See {public_id(other)}]({row_link(other, '')})."
            lines.append(table_row(r, "", detail))
        lines.append("")
    tiers.append(f"| | **Total** | **{len(rows)}** |")
    text = block(text, "tiers", tiers)
    path.write_text(block(text, "details", lines), encoding="utf8")


def notice():
    return ["> [!IMPORTANT]",
            "> **These are proposed proofs.** The ranking assumes the claims hold. "
            "A ✓ in **Rev.** links to a literature review assessing novelty, including any known overlap. "
            "See **Status** for [Lean verification](formalization/SCOPES.md)."]


def novelty_summary(rows):
    reviewed = sum(bool(r["novelty"]) for r in rows)
    top = sum(bool(r["novelty"]) for r in rows[:20])
    summary = (f"**{reviewed} of {len(rows)}** ranked contributions have a linked novelty assessment, "
               f"including **{top} of the top 20**.")
    if reviewed < len(rows):
        summary += f" **{len(rows)-reviewed}** have no linked assessment."
    return summary


def manuscript_links(imported):
    """Locate local links in the current text while preserving the original blob map."""
    for item in imported:
        path = ROOT / item["path"]
        if path.suffix != ".md":
            continue
        for number, line in enumerate(path.read_text(encoding="utf8").splitlines(), 1):
            for link in links(line):
                name = unquote(link.partition("#")[0])
                base = ROOT if name.startswith("/") else path.parent
                dest = base / name.lstrip("/") if name else path
                yield dict(path=item["path"], line=str(number), link=link,
                           target=dest.resolve().relative_to(ROOT).as_posix())


def comparison_rows(rows):
    """Keep the original estimates and refresh the current columns by stable ID."""
    estimates = {item["id"]: item for item in records("integration/fable.tsv")}
    for row in rows:
        item = estimates.pop(row["id"], None)
        if item is None:
            continue
        for key in ("contribution", "rank", "tie_size", "tier_name", "research_only_rank", "research_tie_size"):
            item[key] = row[key]
        item["source"] = row["path"]
        yield item
    if estimates:
        raise ValueError(f"Unmatched historical estimates: {sorted(estimates)}")


def file_index(catalog_paths):
    """Make supplementary notes and scripts reachable even without a citation in the proof."""
    imported = records("integration/files.tsv")
    keys = {f["catalog_id"] for f in imported}
    lines = ["# Manuscripts and supporting files", "",
             "[Ranking](../RANKING.md) | [Provenance](README.md) | [Original paths and hashes](files.tsv)", "",
             "Files from the Astra 6.3 collection are grouped by catalog entry. "
             "The main link in each heading opens the project guide or standalone proof."]
    for key in sorted(keys, key=lambda x: (x[0], int(x[1:]))):
        if key not in catalog_paths:
            continue
        path = Path(catalog_paths[key])
        lines += ["", f"## [{key}](../{path})", ""]
        files = [f for f in imported if f["catalog_id"] == key]
        for item in sorted(files, key=lambda f: (f["role"] != "Primary", f["path"])):
            dest = Path(item["path"])
            name = posixpath.relpath(dest.as_posix(), path.parent.as_posix())
            lines.append(f"- [`{name}`](../{dest}) — {item['role']}")
    put("integration/FILES.md", lines)
    put("integration/links.tsv", ["path\tline\tlink\ttarget",
                                  *("\t".join(r.values()) for r in manuscript_links(imported))])
    return keys


def validate_proof_paths(rows, catalog_paths):
    """Allow a project to keep a ranked result at its existing stable URL."""
    sizes = Counter(row["catalog_id"] for row in rows)
    kept = {}
    for item in records("integration/retained-chapters.tsv"):
        if set(item) != {"id", "project", "path"} or not all(item.values()):
            raise ValueError("Malformed retained chapter record")
        code, key, path = item["id"], item["project"], item["path"]
        if (code in kept or not re.fullmatch(r"(?:R[0-9]+|[S-T][0-9]{4,})", code)
                or not re.fullmatch(r"P[0-9]+", key) or sizes[key] < 2):
            raise ValueError(f"Check retained chapter {code} in {key}")
        kept[code] = (key, path)

    folders = {name: slug for name, slug, _ in FIELDS}
    for row in rows:
        code, key = row["id"], row["catalog_id"]
        path = row["path"].split("#")[0]
        dest = catalog_paths[key]
        if (Path(path).is_absolute() or ".." in Path(path).parts
                or (ROOT / path).resolve() != ROOT / path or not (ROOT / path).is_file()):
            raise ValueError(f"Missing or misplaced proof: {path}")
        if code in kept:
            pattern = rf"results/{folders.get(row['field'], '')}/{code.lower()}(?:-[a-z0-9]+)+/PROOF\.md"
            if (kept.pop(code) != (key, row["path"]) or row["shelf"] != "projects"
                    or row["field"] not in folders or not re.fullmatch(pattern, row["path"])):
                raise ValueError(f"Check retained chapter for {code}")
        elif row["shelf"] == "projects":
            if not path.startswith("projects/") or not Path(path).is_relative_to(Path(dest).parent):
                raise ValueError(f"Check project path for {code}")
        elif not path.startswith(row["shelf"] + "/") or dest != path:
            raise ValueError(f"Catalog path mismatch for {code}")
    if kept:
        raise ValueError(f"Unreferenced retained chapters: {sorted(kept)}")


def main():
    from build_campaign_provenance import main as build_campaign_provenance
    build_campaign_provenance()
    rows = ranking_with_novelty()
    catalog = records("catalog.tsv")
    catalog_paths = {c["id"]: c["path"] for c in catalog}
    expected = Counter(r["catalog_id"] for r in rows)
    if len(catalog_paths) != len(catalog) or expected != {c["id"]: int(c["contributions"]) for c in catalog}:
        raise ValueError("Check catalog membership and chapter counts")
    validate_proof_paths(rows, catalog_paths)
    if not rows or any(not r["id"] for r in rows) or len({r["id"] for r in rows}) != len(rows):
        raise ValueError("Missing or duplicate contribution IDs")
    if {r["field"] for r in rows} != {field for field, _, _ in FIELDS}:
        raise ValueError("Check field names against the integration ranking")
    if {r["shelf"] for r in rows} != {shelf for _, shelf in COLLECTIONS}:
        raise ValueError("Check collection names against the integration ranking")
    if [int(r["tier"]) for r in rows] != sorted(int(r["tier"]) for r in rows):
        raise ValueError("Tiers must be ordered")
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
        if r["status"] not in STATUS or bool(r["report"]) != (r["review"] not in ("", "PENDING")):
            raise ValueError(f"Check proof status and review for {r['id']}")

    imported = file_index(catalog_paths)
    overview = [
        "<table>", "<thead>",
        '<tr><th rowspan="2" align="left">Collection</th><th colspan="3">Catalog entries</th>'
        '<th rowspan="2">Ranked</th></tr>',
        "<tr><th>Original<br>by GPT-6.2</th><th>Added<br>by Astra 6.3</th><th>Total</th></tr>",
        "</thead>", "<tbody>",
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
    ranking = [f"Showing ranks 1–{README_PREVIEW_RANK}; [complete detailed ranking](RANKING.md).", "",
               *ranking_table(preview_rows(rows)), *tier_pages(rows)]
    detailed_ranking(rows)
    redirect("integration/RANKING.md", "the detailed ranking", "../RANKING.md")
    results = ["# Results on externally posed problems", "",
               "The counts below cover standalone results. Each field index also lists work on the other shelves.",
               "", "| Field | Standalone results | All contributions |", "|---|---:|---:|"]
    for title, shelf in COLLECTIONS:
        if shelf not in {"results", "projects"}:
            group = [r for r in rows if r["shelf"] == shelf]
            index_page(f"{shelf}/README.md", title, f"**{len(group)} contributions** in overall rank order.", group)

    fields = ["| Field | Results | Methods | Partials | Self-posed | Project groups | Total |",
              "|---|---:|---:|---:|---:|---:|---:|"]
    for field, folder, title in FIELDS + [("", "", "**Total**")]:
        entries = [r for r in rows if not field or r["field"] == field]
        counts = Counter(r["shelf"] for r in entries)
        name = f"[**{title}**](results/{folder}/README.md)" if field else title
        if field:
            dest = f"results/{folder}/README.md"
            intro = (f"**{len(entries)} contributions** across all shelves, including "
                     f"{counts['results']} standalone results and {counts['projects']} project chapters.")
            index_page(dest, title, intro, entries)
            redirect(f"integration/fields/{folder}.md", title, "../../" + dest)
        label = f"[{title}]({folder}/README.md)" if field else title
        results.append(f"| {label} | {counts['results']} | {len(entries)} |")
        fields.append(f"| {name} | {counts['results']} | {counts['bijections-and-methods']} | "
                      f"{counts['partials']} | {counts['self-posed']} | {counts['projects']} | **{len(entries)}** |")

    projects = ["| Project | ID | Chapters | Highest rank |", "|---|---|---:|---:|"]
    put("results/README.md", results)
    project_index = ["# Project ranking", "", "[Overview](../README.md) | [All results](../RANKING.md)", "",
                     "Each project is ranked as a whole. The strongest chapter is linked separately. "
                     "Chapter counts carry no independent weight.", "",
                     "| Rank | ID | Project | Chapters | Highest rank | Reason |", "|---:|---|---|---:|---|---|"]
    seen = set()
    for project in records("integration/project-order.tsv"):
        key, rank, title = project["id"], project["rank"], project["title"]
        entries = [r for r in rows if r["catalog_id"] == key]
        if key in seen or not entries or not rank.isdigit():
            raise ValueError(f"Check project order for {key}")
        seen.add(key)
        size = len(entries)
        dest = catalog_paths[key]
        intro = f"**Project rank {rank}** — {size} chapters.\n\n{project['reason']}"
        if key in imported:
            intro += f"\n\n[Supporting notes, data and checks](../../integration/FILES.md#{key.lower()})"
        index_page(dest, f"{key}. {title}", intro, entries)
        redirect(f"integration/projects/{key}.md", title, "../../" + dest)
        first = entries[0]
        relative = dest.removeprefix("projects/")
        proof = posixpath.relpath(first["path"], "projects")
        project_index.append(f"| {rank} | [{key}]({relative}) | [**{title}**]({relative}) | {size} | "
                             f"[{public_id(first)}]({proof}) (#{first['rank']}) | {project['reason']} |")
        link = f"[{public_id(first)}]({row_link(first, '')}) (#{first['rank']})"
        projects.append(f"| **{rank}.** [**{title}**]({dest}) | [{key}]({dest}) | "
                        f"{size} | {link} |")
    if seen != {r["catalog_id"] for r in rows if r["shelf"] == "projects"}:
        raise ValueError("Project index does not match the ranking")

    put("projects/README.md", project_index)
    redirect("integration/PROJECTS.md", "the project ranking", "../projects/README.md")
    review = [novelty_summary(rows)]
    path = ROOT / "README.md"
    text = path.read_text(encoding="utf8")
    additions = [r for r in rows if not r["prior_main_rank"]]
    placement = ["# Research additions", "", "[Full ranking](../RANKING.md) | [All files](FILES.md) | "
                 "[Project ranking](../projects/README.md)", "",
                 f"**{len(additions)} research additions out of {len(rows)} total ranked contributions.** "
                 f"This index omits the {len(rows)-len(additions)} original pre-integration entries; ranks are the overall ranks and are therefore noncontiguous. "
                 "The final column opens the local folder containing the manuscript.", "",
                 "| Rank | ID | Proof | Folder |", "|---:|---|---|---|"]
    for row in additions:
        folder = Path(row["path"]).parent
        title = row["contribution"].replace("|", r"\|")
        placement.append(f"| {row['rank']} | {public_id(row)} | [{title}](../{row['path']}) "
                         f"| [{folder.name}](../{folder}/) |")
    put("integration/PLACEMENT.md", placement)
    comparison = list(comparison_rows(rows))
    put("integration/fable.tsv", ["\t".join(comparison[0]),
                                  *("\t".join(r.values()) for r in comparison)])
    if (ROOT / SUBJECTS).is_file():
        fields = build_subject_pages(rows)
    chapters = sum(r["shelf"] == "projects" for r in rows)
    text = re.sub(r"^\*\*\d+ ranked contributions.*$",
                  f"**{len(rows)} ranked contributions** comprise **{len(rows)-chapters} standalone entries** "
                  f"and **{chapters} chapters** in **{len(seen)} projects**.", text, flags=re.M)
    text = block(text, "notice", notice())
    for name, body in (("overview", overview), ("rank-bands", tiers), ("ranking", ranking),
                       ("fields", fields), ("projects", projects), ("review-status", review)):
        text = block(text, name, body)
    path.write_text(text, encoding="utf8")
    print(f"Generated {len(rows)} contributions, {len(catalog)} catalog entries and {len(seen)} projects")


if __name__ == "__main__":
    main()
