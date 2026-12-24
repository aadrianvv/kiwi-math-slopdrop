#!/usr/bin/env python3
"""Check that the published tables, proof files and replay paths agree in a clean checkout."""
import re
import subprocess
from collections import Counter
from pathlib import Path

from build_ledger import check_reports, first_reports
from build_readme import ROOT, public_id, records, FIELDS, comparison_rows, manuscript_links, ranking_with_novelty
from build_readme import validate_proof_paths, preview_rows
from check_campaign_queue import main as check_campaign_queue
from build_subjects import SUBJECTS, verify_subject_pages


def check_page(name, rows):
    text = (ROOT / name).read_text(encoding="utf8")
    if name == "README.md":
        text = text.split("<!-- generated:ranking:begin -->")[1].split("<!-- generated:ranking:end -->")[0]
    lines = [line for line in text.splitlines() if re.match(r"^\| \*\*\d+\.\*\* \| \[", line)]
    if len(lines) != len(rows):
        raise ValueError(f"{name}: expected {len(rows)} rows, got {len(lines)}")
    prefix = "../" * (len(Path(name).parts) - 1)
    for line, row in zip(lines, rows):
        rank, result = line[2:].split(" | ", 1)
        title, code, icon, review = result[:-2].rsplit(" | ", 3)
        link = (ROOT / name).parent / title.split("](", 1)[1].split(")", 1)[0].split("#")[0]
        label = re.sub(r"([\[\]|])", r"\\\1", row["contribution"])
        if name == "RANKING.md":
            label = f"**{label}**"
        expected = f"[✓]({prefix}{row['novelty']})" if row["novelty"] else "-"
        if review != expected:
            raise ValueError(f"{name}: incorrect novelty tick or assessment link for {row['id']}")
        if (not title.startswith(f"[{label}](")
                or rank != f"**{row['rank']}.**" or code != public_id(row) or icon != row["status"]
                or link.resolve() != (ROOT / row["path"].split("#")[0]).resolve()):
            raise ValueError(f"{name}: inconsistent entry for {row['id']}")


def main():
    check_campaign_queue()
    tracked = set(subprocess.check_output(["git", "ls-files"], cwd=ROOT, text=True).splitlines())
    rows = ranking_with_novelty()
    check_reports(rows, first_reports())
    catalog = records("catalog.tsv")
    validate_proof_paths(rows, {entry["id"]: entry["path"] for entry in catalog})
    imported = records("integration/files.tsv")
    if records("integration/links.tsv") != list(manuscript_links(imported)):
        raise ValueError("Stale manuscript link map. Run build_readme.py")
    if records("integration/fable.tsv") != list(comparison_rows(rows)):
        raise ValueError("Stale current ranks or titles in the historical comparison. Run build_readme.py")
    paths = [item["path"] for item in imported]
    if len(paths) != len(set(paths)):
        raise ValueError("Duplicate import path")
    ids = {r["id"]: r for r in rows}
    for item in imported:
        for key in filter(None, item["primary_ids"].split(", ")):
            if key in ids and ids[key]["path"].split("#")[0] != item["path"]:
                raise ValueError(f"Incorrect primary manuscript for {key}")
    paths.append("integration/retained-chapters.tsv")
    for record in rows + catalog:
        paths.append(record["path"].split("#")[0])
    paths += [r["report"] for r in rows if r["report"]]
    for name in paths:
        if name not in tracked or not (ROOT / name).is_file():
            raise ValueError(f"Missing tracked file: {name}")
    programs = {f["path"] for f in imported if f["role"] == "Code"}
    roles = {p for item in records("integration/computation-roles.tsv") for p in item["scripts"].split(" | ")}
    replays = records("review/replay-additions.tsv")
    if roles != programs or Counter(r["script"] for r in replays) != Counter(programs):
        raise ValueError("Program paths disagree across import, computation register and replay log")
    ledger = (ROOT / "review/LEDGER.md").read_text(encoding="utf8")
    ledger_rows = [line for line in ledger.splitlines() if re.match(r"^\| \d+ \| ", line)]
    expected = [r for r in rows if r["review"]]
    if len(ledger_rows) != len(expected):
        raise ValueError("Rebuild the ledger to reflect the current ranking")
    for row, line in zip(expected, ledger_rows):
        mark = f"[✓](../{row['novelty']})" if row["novelty"] else "-"
        if not line.startswith(f"| {row['rank']} | {public_id(row)} | {mark} | "):
            raise ValueError(f"Stale ledger rank or novelty assessment for {row['id']}")
    check_page("README.md", preview_rows(rows))
    if (ROOT / SUBJECTS).is_file():
        verify_subject_pages(rows)
    for tier in sorted({r["tier"] for r in rows}, key=int):
        check_page(f"integration/tiers/tier-{tier}.md", [r for r in rows if r["tier"] == tier])
    placement = (ROOT / "integration/PLACEMENT.md").read_text(encoding="utf8")
    additions = [r for r in rows if not r["prior_main_rank"]]
    if f"**{len(additions)} research additions out of {len(rows)} total ranked contributions.**" not in placement:
        raise ValueError("Placement index subset and overall count differ")
    placed = re.findall(r"^\| (\d+) \| ([^|]+) \| \[", placement, flags=re.M)
    if [(r["rank"], public_id(r)) for r in additions] != [(n, label.strip()) for n,label in placed]:
        raise ValueError("Placement index does not match the ranked research-additions subset")
    check_page("RANKING.md", rows)
    for field, folder, _ in FIELDS:
        check_page(f"results/{folder}/README.md", [r for r in rows if r["field"] == field])
    for c in catalog:
        if c["shelf"] == "projects":
            check_page(c["path"], [r for r in rows if r["catalog_id"] == c["id"]])
    for shelf in ("partials", "self-posed", "bijections-and-methods"):
        check_page(shelf + "/README.md", [r for r in rows if r["shelf"] == shelf])
    print(f"Checked {len(rows)} ranked contributions, {len(catalog)} catalog entries and {len(programs)} programs")


if __name__ == "__main__":
    main()
