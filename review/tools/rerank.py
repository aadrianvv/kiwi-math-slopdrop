#!/usr/bin/env python3
"""Move A to B's tie with --move A=B, or unrank a contribution with --remove A.

Accept stable keys and printed IDs. Leave proof files and reports intact.
Run from the repository root and inspect the resulting diff before committing.
"""
import argparse
from collections import Counter
from itertools import groupby

from build_readme import public_id, records, put, main as build
from build_ledger import main as ledger


def renumber(rows, rank, size):
    first = 1
    for _, group in groupby(rows, lambda r: r["rank"]):
        tied = list(group)
        if len(tied) > 6:
            raise ValueError("A rank can contain at most six entries")
        for r in tied:
            r[rank], r[size] = str(first), str(len(tied))
        first += len(tied)


def write_table(name, rows):
    fields = list(rows[0])
    put(name, ["\t".join(fields)] + ["\t".join(r[k] for k in fields) for r in rows])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remove", action="append", default=[])
    parser.add_argument("--move", action="append", default=[])
    args = parser.parse_args()
    rows = records("integration/ranking.tsv")
    ids = {key: r for r in rows for key in (public_id(r), r["id"])}
    for name in args.remove:
        rows.remove(ids[name])
    for move in args.move:
        src, dst = (ids[k] for k in move.split("="))
        rows.remove(src)
        if dst not in rows:
            parser.error("The destination must remain ranked")
        for k in ("tier", "tier_name", "rank"):
            src[k] = dst[k]
        pos = max(n for n, r in enumerate(rows) if r["rank"] == dst["rank"])
        rows.insert(pos + 1, src)
    if not rows:
        parser.error("The ranking cannot be empty")
    counts = Counter(r["catalog_id"] for r in rows)
    projects = records("integration/project-order.tsv")
    if any(p["id"] not in counts for p in projects):
        parser.error("Update the project order before removing a project's final chapter")
    active = {r["id"] for r in rows}
    for r in rows:
        if r["related_id"] not in active:
            r["related_id"] = ""
    renumber(rows, "rank", "tie_size")
    renumber([r for r in rows if r["research_only_rank"]], "research_only_rank", "research_tie_size")
    catalog = [c for c in records("catalog.tsv") if c["id"] in counts]
    for c in catalog:
        c["contributions"] = str(counts[c["id"]])
    write_table("integration/ranking.tsv", rows)
    write_table("catalog.tsv", catalog)
    build()
    ledger()


if __name__ == "__main__":
    main()
