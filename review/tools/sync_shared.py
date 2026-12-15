#!/usr/bin/env python3
"""Apply reviewer-requested edits to the data, then regenerate the indexes and ledger."""
from build_readme import records, public_id, main as build
from build_ledger import check_reports, first_reports, main as ledger
import json, re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
GEAR, BOX, COMP = "⚙️", "⬜", "🖥️"


def main():
    upd = json.loads((ROOT / "review/shared-updates.json").read_text(encoding="utf8"))
    icons = {}
    rp = ROOT / "review/computation-roles.tsv"
    if rp.exists():
        for ln in rp.read_text(encoding="utf8").split("\n")[1:]:
            if ln:
                f = ln.split("\t"); icons[f[0]] = f[1]
    reports = first_reports()
    gear = {f["id"] for _, f in reports.values()
            if GEAR in f.get("status_change", "") or f.get("replay", "").startswith("ADDED")}
    lines = (ROOT / "catalog.tsv").read_text(encoding="utf8").split("\n")
    hdr = lines[0].split("\t")
    col = {h: i for i, h in enumerate(hdr)}
    text_swaps = []          # (id, old, new) mirrored into the markdown tables
    log = []
    for n, line in enumerate(lines[1:], 1):
        if not line:
            continue
        c = line.split("\t")
        i = c[0]
        u = upd.get(i, {})
        for k in ("source", "scope_summary", "credit_and_scope_notes"):
            if k in u and c[col[k]] != u[k]:
                if k != "credit_and_scope_notes":
                    text_swaps.append((i, c[col[k]], u[k]))
                c[col[k]] = u[k]; log.append(f"catalog {i}: {k}")
        if "credit_append" in u and u["credit_append"] not in c[col["credit_and_scope_notes"]]:
            c[col["credit_and_scope_notes"]] = c[col["credit_and_scope_notes"]].rstrip() + " " + u["credit_append"]
            log.append(f"catalog {i}: credit appended")
        for key, k in (("credit_replace", "credit_and_scope_notes"), ("scope_replace", "scope_summary")):
            if key in u:
                old, new = u[key]
                if old in c[col[k]] and new not in c[col[k]]:
                    c[col[k]] = c[col[k]].replace(old, new); log.append(f"catalog {i}: {k} replaced")
                    if k == "scope_summary":
                        text_swaps.append((i, old, new))
                elif new not in c[col[k]]:
                    print(f"!! {i}: text to replace not found in {k}: {old[:60]}")
        # Bundled checks are independent of an entry's Lean verification level.
        if i in gear:
            if c[col["has_checks"]] != GEAR:
                c[col["has_checks"]] = GEAR
                log.append(f"catalog {i}: has_checks -> gear")
            if c[col["status"]] == BOX:
                c[col["status"]] = GEAR
                log.append(f"catalog {i}: status -> gear")
        want = icons.get(i)
        if want in (GEAR, COMP) and c[col["status"]] in (GEAR, COMP) and c[col["status"]] != want:
            c[col["status"]] = want; log.append(f"catalog {i}: status -> {want}")
        lines[n] = "\t".join(c)
    catalog = {c[0]: c for c in (line.split("\t") for line in lines[1:] if line)}
    rows = records("integration/ranking.tsv")
    for row in rows:
        i = row["id"]
        code = public_id(row)
        if i in reports:
            if not row["review"]:
                raise ValueError(f"Resolve draft status before importing a review for {code}")
            path, header = reports[i]
            verdict = header["verdict"].split()[0]
            if verdict not in {"VERIFIED", "SCOPE-CHANGED", "VERIFIED-AFTER-REPAIR"}:
                raise ValueError(f"Resolve the scope or remove {code} before publishing a proof verdict")
            row.update(review=verdict, report=path.relative_to(ROOT).as_posix())
        elif row["review"] not in ("", "PENDING"):
            raise ValueError(f"Missing review report for {code}")
        if i in catalog:
            row["status"] = catalog[i][col["status"]]
        elif row["status"] in (BOX, GEAR, COMP):
            row["status"] = icons.get(i, GEAR if i in gear else row["status"])
        for j, old, new in text_swaps:
            if j == i and old:
                row["scope"] = row["scope"].replace(old, new)
        u = upd.get(i, {})
        key = "editorial_note" if row["editorial_note"] else "scope"
        if "ranking_replace" in u:
            row[key] = row[key].replace(*u["ranking_replace"])
        if "ranking_append" in u and u["ranking_append"] not in row[key]:
            row[key] += " " + u["ranking_append"]
    check_reports(rows, reports)
    (ROOT / "catalog.tsv").write_text("\n".join(lines), encoding="utf8")
    fields = list(rows[0])
    output = ["\t".join(fields)] + ["\t".join(r[k] for k in fields) for r in rows]
    (ROOT / "integration/ranking.tsv").write_text("\n".join(output) + "\n", encoding="utf8")
    build()
    ledger()
    print("\n".join(log) or "No catalog updates")


if __name__ == "__main__":
    main()
