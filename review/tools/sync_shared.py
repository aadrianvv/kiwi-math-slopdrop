#!/usr/bin/env python3
"""Apply reviewer-requested edits to the shared index files.

Reads review/shared-updates.json (catalog/ranking text requested in section 8 of the
review reports) and the `status_change` field of every report, then updates catalog.tsv,
RANKING.md and the shelf README tables (status icons, mirrored source/scope text, and the
status counts).  Also applies the
computer-assisted icon from review/computation-roles.tsv.  Idempotent.  Usage (repository root):  python3 review/tools/sync_shared.py
"""
import json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
GEAR, BOX, COMP = "⚙️", "⬜", "🖥️"


def front(p):
    m = re.match(r"---\n(.*?)\n---\n", p.read_text(encoding="utf8"), re.S)
    return dict((l.split(":", 1)[0].strip(), l.split(":", 1)[1].strip())
                for l in m.group(1).splitlines() if ":" in l) if m else {}


def main():
    upd = json.loads((ROOT / "review/shared-updates.json").read_text(encoding="utf8"))
    icons = {}
    rp = ROOT / "review/computation-roles.tsv"
    if rp.exists():
        for ln in rp.read_text(encoding="utf8").split("\n")[1:]:
            if ln:
                f = ln.split("\t"); icons[f[0]] = f[1]
    gear = {f["id"] for f in map(front, (ROOT / "review/reports").glob("*.md"))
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
    (ROOT / "catalog.tsv").write_text("\n".join(lines), encoding="utf8")
    rows = [l.split("\t") for l in lines[1:] if l]

    mds = [ROOT / "RANKING.md", ROOT / "README.md"] + sorted(
        p for p in ROOT.glob("*/README.md") if p.parent.name not in ("review",)) + sorted(
        ROOT.glob("results/*/README.md"))
    for md in mds:
        t = md.read_text(encoding="utf8").split("\n")
        rel = md.relative_to(ROOT)
        for k, l in enumerate(t):
            if not l.startswith("|"):
                continue
            m = re.match(r"\|\s*\d+\s*\|\s*([^|]+?)\s*\|", l) if md.name == "RANKING.md" else re.match(r"\|\s*(?:\d+\s*\|\s*)?\[\*\*([^*]+)\*\*\]", l)
            if m:
                i = m.group(1)
                new = l
                for (j, old, nw) in text_swaps:
                    if j == i and old in new:
                        new = new.replace(old, nw)
                u = upd.get(i, {})
                if md.name == "RANKING.md":
                    if "ranking_replace" in u and u["ranking_replace"][0] in new:
                        new = new.replace(*u["ranking_replace"])
                    if "ranking_append" in u and u["ranking_append"] not in new:
                        new = re.sub(r"\s*\|\s*(\S+)\s*\|\s*$", lambda mm: " " + u["ranking_append"] + " | " + mm.group(1) + " |", new)
                if i in gear:
                    new = re.sub(re.escape(BOX) + r"(\s*\|\s*)$", GEAR + r"\1", new)
                if icons.get(i) in (GEAR, COMP):
                    new = re.sub("(?:" + GEAR + "|" + COMP + r")(\s*\|\s*)$", icons[i] + r"\1", new)
                if new != l:
                    t[k] = new; log.append(f"{rel}: row {i}")
            # count cells
            m = re.search(r"(?:\d+ " + COMP + r" · )?(\d+) " + GEAR + r" · (\d+) " + BOX + r"(?: · \d+ (?:🟡|🟢|✅))*", l)
            if m and md.name != "RANKING.md":
                link = re.search(r"\]\(([^)]+)\)", l)
                target = link.group(1) if link else ""
                if "catalog.tsv" in target or not link:
                    sel = rows
                else:
                    pre = (rel.parent / Path(target).parent).as_posix().lstrip("./") + "/"
                    sel = [r for r in rows if r[col["path"]].startswith(pre)]
                g = sum(1 for r in sel if r[col["status"]] == GEAR)
                cm = sum(1 for r in sel if r[col["status"]] == COMP)
                b = sum(1 for r in sel if r[col["status"]] == BOX)
                lean = "".join(f" · {n} {x}" for x in ("🟡", "🟢", "✅")
                               for n in [sum(1 for r in sel if r[col["status"]] == x)] if n)
                comp = f"{cm} {COMP} · " if cm else ""
                new = l.replace(m.group(0), f"{comp}{g} {GEAR} · {b} {BOX}{lean}")
                if new != l:
                    t[k] = new; log.append(f"{rel}: counts {m.group(0)} -> {cm}/{g}/{b}")
        md.write_text("\n".join(t), encoding="utf8")

    # status line at the top of each computer-assisted entry
    for c in rows:
        if c[col["status"]] not in (COMP, GEAR):
            continue
        q = ROOT / c[col["path"]]
        q = q if q.suffix == ".md" else q / ("README.md" if c[col["id"]] in ("P1", "P2", "P3") else "PROOF.md")
        if not q.exists():
            continue
        t = q.read_text(encoding="utf8")
        if c[col["status"]] == GEAR:      # a review added the first bundled check
            new = t.replace("**Verification Status:** " + BOX + " Pure proof",
                            "**Verification Status:** " + GEAR + " Pure proof; sanity check bundled", 1)
            if new != t:
                q.write_text(new, encoding="utf8"); log.append(f"{q.relative_to(ROOT)}: status line")
            continue
        t = t.replace("**Verification Status:** " + BOX + " Pure proof",
                      "**Verification Status:** " + GEAR + " Computational checks bundled", 1)
        new = t.replace("**Verification Status:** " + GEAR + " Computational checks bundled inside packet",
                        "**Verification Status:** " + COMP + " Computer-assisted in part; computations bundled inside packet", 1)
        new = new.replace("**Verification Status:** " + GEAR + " Computational checks bundled",
                          "**Verification Status:** " + COMP + " Computer-assisted proof; computation bundled", 1)
        if new != q.read_text(encoding="utf8"):
            q.write_text(new, encoding="utf8"); log.append(f"{q.relative_to(ROOT)}: status line")
    print("\n".join(log) or "nothing to change")


if __name__ == "__main__":
    main()
