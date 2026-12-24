#!/usr/bin/env python3
"""Write the "Independent overlapping work" notice into proof files and the catalog.

Input: review/overlap-notices.tsv, one row per entry whose result also appears in another
work made public between 2 December 2026 and this collection's public release
(10 December 2026, 07:26 UTC). The wording of the notice is the repository owner's.
The Lean sentence is added only where the catalog shows a Lean status for the entry.
Idempotent: an existing notice line is replaced.
"""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
WINDOW = ("2026-12-02 00:00", "2026-12-10 07:26")
LEAN = ("\U0001F7E1", "\U0001F7E2", "✅")
HEAD = "> **Independent overlapping work.**"
MONTH = {"11": "Nov", "12": "Dec"}


def notice(r, lean):
    who = f"{r['who']} ([{r['ref']}]({r['url']}))"
    if r["campaign"] == "yes":
        who += (" as part of a large-scale rapid publication campaign preceding the public"
                " release of this collection")
    if r.get("scope"):
        return f"{HEAD} There is partial overlap with {who}. {r['scope']}"
    s = (f"{HEAD} This result was also obtained independently by {who}. The present proof was"
         " developed independently under a research workflow prioritizing mathematical review,"
         " reproducibility, and formal verification over speed of publication.")
    if lean:
        s += " The accompanying Lean 4 formalization is original to this project."
    return s


def main():
    rows = [l.split("\t") for l in (ROOT / "review/overlap-notices.tsv").read_text(encoding="utf8").split("\n") if l]
    hdr, rows = rows[0], [dict(zip(rows[0], r)) for r in rows[1:]]
    cat = (ROOT / "catalog.tsv").read_text(encoding="utf8").split("\n")
    col = {h: i for i, h in enumerate(cat[0].split("\t"))}
    idx = {l.split("\t")[0]: n for n, l in enumerate(cat) if l}
    bad = 0
    for r in rows:
        t = r["published_utc"]
        if not (WINDOW[0][:len(t)] <= t <= WINDOW[1]):
            print(f"!! {r['id']}: {t} is outside the notice window"); bad += 1; continue
        c = cat[idx[r["id"]]].split("\t")
        lean = c[col["status"]] in LEAN
        d = f"{int(t[8:10])} {MONTH[t[5:7]]} {t[:4]}"
        note = (f"Independent overlapping work: {r['who']}, {r['ref']} (made public {d}, before this"
                " collection's public release). Notice in the proof file.")
        if r.get("scope"):
            note = f"Partial overlap: {r['who']} (made public {d}). {r['scope']}"
        if c[col["parallel_note"]] != note:
            c[col["parallel_note"]] = note; cat[idx[r["id"]]] = "\t".join(c); print(f"catalog {r['id']}: parallel_note")
        p = ROOT / c[col["path"]]
        L = p.read_text(encoding="utf8").split("\n")
        end = L.index("---")
        want = notice(r, lean)
        old = [n for n in range(end) if L[n].startswith(HEAD)]
        if old:
            if L[old[0]] == want:
                continue
            L[old[0]] = want
        else:
            at = [n for n in range(end) if L[n].startswith("> **Scope & Prior-Work Credit:**")]
            # the credit field may wrap over several lines; insert after its last line
            n = at[0] + 1 if at else end
            while at and n < end and L[n].strip() and not L[n].startswith("> **"):
                n += 1
            if not at:
                while n > 0 and not L[n - 1].strip():
                    n -= 1
            L.insert(n, want)
        p.write_text("\n".join(L), encoding="utf8"); print(f"{c[col['path']]}: notice written")
    (ROOT / "catalog.tsv").write_text("\n".join(cat), encoding="utf8")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
