#!/usr/bin/env python3
"""Remove entries from RANKING.md or move them, then renumber with competition ranking.

  rerank.py --remove "Wave 2.3" --move "Wave 13.4=Wave 36.6"

--move A=B places A in the tie group of B (same band, same rank). Rows that shared a rank stay
tied. The band table and the totals in the opening paragraph are rewritten. Run build_ledger.py
and build_readme.py afterwards.
"""
import argparse
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[2]
ROW = re.compile(r"^\| (\d+) \| ([^|]+?) \|")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--remove", action="append", default=[])
    ap.add_argument("--move", action="append", default=[])
    a = ap.parse_args()
    p = ROOT / "RANKING.md"
    L = p.read_text(encoding="utf8").split("\n")
    key = {}                                   # line -> tie-group key (old rank)
    ids = {}
    for n, l in enumerate(L):
        m = ROW.match(l)
        if m and not l.startswith("| First"):
            ids[m.group(2)] = n; key[n] = int(m.group(1))
    held = {}
    for i in a.remove + [mv.split("=")[0] for mv in a.move]:
        n = ids[i]; held[i] = L[n]; L[n] = None
    out, okey = [], []
    for n, l in enumerate(L):
        if l is None:
            continue
        out.append(l); okey.append(key.get(n))
    for mv in a.move:
        src, dst = mv.split("=")
        at = max(n for n, l in enumerate(out) if ROW.match(l or "") and okey[n] == okey[
            next(k for k, x in enumerate(out) if ROW.match(x) and ROW.match(x).group(2) == dst)])
        out.insert(at + 1, held[src]); okey.insert(at + 1, okey[at])
    # renumber
    seen, last_key, rank, band, bands = 0, None, 0, None, {}
    for n, l in enumerate(out):
        hb = re.match(r"^## Band (\d+)$", l)
        if hb:
            band = int(hb.group(1)); last_key = None; continue
        if okey[n] is None or band is None:
            continue
        if okey[n] != last_key:
            rank = seen + 1; last_key = okey[n]
        seen += 1
        out[n] = ROW.sub(lambda m: f"| {rank} | {m.group(2)} |", l, count=1)
        b = bands.setdefault(band, [rank, 0]); b[1] += 1
    total = seen
    groups = sum(1 for l in out if ROW.match(l) and re.match(r"P\d[a-z]$", ROW.match(l).group(2)))
    for n, l in enumerate(out):
        m = re.match(r"^\| \d+ \| \[([^\]]+)\]\(#band-(\d+)\) \| \d+ \|$", l)
        if m:
            b = bands[int(m.group(2))]; out[n] = f"| {b[0]} | [{m.group(1)}](#band-{m.group(2)}) | {b[1]} |"
        elif l.startswith("|  | **Total** |"):
            out[n] = f"|  | **Total** | **{total}** |"
        elif l.startswith("One ranking of **"):
            out[n] = re.sub(r"\*\*\d+ mathematical contributions\*\*: \d+ standalone entries and \d+ contribution groups",
                            f"**{total} mathematical contributions**: {total - groups} standalone entries and {groups} contribution groups", l)
    p.write_text("\n".join(out), encoding="utf8")
    print(f"RANKING.md: {total} contributions ({total - groups} standalone, {groups} groups); bands "
          + ", ".join(f"{k}:{v[1]}" for k, v in sorted(bands.items())))


if __name__ == "__main__":
    main()
