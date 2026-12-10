#!/usr/bin/env python3
"""SANITY-ONLY (verification campaign, 2026-12): independent re-check of the torus hole witnesses.

Every toric k-line p + [0,k-1]*d (Ku, arXiv:2606.12880, Definition 2.2: p in (Z/k)^2,
d in {-1,0,1}^2 minus 0) is enumerated directly, and the witness must meet each in >= 2 points
and have exactly 2k+2 points.  Also checks that the 6x6 witness printed in PROOF.md (grouped by
first coordinate) equals the JSON witness.  Standard library only.
"""
import json
import sys
from itertools import product
from pathlib import Path

W = json.loads(Path(__file__).with_name("torus_hole_witnesses.json").read_text())
for key, pts in sorted(W.items(), key=lambda kv: int(kv[0])):
    k = int(key)
    P = {tuple(p) for p in pts}
    assert len(P) == len(pts) == 2 * k + 2, k
    assert all(0 <= x < k and 0 <= y < k for x, y in P), k
    worst = min(
        len(P & {((p[0] + t * d[0]) % k, (p[1] + t * d[1]) % k) for t in range(k)})
        for p in product(range(k), repeat=2)
        for d in product((-1, 0, 1), repeat=2)
        if d != (0, 0)
    )
    assert worst >= 2, (k, worst)
    print(f"k={k}: {len(P)} holes (=2k+2), every toric k-line hit >= {worst} times")
rows = [{0, 4}, {2, 3}, {0, 1}, {4, 5}, {1, 3}, {0, 1, 2, 5}]
assert {(x, y) for x, r in enumerate(rows) for y in r} == {tuple(p) for p in W["6"]}
print("PROOF.md 6x6 witness matches the JSON witness")
sys.exit(0)
