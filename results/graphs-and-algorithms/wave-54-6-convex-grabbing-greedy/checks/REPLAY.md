# Replay — Wave 54.6 (exposed red cherries are optimal)

Role: **SANITY-ONLY**. The theorem is proved by the value inequality in
`../PROOF.md`; nothing in the proof depends on this computation.

Dependencies: Python 3 standard library only (tested with Python 3.13).

Command (from the repository root):

```
python3 results/graphs-and-algorithms/wave-54-6-convex-grabbing-greedy/checks/sanity_exposed_max_optimal.py
```

Runtime: about 3 seconds, one core. Seeded (`random.Random(54_6_2026)`), so the
counts are deterministic. Expected output (verbatim):

```
(a) exposed-red moves checked optimal: 45854
(b) exposed global-maximum moves checked optimal (other weights): 30386
(c) control: heaviest-exposed-but-not-global-max moves non-optimal in 490 of 2207 cases
SANITY-ONLY check passed
```

What is checked: for 150 random point sets of 3–9 integer points in general
position, the exact minimax value of every reachable position is computed;
(a) with 0/1 weights every exposed red move is optimal; (b) with integer
weights in [-5, 9] (and with 0/1 weights when no red remains) every exposed
point of globally maximal remaining weight is optimal; (c) is a control
showing that "heaviest exposed point" alone is not enough.
