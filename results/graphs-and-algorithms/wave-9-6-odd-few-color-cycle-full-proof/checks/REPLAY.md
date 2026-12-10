# Replay — Wave 9.6 (odd cycles with at most two colour changes)

Role: **SANITY-ONLY**. The theorem is an asymptotic regularity-method proof;
no step of it depends on this computation. The script probes the finite
shadow of the reduced-graph *matching theorem* (Section 1 of `../PROOF.md`)
and confirms that the coefficient 1/3 is attained by the lower-bound template
of Allen–Böttcher–Clemens–Hamann–Skokan–Taraz (arXiv:2607.03243, §3).

The "companion replay" mentioned in the proof's *Replay and provenance*
paragraph (label-family enumeration, 700 subset-DP checks, 1,800 colourings)
is now bundled separately (see *Original archive replay* below). The script
in this section is the independent check written by the verification campaign.

Dependencies: Python 3 standard library only (tested with Python 3.13).

Command (from the repository root):

```
python3 results/graphs-and-algorithms/wave-9-6-odd-few-color-cycle-full-proof/checks/sanity_eligible_matching.py
```

Runtime: about 30 seconds, one core. Seeded (`random.Random(20261210)`).
Expected output (verbatim):

```
blossom matches brute force on 700 random graphs
template q=3: r=9 largest eligible matching 3 (r/3 = 3)
template q=4: r=12 largest eligible matching 4 (r/3 = 4)
template q=5: r=15 largest eligible matching 5 (r/3 = 5)
template q=6: r=18 largest eligible matching 6 (r/3 = 6)
template q=7: r=21 largest eligible matching 7 (r/3 = 7)
exhaustive r=2: min largest eligible matching = 0
exhaustive r=3: min largest eligible matching = 0
exhaustive r=4: min largest eligible matching = 0
exhaustive r=5: min largest eligible matching = 2
20000 template blow-ups: worst (matching - r/3) = -0.333 (matching 5, r = 16, part sizes [5, 5, 6])
annealing r=9: smallest largest-eligible-matching found 4 (r/3 = 3.00)
annealing r=12: smallest largest-eligible-matching found 6 (r/3 = 4.00)
annealing r=15: smallest largest-eligible-matching found 7 (r/3 = 5.00)
SANITY-ONLY check passed
```

Interpretation: the matching routine is validated against brute force; the
extremal template has largest eligible matching exactly r/3 (so the 1/3 in the
matching theorem, hence the 3/2 in the theorem, cannot be improved by this
method); among 20000 structured template blow-ups none falls below
floor(r/3) - 1. The annealing search over unstructured colourings is weak (it
does not even rediscover the template) and is reported for completeness only.

## Original archive replay

Role: **SANITY-ONLY**. Recovered byte-for-byte; not a new check. Run from the repository root with Python 3 (standard library only):

```bash
python3 results/graphs-and-algorithms/wave-9-6-odd-few-color-cycle-full-proof/checks/replay_odd_cycle_full.py
```

Approximate runtime: a few seconds. Last line: `Checked 1,800 colourings, including 900 near-complete.`
The full stdout matched the historical log byte for byte (SHA-256 `8ab72605b2e4ab5e11ea4871b24609912f99c4dc4a5b96ec0c8d208f79b2a29f`).
