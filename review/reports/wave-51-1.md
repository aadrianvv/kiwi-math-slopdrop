---
id: Wave 51.1
rank: 224
path: results/enumerative-combinatorics/wave-51-1-fu-yang-arrow-avoider-triple-series/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — the headline recurrence for both occurrence series is in Z. He, Zenodo 24668598 (created 2026-11-30 05:40 UTC, before 2 Dec); only the first-moment system and asymptotics go beyond it
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The six-coordinate state recurrence correctly computes the joint 132/312 distribution on (12;1→3)-avoiders (checked against exhaustive enumeration for n ≤ 8 and Fu–Yang's tables), but the same recurrence via the same decomposition is in a Zenodo record of 30 Nov 2026; the first-moment asymptotics (n^(5/2) versus n^(3/2)) are correct and not found elsewhere.
---

## 1. Statement reviewed

α = (12;1→3): σ contains α iff some a < b < c with a before b in σ and σ̂(a) = c, where σ̂ = Φ^(−1)(σ)
(split σ before each left-to-right maximum and read blocks as cycles). Theorem: the multiset of states
(a, b, i, l, x, j) = (132 not using n, 312 not using n, inversions, left length, increasing pairs across
the maximum, increasing pairs right of the maximum) over α-avoiders of length n satisfies the displayed
two-branch recurrence; S^132 and S^312 are read off with q^(a+x), q^(b+j). The coefficients up to
length N are computed in polynomial time. Companion: the six first-moment generating functions satisfy
the displayed algebraic system and E[#132] ~ 4√(2π)c²/w⁵ · n^(5/2), E[#312] ~ 4√π(2+√2)c/w³ · n^(3/2)
with ρ = 3−2√2, w = √(1−ρ²), c = √2 ρ.

Source: Fu–Yang, arXiv 2607.04094v2 (22 Sep 2026), §6 (PDF opened): "It might be of independent interest
to calculate S^132(q,x), S^312(q,x), and investigate the Tables 3 and 4". The entry answers "calculate"
by a coefficient recurrence, not a closed form; it says so ("No algebraic closed form in x and q is
asserted"). The catalog/RANKING text "both exact generating series of 132 and 312 frequencies ... via a
joint fixed-state polynomial-time recurrence" is accurate only if read as "coefficients by recurrence";
a tighter wording is proposed in section 8. No Lean formalization.

## 2. Correctness

Read the whole argument for coherence (decomposition, the coordinate updates, the occurrence
bookkeeping by number of entries in the inserted block) and in full the analytic part: T = (1−z−D)/2,
1−2T = z+D, 1−z−2T = D, D ~ w(1−z/ρ)^(1/2), ΘT ~ c/D, R(ρ) = 1, T(ρ) = √2−1, J(ρ) = 1+√2, leading
terms A+X ~ √2c²/D⁴ (from L·I) and B+J ~ (2+√2)c/D², transfer and division by [z^n]T ~ (w/(4√π))ρ^(−n)
n^(−3/2); the constants agree with the display. The only singularity on |z| = ρ is z = ρ (z+D vanishes
nowhere on the analytic branch, D only at ρ), so standard transfer applies.

Independent computations (scratch scripts, not bundled):
- Direct arrow-avoidance test from Fu–Yang's Definition 2.1 (checked on their example
  π = 3627154, π̂ = 5637421), all permutations n ≤ 8: class sizes 1, 2, 6, 22, 90, 394, 1806, 8558
  (large Schröder); 132 and 312 distributions equal Fu–Yang Tables 3 and 4 for n ≤ 6 (including the
  n = 5 row 42, 15, 13, 10, 5, 2, 3 quoted in the entry; the arXiv PDF has no extra entries).
- My own implementation of the recurrence as written reproduces both distributions for n ≤ 8.
- My own series implementation of the moment system agrees with the recurrence totals (T, L, I, R,
  132 total, 312 total) for n ≤ 11; totals of 132 occurrences 1, 14, 139, 1196, 9503, ... and of 312
  occurrences 1, 13, 119, 945, 6955, ... (n = 3, 4, ...).
- Floating-point evaluation of the moment system (scaled by ρ^n) to n = 6000: the ratio of the exact
  mean to the claimed asymptotic is 0.896 (132) and 0.895 (312) at n = 6000, and (1−ratio)·√n tends to
  about 8.1–8.2 at n = 400, 1600, 6000, consistent with the stated O(n^(−1/2)) relative error.

No issue found. The complexity bounds (O(n^13) states, O(N^28) operations) are crude but correct as
upper bounds.

## 3. Edge cases and hypotheses

Empty permutation handled separately (constant term 1). Step 2 covers k from 1 to n−1, including e = 1
and l = 0 or r = 0. The asymptotic statements are for the uniform law on length-n avoiders.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Fu–Yang, arXiv 2607.04094v2, Def. 2.1, Lemma 2.2, §6, Tables 3–4 | definitions, decomposition, question, data | PDF opened and read |
| Archer–Laudone, arXiv 2603.04218, Theorem 3.5 | decomposition (via Fu–Yang Lemma 2.2) | not opened; Lemma 2.2 checked independently by brute force (n ≤ 8) |
| Flajolet–Sedgewick transfer | asymptotics | standard; numerics agree |

## 5. Prior work

Queries. Zenodo: `"arrow pattern"` (7; one relevant-looking: J. Johnson 24667932, the pattern (32;1→3),
different question), `"arrow patterns"` (3: He 24859597 on shallow permutations, Johnson 24667879 on
Wilf-equivalence, unrelated), `"2607.04094"` (0), `"Archer" AND "Laudone" AND "arrow"` (0),
`"arrow-avoiding"` (1: **He 24668598**), `"arrow pattern" AND "Schröder"` (0), `title:arrow AND
permutations` (2, Johnson). arXiv full-text search: `arrow pattern avoidance permutations`, `arrow
patterns Archer Laudone`, `shallow permutations arrow pattern`: 2603.04218, 2607.04094, 2609.29392
(Zhou et al., arrow-Wilf equivalences; abstract and text searched, nothing on occurrence series),
2505.05651, 2110.11146. OEIS: the occurrence-total sequences above give no match. `review/ZENODO-OVERLAPS.md`
does not list this entry.

Closest work: Z. He, *Classical occurrence counts on arrow avoiders*, Zenodo 10.5281/zenodo.24668598,
created **2026-11-30 05:40:36 UTC**, single version. PDF read in full. Theorem 1 gives both series
coefficient by coefficient through a 7-coordinate state recurrence on the same last-value decomposition,
with the same mechanism (a mixed 312 cannot use two entries of the contiguous high block; a mixed 132
uses an inversion of it), polynomial state counts, the joint distribution remark, and both
specializations. This is before 2 December 2026, so the headline is a known result. It has no moment
generating functions and no asymptotics. Classification NEW-EXTENSION: the headline recurrence is known;
the first-moment system and the n^(5/2) versus n^(3/2) asymptotics are not in that record or elsewhere
that I found.

## 6. Reproducibility

`python3 checks/check-arrow-triple-series.py` from the entry directory: exit 0, 0.46 s; prints
"Independent exhaustive check of every joint state, n=1..8, passed", the distributions for n ≤ 7, state
counts and totals for n ≤ 10, and "Independent algebraic first-moment recursions match all six marginals
through n=10". The script compares every joint state with brute force, a real check. The asymptotic
constants are not checked by the bundled script (my numerics above). Role SANITY-ONLY. Added a
Reproducibility section to the proof file.

## 7. Changes made

- e0f8136 [Wave 51.1] Credit earlier Zenodo record with the same recurrence; add scope, prior-work and replay sections
- (this report) [Wave 51.1] Add review report

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `review/ZENODO-OVERLAPS.md`: add Wave 51.1 with record 24668598 (created 2026-11-30 05:40 UTC), "Classical occurrence counts on arrow avoiders": same recurrence for both occurrence series of the Fu–Yang question; before 2 Dec, KNOWN for the headline.
- `catalog.tsv` scope column for Wave 51.1, replace with: "Fu–Yang arXiv:2607.04094v2 §6: polynomial-time coefficient recurrence for the 132 and 312 occurrence series (and their joint distribution) on (12;1→3)-avoiders, no closed form; plus first-moment asymptotics E[#132] ~ K n^(5/2), E[#312] ~ K' n^(3/2)."
- `catalog.tsv` credit column (currently empty): "Decomposition: Archer–Laudone arXiv:2603.04218 Thm 3.5 (Fu–Yang Lemma 2.2). The same recurrence for both series is in Z. He, Zenodo 10.5281/zenodo.24668598 (created 2026-11-30 05:40 UTC). Retained scope: first-moment generating functions and asymptotics."
- `RANKING.md` blurb: "Fu–Yang §6 occurrence series on arrow avoiders: a coefficient recurrence (the same recurrence is in He's Zenodo note of 30 Nov 2026) plus new first-moment asymptotics, n^(5/2) for 132 against n^(3/2) for 312."
- Rank 224 is too high: the headline is a known result; only a modest asymptotic remains. Suggest moving it down.
