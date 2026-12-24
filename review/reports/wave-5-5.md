---
id: Wave 5.5
rank: 224
path: results/graphs-and-algorithms/wave-5-5-poset-hill-strictness/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — same theorem (strict iff induced R1 or R2) is Thm 1 of Z. He, Zenodo 25035390 (single version, created 2026-12-10 06:24 UTC); weak inequality and swap map are Deng's note (3 Nov 2026)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The Hopkins–Weiler strictness prediction (Av_P(A) < Av_P(B) iff P has an induced R1 or R2) is correctly proved by reversing Deng's injection; confirmed independently on all posets with ≤ 7 elements and 600 random 8-element posets; He's Zenodo note created 10 Dec 2026 06:24 UTC (inside the window) proves the same theorem by a different case analysis.
---

## 1. Statement reviewed

For a finite poset P, A = (u, y, x) with u, x < y, u ∥ x (hill, top in the middle) and
B = (u, x, y) (top last), as subsequences of arbitrary orderings of P. Theorem: Av_P(A) ≤ Av_P(B),
with strict inequality iff P contains an induced R₁ (z < u < y, x < y, x ∥ z, u) or R₂ (five-element
fence a, x, b < y, t with exactly a, x < y and x, b < t). Source: Hopkins–Weiler, arXiv
1208.5718v6 (Order 33, 2016), §5, Conjecture 7 ({1}{1,2}{2} vs {1}{2}{1,2}, which are A and B)
and the following remark, which I read on the rendered page 11, including the R₁/R₂ diagrams
(a 3-chain with a point below its top; an M-shaped 5-fence): they match the entry's (and He's)
definitions. The entry claims exactly the remark's prediction and credits the weak inequality to
Deng. Title and scope line accurate. No Lean badge.

## 2. Correctness

Read in full:
- §1 (Deng's map, re-proved): least B end k / least middle j swap; potential Σ p λ(w_p) decreases;
  ends never decrease; no new A after k on admissible inputs (all six position cases checked);
  greatest A end/middle of the output are (k, j); and the converse S(R(w)) = w for every
  admissible w with an A (no B before k in R(w); none at j, in (j, k), or at k with middle < j).
- §2 equality: R₁-free ⇒ each strict lower ideal is a weak order (a failure of transitivity of
  ∥ inside D(y) is an induced R₁) ✓; R₁, R₂-free ⇒ levels are laminar (the five witnesses a, x,
  b, y, t are forced to be an induced R₂; y = t, y < t, t < y each force nesting) ✓; R preserves
  admissibility: the case split on (p, q) relative to {j, k} is exhaustive, and the two
  non-trivial cases (top y at k with first entry before/at/after j; first entry x at j with
  middle in (j, k)) reduce, via levels and laminarity, to an A in w ending at k with middle > j
  or an A ending after k ✓. Hence R iterates from any B-avoider to an A-avoider whose forward
  image is the start, so the injection is onto ✓.
- §3 certificate logic: an admissible w with an A whose R-image is not admissible yields a
  B-avoider outside the image (deterministic R-chains, admissibility along genuine chains) ✓.
- §4 witnesses: R₁: decreasing extension of P∖{u,x,z}, u inserted before y, then x, z; only u can
  be an earlier bottom in the prefix, so no B there; no A ends at z (u is comparable with z);
  greatest A end at x, chosen top T > u, and after the swap (x, T, z) is an A after the old end ✓.
  R₂: the blocks V, y, U∖V∖{y}, rest are successive upsets; common upper bounds of a, b lie in V
  before a; T ∈ U lies before t, so (x, t, b) appears after the swap ✓.
No error found.
Independent check (scratch, numpy; posets generated up to isomorphism by adding a new top-labelled
element over each order ideal and deduplicating; counts 1, 2, 5, 16, 63, 318, 2045 match OEIS
A000112): for every poset with ≤ 7 elements, Av(A) ≤ Av(B), and strict iff an induced R₁ or R₂
exists — n = 4: 1 strict of 16; 5: 15/63; 6: 151/318; 7: 1443/2045; 0 mismatches (10 s).
Also 600 random 8-element posets (transitive closures of random DAGs): 388 strict, 0 mismatches
(30 s). An exhaustive pass over all 16,999 posets with 8 elements was started (generation
completed, counts match A000112) but stopped before the counting finished (it needed about
15 minutes); no result from it is claimed.

## 3. Edge cases and hypotheses

Posets with ≤ 3 elements: no occurrences, equality ✓ (no obstruction fits). The smallest strict
case is the 4-element R₁ itself. Patterns are at arbitrary (non-consecutive) positions in arbitrary
orderings, as in Hopkins–Weiler §2.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Hopkins–Weiler, arXiv 1208.5718v6; Order 33 (2016), doi:10.1007/s11083-015-9367-7 | Conjecture 7, the R₁/R₂ remark | PDF opened; §§2, 5 read, p. 11 rendered |
| W. Deng, note of 3 Nov 2026 (samuelfhopkins.com/docs/poset_pattern_avoidance.pdf) | swap map, potential, reverse rule, weak inequality | PDF downloaded and read in full (1 page; no strictness claim) |
| MO 212683 | Hopkins's edit linking Deng's note | question and comments read (API); no answers |
| He, Zenodo 10.5281/zenodo.25035390 (added) | — (same theorem) | PDF downloaded and read in full |

## 5. Prior work

Named record: Zenodo 25035390, concept 25035389; `/api/records/25035390/versions` lists one
version only, v1.0, **created 2026-12-10T06:24:13 UTC** — inside the PARALLEL-WORK window (before
07:26 UTC). Z. He, "The induced-poset criterion for strict hill-pattern avoidance", 6 pp.
Theorem-by-theorem: He's Theorem 1 is exactly the entry's Theorem (same A, B, same R₁, R₂ up to
renaming, same "counts equal otherwise"). Method: both reverse Deng's injection and both build
explicit missed B-avoiders. Differences: the entry proves equality via a structural lemma (lower
ideals are weak orders; their levels are laminar) and a short case analysis; He proves directly
that a reverse step creating a later A forces R₁ or R₂ (two positional cases, several subcases).
Witnesses: the entry uses decreasing linear extensions with one inserted and two appended
elements; He uses z, y, [M], x, [D(x)] (minimal u) for R₁ and [H], a, y, z, [M], b, [D(b)] (minimal
common upper bound y, in the R₁-free case) for R₂. Nothing mathematical is only in one of the two
(the entry's laminarity lemma is a by-product of its route). Classification PARALLEL-WORK.
Other searches: arXiv `abs:"poset permutations"` (4, unrelated), `abs:"pattern avoidance" AND
abs:poset AND abs:permutations` (21: partially ordered patterns, rooted forests, linear
extensions; none on this question), `all:Hopkins AND all:Weiler` (source only); Semantic Scholar
citations of 1208.5718: 5 (rooted forests, gap-size patterns, task-precedence posets), none on
Conjecture 7. Zenodo: `"1208.5718"` (0), `"212683"` (1, unrelated beetle record),
`description:"hill pattern"`, `description:"poset permutations"`, `description:Hopkins AND
description:Weiler`, `description:"Hopkins-Weiler"`, `description:"Deng" AND description:poset`
(all 0); `title:"hill-pattern"`, `description:"hill-pattern"` (1: He). MO 212683 has no answer.
No pre-2-December work contains the strictness result.

## 6. Reproducibility

`cd checks && python3 check_poset_hill.py` from a clean worktree → exit 0, 0.5 s, output
"Passed count and reverse-invariant checks for 407 naturally labeled posets through order 5." and
"Verified reverse-failure witnesses on larger generated posets: R1 237, R2 78." (matches
`replay-baseline.tsv`). Code read: exhaustive over naturally labelled posets with ≤ 5 elements
(count comparison, equality iff R-free, admissibility of R on R-free posets), plus the §4
witnesses on 400 random posets of order 6–10 with a direct non-image test (forward S to a
B-avoider, then R until non-admissibility). It checks the stated claim, not a proxy; the proof
does not rely on it (SANITY-ONLY). Replay paragraph added to the file.

## 7. Changes made

- 4ec1310 [Wave 5.5] Credit Deng and He precisely; add replay documentation
- [Wave 5.5] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap. Requests:
- Add the "Independent overlapping work" notice for Z. He, Zenodo 10.5281/zenodo.25035390
  (v1.0, created 2026-12-10 06:24 UTC) with `review/tools/overlap_notices.py`; update the Wave 5.5
  row of `review/ZENODO-OVERLAPS.md` (confirmed: same theorem, single version).
- `catalog.tsv` credit column: "Weak inequality and swap injection: W. Deng's note (3 Nov 2026),
  linked from MO 212683. Same strictness theorem in Z. He, Zenodo 10.5281/zenodo.25035390
  (10 Dec 2026, 06:24 UTC), Thm 1, by a different case analysis."
- `catalog.tsv` scope / `RANKING.md` blurb: "Hopkins–Weiler (Order 2016), remark after
  Conjecture 7: the hill-pattern inequality Av(A) ≤ Av(B) is strict exactly for posets with an
  induced R1 or R2 (same theorem in He's Zenodo note of 10 Dec 2026); the weak inequality is
  Deng's (Nov 2026)."
- Rank 224: the headline is shared with a parallel note; consider moving slightly down.
- `review/computation-roles.tsv`: Wave 5.5 check is SANITY-ONLY (confirmed by reading).
