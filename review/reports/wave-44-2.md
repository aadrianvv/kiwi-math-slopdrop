---
id: Wave 44.2
rank: 226
path: results/number-theory-and-additive/wave-44-2-dyadic-xor-interval-correlation/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — same direct count in Z. He, Zenodo 25034121 (created 2026-12-10 05:38 UTC); companion rearrangement = Huczynska–Rakhmonov–Yip arXiv:2609.07855 (Sept 2026)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The shell formula for r(A_s,A_s,A_t) is correct (brute-checked for all s,t, n ≤ 8) and answers MO 484868. He's Zenodo note of 10 Dec 2026 (05:38 UTC) proves the same count in a single closed form, and the rearrangement companion is HRY Thm 4.9 and Cor. 4.2; the arbitrary-interval and base-p formulas are only in the entry.
---

## 1. Statement reviewed

N = 2^n and A_u = [N−u, N) are viewed in F_2^n. r(A_s, A_s, A_t) is the number of ordered (a, b, c) with
a ⊕ b = c. Theorem: for all 0 ≤ s, t ≤ N, with h = N − t,
r = s·1_{h=0} + Σ_{k<n} (2^{k+1} − max(h, 2^k))_+ · [s − dist(s, 2^{k+1}Z)].

Companions:
- an O(n²)-term formula for three arbitrary intervals;
- the base-p difference autocorrelation of initial intervals;
- a rearrangement inequality: initial segments maximize r, and (IS, IS, FS) minimizes it.

Source: MO 484868 (RFZ, 27 Dec 2024; no answers or comments) asks whether r(A_s, A_s, A_t) can be
computed directly for 1 ≤ s ≤ N/2 < t ≤ N−1. The formula covers this range and more. Title and scope
are accurate. I added a Scope & Prior-Work Credit line.

## 2. Correctness

Read in full:
- Reduction by XOR with N−1 ✓.
- Overlap count c_s(z) = qL + 2(r − L/2)_+ = s − min(r, L−r) for z in shell k ✓.
- Shell sizes (2^{k+1} − max(h, 2^k))_+ ✓, and z = 0 iff h = 0 ✓.
- The k = n−1 term vanishes for s ≤ N/2 ✓. The h ≥ N/2 case reduces to t(2s−N)_+ ✓.
- Arbitrary intervals: aligned dyadic block XOR is the block of size 2^{max} containing u ⊕ v, with
  uniform multiplicity 2^{min} ✓.

Recomputed by brute force (scratch, not bundled):
- the main formula for all 0 ≤ s, t ≤ 2^n, n = 1..8: 0 mismatches;
- the base-p formula for p ∈ {2, 3, 5}, n ≤ 3, all s and z ≠ 0: 0 mismatches;
- the arbitrary-interval formula on 3000 random triples (n ≤ 7): 0 mismatches;
- the rearrangement inequality on 20000 random function triples (n ≤ 4): 0 violations.

Read for coherence only: the companion's two-point proof and its termination argument. The result
is in any case HRY Theorem 4.9, which I opened.

No issue found.

## 3. Edge cases and hypotheses

s = 0, t = 0 and t = N (h = 0) are all covered by the formula and agree with brute force. n ≥ 1 is
assumed. He's note also covers n = 0. The base-p formula is stated for differences, and the file
correctly warns not to use sums in odd base.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 484868 | source | opened via SE API, read in full |
| Left to Solve record mo-484868 / PR 61557 | credit (DP recursion) | page opened (statement review 30 Nov 2026 says DP ≠ direct formula); GitHub PR not accessible from this session |
| hmakholm, MSE 683109 answer 686508 (2014) (added) | credit (recursive threshold count) | opened via SE API, read |
| He, Zenodo 25034121 (added) | same theorem | PDF downloaded and read in full |
| Huczynska–Rakhmonov–Yip, arXiv:2609.07855v1 (added) | companion = Thm 4.9, Thm 1.5, Cor. 4.2 | PDF opened; §§1, 4.1, 4.4, 5 read |

## 5. Prior work

Queries:
- Zenodo API: `"484868"`, `XOR AND intervals AND triples`, `XOR AND "binary intervals"`, `XOR AND tail AND count AND formula` (He 25034121, plus unrelated hits), `dyadic AND XOR AND autocorrelation`, `rearrangement AND XOR AND "initial segments"`, `RFZ`. Versions of 25034121: one (v1.0).
- arXiv: `au:Rakhmonov` (which found HRY 2609.07855), `abs:"Z_2^n" AND abs:"initial segments"`.
- Web search for XOR rearrangement and initial segments, which found HRY.
- Math StackExchange 683109, cited by He.

Theorem-by-theorem comparison with He (record created 2026-12-10T05:38:32 UTC):
- **Same.** He's Theorem 1 is the count r(A_s, A_s, A_t) for all 0 ≤ s, t ≤ N, in direct form:
  (s−ρ)(s+ρ−K) + 2max(ρ−H, 0)(M−K). It is a single expression, where the entry sums over ≤ n
  shells. Both agree with brute force (checked for n ≤ 8). He's single-output multiplicity
  P_s(c) = s − ρ_c + 2max(ρ_c − H_c, 0) equals the entry's c_s(z). Method: the same complementation
  and block uniformity. The date is inside 2 Dec – 10 Dec 07:26 UTC, so PARALLEL-WORK.
- **Only in the entry:** the arbitrary-interval O(n²) formula, the base-p difference formula, and the
  rearrangement companion. The companion is not new (HRY).
- **Only in He:** the one-term closed form and the endpoint discussion including n = 0.

Earlier work:
- HRY (7 Sept 2026): Thm 4.9 is the companion functional inequality for all k. Thm 1.5 and Cor. 4.2 are
  the max/min statements. With the translation, the source's quantity is HRY's minimum
  min r_3 over |A_1| = |A_2| = s, |A_3| = t. HRY compute r_k(IS_a) (Prop. 5.2) but not this mixed value.
  KNOWN for the companion.
- MSE 686508 (2014) and Left to Solve (Nov 2026) are recursions, not direct formulas.

Classification of the ranked claim: PARALLEL-WORK.

## 6. Reproducibility

No computation in the proof and none bundled. The packet's described replay (n ≤ 7 and randomized
cases) is not bundled. My scratch checks are listed in §2 and recorded in the proof file.

## 7. Changes made

- 75c2aa6 [Wave 44.2] Credit He's parallel Zenodo note, HRY rearrangement theorem and prior recursions

## 8. Open gaps and coordinator requests

No open gap.
- Add the "Independent overlapping work" notice for Z. He, Zenodo 10.5281/zenodo.25034121 (v1.0, created 2026-12-10 05:38 UTC) with `review/tools/overlap_notices.py`. The candidate match in the prompt is confirmed theorem by theorem.
- `catalog.tsv` credit column: "Same direct count (one closed form) in Z. He, Zenodo 10.5281/zenodo.25034121 (created 10 Dec 2026, 05:38 UTC). Recursive evaluations: hmakholm, MSE 683109 (2014); Left to Solve borrow-table DP (Nov 2026). Rearrangement companion: Huczynska–Rakhmonov–Yip, arXiv:2609.07855, Thm 4.9 and Cor. 4.2."
- `catalog.tsv` scope / `RANKING.md` blurb: "MathOverflow 484868: direct dyadic-shell formula for XOR triples of upper binary intervals (the same count is in He's Zenodo note of 10 Dec 2026), with an O(n²)-term formula for arbitrary intervals and a base-p difference formula; the extremal companion is Huczynska–Rakhmonov–Yip's rearrangement theorem."
- Rank 226: the headline is shared with a parallel note that has a simpler closed form, and the companion is known. Consider moving it down.
- ARCHIVE-REQUESTS: the described replay is not bundled.
