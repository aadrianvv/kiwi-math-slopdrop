---
id: Wave 34.3
rank: 236
path: results/enumerative-combinatorics/wave-34-3-descent-set-odd-count/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — Z. He, Zenodo 25029547 (2026-12-10 02:11 UTC, f(63) by the same middle-rank cancellation) and 25030319 (2026-12-10 03:13 UTC, a different all-n half-cube Walsh formula); f(63) itself is Tikhomirov's MO comment of 6 Apr 2022; reduction is Chebikin–Ehrenborg–Pylyavskyy–Readdy 2009
replay: ADDED-PASS
computation_role: MIXED
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The two-consecutive-rank GF(2) formula for the number of descent sets with odd class size is correct (checked against brute force for up to five binary ones), but the question is Stanley's (misattributed to Amdeberhan), the f(63) value was already in a 2022 MO comment, and two Zenodo notes of 10 Dec 2026 overlap.
---

## 1. Statement reviewed

f(n) = #{S ⊆ [n−1] : β_n(S) odd}. With h = number of binary ones of n, B = proper part of the Boolean
lattice on h elements, m = 2^h − 2: f(n) = 2^(n−1−m)·#{D ⊆ B : number of chains in D (empty chain
included) is odd} (prior reduction). New claim: for h ≥ 3 and consecutive proper ranks r, r+1
(sizes u, v), f(n) = 2^(n−1−m)(2^m − Σ_D E(D))/2, the sum over subsets D of the other ranks, with
E(D) = ±2^(u+v−rank M) or 0 given by GF(2) consistency of My = a and Mᵀw = b. Plus f(63) =
2,290,502,554,263,486,464.

Source: MO 419698 (read via the Stack Exchange API with all comments). The asker is **Richard Stanley**
(5 Apr 2022), not Amdeberhan as the entry and catalog said; Amdeberhan only commented. Stanley asks "Is
there a nice formula, recurrence, etc., for f(n)?" The entry's formula is an exact expression valid for
all n, but its cost is still 2^(m−u−v) eliminations (2^56 at h = 7), so it is a computational reduction,
not a closed form; the file says what it removes, which is accurate. Catalog/RANKING text "Amdeberhan
MO419698 arbitrary-n rank formula for odd descent-class counts and exact n=63 value" misnames the asker
and presents the n = 63 value as a contribution although it was in a 2022 comment; replacement in
section 8. No Lean formalization.

## 2. Correctness

Read in full. Section 1 (prior): multinomial parity via no-carry addition (Lucas), chains in B, Boolean
inclusion–exclusion mod 2 — correct. Section 2: every chain meets each of the two consecutive ranks at
most once and nothing lies strictly between S ∈ X and T ∈ Y, so the chain-parity is the bilinear
polynomial c + aᵀx + bᵀy + xᵀMy; summing (−1)^Q over x forces My = a, then summing the affine phase over
the solution set gives 0 unless b ∈ row space of M (equivalently Mᵀw = b consistent), else
±2^u·2^(v−rank M). Correct; the sign is well defined. Section 3 (h = 6 evaluation with the 84 quadruple
types): read for coherence; not recomputed.

Independent computation (scratch, then bundled): f(n) for n ≤ 15 from exact β_n(S) (DP) reproduces
Stanley's list 1, 2, 2, 8, 8, 16, 32, 128, 128, 256, 512, 1024, 2048, 4096, 7424; the reduction holds for
n ≤ 15; the two-rank formula equals brute force for h = 3 (r = 1) and h = 4 (r = 1, 2) and gives
f(31) = 523108352 = 2^17·13·307 (CEPR Table 1) for h = 5, r = 2. The stated f(63) equals
(2^62 − 30,680,909,900,414,976)/2 and equals Tikhomirov's 2^36·11·1031·2939, and He's record 25029547
gives the same integer. I did not rerun the h = 6 computation.

## 3. Edge cases and hypotheses

h = 1 (f = 2^(n−1)) and h = 2 (f = 2^(n−2)) handled separately and correct; h ≥ 3 needed for two proper
consecutive ranks (r from 1 to h−2). n = 1 is the h = 1 case.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Stanley, MO 419698 and comments (Gessel, Tikhomirov, Taylor) | question, f(63), data | opened via API, read |
| Chebikin–Ehrenborg–Pylyavskyy–Readdy, JCTA 116 (2009), arXiv 0705.2451, §2, Table 1 | binary reduction, chain criterion | arXiv PDF opened; Thm 2.1, Lemmas 2.7–2.8, Table 1 read |
| Ehrenborg–Fox, arXiv 1408.6858 Thm 3.2, concluding remarks | parity via order complex; six-ones question (not cited by the entry; added) | PDF opened |
| Left to Solve page mo-419698 / PR #88642 | small values | page exists (HTTP 200); not read further |

## 5. Prior work

Queries. Zenodo: `"419698"` (1, unrelated), `"descent set" AND odd` (7, including **He 25029547**
and **He 25030319**, plus He 24958863 on descent counts modulo a prime, a different question),
`"descent set statistics" AND parity` (1: 25029547), `"descent set polynomial"` (1: 25029547),
`descent AND odd AND "binary expansion"` (both records), `"odd descent"` (25029547 and an unrelated
record). `review/ZENODO-OVERLAPS.md`: no row for this entry. MO thread read in full.

Findings:
- f(63) = 2^36·11·1031·2939: Tikhomirov's comment, **2022-04-06 21:49 UTC** — KNOWN for the value.
- Z. He, Zenodo 10.5281/zenodo.25029547, created **2026-12-10 02:11:19 UTC**, single version, PDF read:
  f(63) and ρ(63) = 33331199/2^26 via summing out the middle rank 3 (each triple gives an affine
  constraint) and then an affine phase sum over rank 4, with orbit reduction — the entry's two-rank
  mechanism at h = 6. Answers Ehrenborg–Fox's six-ones question; no general-h formula.
- Z. He, Zenodo 10.5281/zenodo.25030319, created **2026-12-10 03:13:56 UTC**, single version, PDF read:
  Theorem 1 gives an exact formula for every n (with the subset-size polynomial F_n(q)) via one Walsh
  transform over 2^N states, N = 2^(h−1) − 1, cost O((N+1)² 2^N); says f(63) is Tikhomirov's.
Both are inside the window 2 Dec – 10 Dec 2026 07:26 UTC: classification PARALLEL-WORK. Only in the entry:
the general two-consecutive-rank GF(2) formula (2^(m−u−v) terms, e.g. 2^56 versus He's 2^63-entry
transform at h = 7). Only in the records: the size refinement, the half-cube Walsh formula, the h = 6
orbit tables. The f(63) value is not new in either.

## 6. Reproducibility

The entry was ⬜ and described a C++ replay that is not in the repository. Added
`checks/check_odd_descent_counts.py`; `python3 checks/check_odd_descent_counts.py` from the entry
directory: exit 0, 1.3 s, all assertions pass (output lines listed in the proof file). Role MIXED: the
formula is proved and only sanity-checked; the h = 6 value depends on the unbundled computation, now
supported by agreement with two independent computations. Status line left as ⬜; ⬜→⚙️ requested.

## 7. Changes made

- 2c2cbef [Wave 34.3] Fix asker attribution, credit f(63) to Tikhomirov, add parallel-work credits and a replay
- (this report) [Wave 34.3] Add review report

## 8. Open gaps and coordinator requests

No mathematical gap.
- Run `review/tools/overlap_notices.py` for Wave 34.3 with Zenodo 25029547 (2026-12-10 02:11 UTC) and 25030319 (2026-12-10 03:13 UTC); add both to `review/ZENODO-OVERLAPS.md`.
- Status ⬜→⚙️ (first bundled check).
- `catalog.tsv` scope column for Wave 34.3, replace with: "Stanley MO 419698: an exact two-rank GF(2) formula for the number of descent sets with odd class size, valid for every n (removes two middle Boolean ranks from the summation); recomputes the known value f(63)."
- `catalog.tsv` credit column, replace with: "Question: R. Stanley (MO 419698, Apr 2022). Credits Chebikin–Ehrenborg–Pylyavskyy–Readdy (2009) binary-digit reduction, Ehrenborg–Fox (2014) parity theorem, Tikhomirov's Apr 2022 MO comment (exact f(63)), Taylor's comments and PR #88642 (n <= 6). Parallel work: Z. He, Zenodo 10.5281/zenodo.25029547 (f(63), same middle-rank cancellation) and 10.5281/zenodo.25030319 (a different all-n formula), both 10 Dec 2026. Retained scope: the general two-rank formula."
- `RANKING.md` blurb: "Stanley MO 419698: a two-rank GF(2) formula for the number of odd descent-set classes for every n; f(63) is a known value (Tikhomirov 2022)."
- Rank 236 is about right or slightly high: the formula is a computational reduction and the headline value is known.
