---
id: Wave 5.6
rank: 1633
path: results/enumerative-combinatorics/wave-5-6-consecutive-avoidance-not-entire/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: PARALLEL-WORK — the 254163 counterexample is also in He, Zenodo 10.5281/zenodo.25035614 (made public 10 Dec 2026); the infinite families are specific to this entry; Elizalde–Noy Prop. 6.5 (u=2, pattern 2413) and Ehrenborg 2014 reduction are the closest
replay: formalization/replays/check-wave5-6-cold.sh — strict seven-module cold replay, 39 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The all-odd (more generally, 2-adically congruent) shift set removes cluster cancellation, a periodic marked cluster gives finite radius, and Pringsheim plus Ehrenborg's meromorphic continuation give a pole; 254163 and every even length m ≥ 6 (indeed a density-one set of lengths) answer Elizalde–Noy Q7.2 negatively.
---

## 1. Statement reviewed

$P_\sigma(u,z)=\sum_n\sum_{\pi\in S_n}u^{c_\sigma(\pi)}z^n/n!$ (consecutive occurrences),
$\omega_\sigma=1/P_\sigma$. Elizalde–Noy (arXiv:1210.6061 = Adv. Appl. Math. 49 (2012) 351–374),
Question 7.2 verbatim: "Is $\omega_\sigma(0,z)$ an entire function for every pattern σ?"
Claims: (a) for σ = 254163, the Taylor series of $\omega_\sigma(0,z)$ has radius ≤ 8 and
$\omega_\sigma(0,\cdot)$ has a pole on the negative real axis; (b) same for the inflations σ_b,
b odd ≥ 5 (radius ≤ 8b); (c) for every m with m−1 = 2^s a, a odd ≥ 5 (all even m ≥ 6; a density-one
set) the explicit σ of length m has radius ≤ p+q and a pole on the ray $e^{i\pi/2^s}\mathbb R_{>0}$.

## 2. Proof read

- Cluster formula: Elizalde–Noy **Theorem 1.1** (file said "equation (1)", which is the index set
  $I^\sigma_{n,k}$) — citation fixed. **OK.**
- Shift set {3,5} for 254163: recomputed all five d by hand (d=3: 132=132; d=5 trivial; d=1,2,4
  fail as stated). **OK.** Parity: n−6 = sum of k−1 odd shifts. **OK.**
- Periodic word 36527418: windows at 1 and 4 standardize to 254163 (recomputed), gaps 3,5, last
  window ends at 8ℓ+1, windows cover and overlap, window length 6 < period 8 ⇒ distinct symbols;
  ∏n_i! extensions; multinomial ≤ 8^n. **OK.** Cauchy–Hadamard ⇒ radius ≤ 8. **OK.**
- Pole: sign of ω(0,−z) coefficients recomputed ($-(-1)^n(-1)^{n+1}=1$). Positive radius (also
  ≤2^n n! clusters). Pringsheim. Ehrenborg EJC 41 (2014) Theorem 1.1: $Q(z)=z^m\langle(I-zT)^{-1}
  \kappa,\mu\rangle$ is meromorphic on ℂ (compact $T^m$, eigenvalues accumulate only at 0), so
  $P_\sigma(0,z)$ and its reciprocal are meromorphic on ℂ; the Pringsheim singularity is a pole.
  **OK**; made explicit, and credited Ehrenborg's Prop. 2.1 (reduction of Q7.2 to zeros of P).
- Inflation family: τ_b = (2,b,1,b−1,…,3) has only the trivial overlap and is neither ⊕- nor
  ⊖-decomposable (checked each cut); unaligned length-b windows straddle two value-separated
  intervals, so they standardize to a sum/skew sum ≠ τ_b; aligned overlaps reduce to 254163's.
  Shift set {3b,5b,6b−1}, all odd. Periodic inflated word has period 8b > 6b. **OK.**
- Density-one construction: length count, ascent positions, unique nontrivial overlap length h
  (requires m ≥ 2h, true as a ≥ 5), p = d(a−2), q = da both ≡ d mod 2d, congruence
  $(n-m)/d\equiv k-1$; merge of the two windows: I recomputed the orders on the intersection
  (residues p+1 < 1 < m < m−1 < … < p+2 in both windows; needs 3 < m−h+1). Added the missing
  remark that p+q = 2m−h−1 ≥ m, so windows carry distinct symbols. $\zeta^n(-1)^k=-\zeta^m$
  recomputed. Exceptional lengths m−1 ∈ {2^s, 3·2^s}, O(log M) of them. **OK.**

## 3. Edge cases and hypotheses

m = 6 is the s = 0, a = 5 case and reproduces 254163. Ehrenborg's framework needs pattern length ≥ 2
(fine). Radius bounds (≤ 8, ≤ 8b, ≤ p+q) are crude but only finiteness is needed. The pole is on
the negative axis only for s = 0; for s ≥ 1 it is on the ray of angle π/2^s, as stated. No claim
about 2413 at u = 0 or the remaining sparse lengths — matches the file.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Elizalde–Noy arXiv:1210.6061, Thm 1.1, Prop. 6.5, Q7.2 | cluster formula, weighted precedent, question | opened and read |
| Ehrenborg, EJC 41 (2014) 262–265, Thm 1.1, Prop. 2.1 | meromorphic continuation of $P_\sigma(0,z)$ | opened and read (author's PDF) |
| Pringsheim; Cauchy–Hadamard | singularity at the radius; radius bound | classical |
| Elizalde survey arXiv:1504.07265 §5.1 | status of the question (open in 2015) | opened and read |

## 5. Prior work

Queries: web "consecutive pattern avoidance 'entire function' inverse exponential generating
function Elizalde Noy question answered not entire"; arXiv title search `ti:"consecutive patterns"`
(all results through 2026-12; read Elizalde survey 1504.07265, Beaton–Conway–Guttmann 1704.08839,
grep of 2511.02442). Ehrenborg (2014) is the only later work on Q7.2 found; it is a reduction, not
an answer. Classification NO-EARLIER-MATCH. GitHub comparison not repeatable from this environment.

## 6. Reproducibility

Computation is SANITY-ONLY (all shift sets are derived by hand). Bundled
`check_consecutive_not_entire.py`: 23 s, PASS, output as documented (233 = 244 − 11 lengths below
250, recomputed). Added `checks/independent_series_check.py`: avoidance counts by a rank-vector
transfer method vs. cluster numbers as linear extensions; checks $1/P=1-z-R(-1,z)$, no cancellation
and nonnegative ω(0,−z) coefficients through z^14 (coefficients ×n!: 1,−1,0,0,0,0,1,0,0,−2,0,−105,5,0,2198);
exact cluster counts for ℓ = 1, 2 (2 and 19824) exceed the ∏n_i! bounds (2 and 768). 34 s, PASS.
Added `checks/REPLAY.md` with hashes.

## 7. Changes made

- 8c9703d [Wave 5.6] Add precise statement of Question 7.2 and fix cluster-formula and Ehrenborg citations
- 3984df2 [Wave 5.6] Expand prior-work credit and add reproducibility section
- 77d141b [Wave 5.6] Add independent series check and REPLAY.md

## 8. Open gaps and coordinator requests

No open gaps, no scope change. Optional `catalog.tsv` refinement for Wave 5.6
`credit_and_scope_notes`: `Negative answer to Elizalde–Noy Q7.2 at u=0 (254163; all even m ≥ 6; density-one set of lengths). Uses the cluster formula (EN Thm 1.1) and Ehrenborg's meromorphic continuation (EJC 2014), which reduced Q7.2 to zeros of the avoidance EGF; Elizalde–Noy's Prop. 6.5 is the u=2 precedent.`

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.25035614 (record created 10 December 2026, 06:27 UTC, after this
repository's first commit), Theorem 1, gives the same counterexample 254163 to Elizalde–Noy Question
7.2 at $u=0$ by the same argument (radius between 1/2 and 8, zero of the continued avoidance EGF at
$-R$). The entry's infinite families (inflations, every even length $m\ge6$, a density-one set of
lengths) are not in the record. The record listed in `review/ZENODO-OVERLAPS.md`, 25063796, does not
overlap. The verdict and the prior-work class are unchanged. The comparison is recorded in `review/notes/zenodo-compare-reviewed.md`.

## Ranked-closure campaign audit (2026-12-25)

Added `wave5_6_ranked_closure`, using the direct actual-count/cluster-coefficient development to prove the literal 254163 counterexample, radius at most eight, no entire reciprocal germ, every even length from six, and the sparse-exception family. This avoids making the separate 37-module meromorphic-continuation development a premise of the ranked closure.

The strict seven-module cold replay exited zero with 39 reports using only `propext`, `Classical.choice`, and `Quot.sound`. External Python checks remain sanity-only. See `formalization/WAVE5-6-SCOPE.md`.
