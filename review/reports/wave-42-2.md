---
id: Wave 42.2
rank: 46
path: results/analysis-probability-and-optimization/wave-42-2-random-matrix-walk-singularity/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — same theorem in a later record, He, Zenodo 10.5281/zenodo.25038366 (created 10 Dec 2026, after this collection's public release); MO 453553 comments give n=2 recurrence and the Katznelson-count heuristic (Duke 1993) for n≥3
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The translated-box singular count, the Poisson-occupation escape argument for n≥3 with its finite-horizon error, and the Doob-transform proof of the n=2 infinite mean are correct; fixes were to citations (Katznelson 1994 only by a JSTOR link, Duke 1993 unnamed), the scope line and replay documentation.
---

## 1. Statement reviewed

Walk on n×n integer matrices: M_0 = I_n, each step adds 1 to a uniformly chosen entry; τ = first
step with det M = 0 (∞ if none). Claims: (i) Eτ = ∞ for every n ≥ 1; (ii) P(τ = ∞) is 1 for
n = 1, 0 for n = 2, in (0,1) for every n ≥ 3; (iii) for n ≥ 3, P(τ = ∞) = lim A_L/n^{2L} with
A_L the exact count of singularity-avoiding length-L histories, and
0 ≤ A_L/n^{2L} − P(τ=∞) = O_n(L^{1−n/2}(log L)^{C_n}). Source: MO 453553 (2023, fetched via the
Stack Exchange API) asks exactly (1) the expected number of steps until singular and (2) the
probability of never becoming singular, from I_n, "nontrivial even for n=2". The entry answers
both questions qualitatively for every n (no closed form for the n ≥ 3 probability, as stated).
The scope line omitted the n = 2 infinite mean, which is part of the retained contribution;
corrected.

## 2. Correctness

Read in full:
- Translated-box singular count O_n(R^{n²−n} log 2R): row differences; rank ≤ n−2 case via the
  fixed-rank count T^{kn} for n×(n−1) (transpose) matrices of rank k ≤ n−2, giving
  R^{n(n−2)}·R^n; rank n−1 case: first row forced into v^⊥, Λ = v^⊥ ∩ ℤ^n has covolume |v| and
  n−1 independent vectors of length O(R) (the differences), so any region of diameter O(R) in
  the hyperplane holds O(R^{n−1}/|v|) points regardless of translation; dyadic sum over
  primitive |v| ≤ C R^{n−1} gives the log. Correct, and the uniformity in u is genuine.
- n ≥ 3 escape: Poisson point-probability bound C(1+t)^{−1/2} per entry; concentration radius
  and R ≤ C√t (log t)² for t ≥ T_K = K²/(log K)⁴ (checked: log t ≥ log K for large K, so
  K ≤ √t (log t)²); occupation probability ≤ C t^{−n/2}(log t)^{C_n}; strong-Markov bound
  P(hit after T_K) ≤ n²∫_{T_K}^∞ P(singular at t) dt (holding time Exp(n²)); integral → 0 for
  n ≥ 3. Before T_K: σ_min(KI + tJ) = K (eigenvalues K, K + nt), Doob L² maximal inequality per
  entry gives failure O(T_K/K²) = O((log K)^{−4}); on the complement ‖E‖ ≤ n·K/(2n) < K.
  Transfer from I_n by diagonal increments; hit with positive probability via E_12, E_21.
- Error bound: Lth jump time ~ Gamma(L, n²) with mean 2T, so P(before T) is exponentially small;
  remaining hits after T bounded by the occupation integral; gives L^{1−n/2}(log L)^{C_n}.
- n = 2 infinite mean: identity 4 det = SX − RC (rechecked by hand and by the replay);
  (ΔX, ΔR) uniform on {±1}², ΔC = ΔXΔR; under the h-transform (up-probability (x+1)/(2x)) 1/X is
  a martingale for x > 1 and supermartingale at 1; E_Q[1/X_t] = P(τ_0 > t)/X_0 ≤ C/√t; dyadic
  block sum O(log K/√K); Hoeffding tails for R and C conditional on X give O(S_0^{1−D/2}); on the
  good event SX > D S log S ≥ |RC|, so det > 0; E_Q X_L² = X_0² + 3L and Markov give
  P(τ > L) ≥ X_0/(4√(X_0²+3L)), whose sum diverges. All steps check.
Read for coherence only: the exact-count recurrence definition (elementary).

## 3. Edge cases and hypotheses

n = 1: τ = ∞ a.s., so Eτ = ∞ trivially (stated). The count lemma is used with R ≥ 1 (log 2R
positive). The point-probability bound is used for diagonal entries K + Poisson(t), same bound.
The occupation bound for K = 1 (needed for the error term) only uses large t, as written.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 453553 (question, comments by 1001, Amitay, Bogdanov, Stanley, YCor) | source; n=2 recurrence; heuristic | opened (API), all 7 comments read |
| Katznelson, Proc. AMS 120 (1994) 667–675, DOI 10.1090/S0002-9939-1994-1169034-3 | fixed-rank count T^{kn}, n > m > k | AMS page refused (403); JSTOR link returned a bot challenge; statement checked as quoted in Gargava–Serban–Viazovska–Viglino arXiv:2510.11673 Thm 1 (opened); metadata via Crossref. Original wording: "[Katznelson's rectangular fixed-rank count](https://www.jstor.org/stable/2160455)" |
| Katznelson, Duke Math. J. 69 (1993) | singular-matrix count (Amitay's comment) | DOI from the comment; not opened; now credited, not used as a black box |

## 5. Prior work

Queries: web "random walk on integer matrices increase uniformly random entry probability never
singular"; web "'random walk' matrix 'until singular' ... mathoverflow 453553"; arXiv API
`all:singular AND all:matrices AND all:"random walk" AND all:entries`, `ti:singular AND
ti:integer AND ti:matrices`, `abs:Doob AND abs:determinant AND abs:"random walk"`; MO linked
questions (none) and MO search "random walk matrix singular entry". Nothing addresses this walk;
closest are the MO comments (n=2 a.s. hit; union-bound heuristic) and the hitting-time literature
for random 0/1 matrices (different process). `NO-EARLIER-MATCH`.

## 6. Reproducibility

Proof relies on no computation. `python3 checks/random-matrix-walk-replay.py` from the entry
directory: exit 0, 0.03 s, prints the n=2 and n=3 survival counts and the pass line (matches the
baseline). Added a Reproducibility section with command and expected output.

## 7. Changes made

- 137b608 [Wave 42.2] Fix prior-work credit: Katznelson DOIs, comment credit, scope line
- a65d41e [Wave 42.2] Add replay documentation
- (this commit) [Wave 42.2] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None. `catalog.tsv` scope/credit column replacement: "Credits the 2023 MO 453553 comments for n=2
zero escape (lattice-walk recurrence) and the Katznelson-count heuristic for n≥3; retained scope
is the n=2 infinite mean, rigorous positive escape for n≥3, and the finite-horizon recurrence
with error bound." Rank 46 looks reasonable.

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.25038366 (record created 10 December 2026, 08:00 UTC, after this
collection's public release at 07:26 UTC), Theorem 1, states the same theorem ($\mathbb E\tau=\infty$ for all $n$;
escape probability 1, 0, in $(0,1)$) by the same translated-box count and Poisson embedding, with a
different survival bound for the $n=2$ mean. Its finite-horizon error is explicit but of order
$k^{-1/4}$, slower than the entry's $L^{1-n/2}$ up to logarithms. The verdict is unchanged; the
prior-work class is now KNOWN-RESULT. The comparison is recorded in `review/notes/zenodo-compare-reviewed.md`.
