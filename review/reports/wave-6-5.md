---
id: Wave 6.5
rank: 252
path: partials/wave-6-5-hamiltonian-eulerian-exact-mean/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — question: Dvořák, Barbados 2019 #1 and Cycles and Colourings 2025 Problem 2.1 (arXiv:2511.02892); no earlier moment computation found
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: For two independent uniform directed Hamiltonian cycles with the cycle orientation, the signed Eulerian count Z has E[Z] = 0 (n odd) and 4 + 4 binom(2s,s)^{-1} sum_{j<s} binom(2j,j) → 16/3 (n = 2s); proof checked, formula and the mean coefficient μ_k reproduced independently through n = 8; the partial does not touch the probability question, as it says.
---

## 1. Statement reviewed

σ, τ independent uniform directed Hamiltonian cycles on [n]; Z = #even − #odd Eulerian arc subsets
of the directed union (parallel arcs distinct, empty set included). Claim: E[Z] = 0 for odd n and
E[Z] = 4 + (4/binom(2s,s)) Σ_{j=0}^{s−1} binom(2j,j) for n = 2s, tending to 16/3. Source: Dvořák's
problem in the 2019 Barbados list (page fetched; it fixes exactly this orientation, "directing
edges along each of the cycles", and asks whether Pr[EE = EO] = O(1/√n) or o(1)) and Problem 2.1
of arXiv:2511.02892 (PDF read; asks whether the Alon–Tarsi coefficient is a.a.s. nonzero and says
its expected value is zero). The entry is a partial result (first moment only) and says the
probability is not addressed; catalog and ranking wording ("Computed the parity-imbalance first
moment … special mod-four sufficient conditions. The probability of exact balance is
unresolved.") is accurate. The remark that the 2025 zero-mean statement does not apply to the cycle
orientation at even n is correct: the 2025 note fixes no sign convention, and with the cycle
orientation the mean is ≈ 16/3. No Lean entry.

## 2. Correctness

Main file read in full. Coefficient extraction and independence ✓; reversal of σ multiplies P_σ by
(−1)^n ✓. For n = 2s: the bit description (exponent at i is 1 − b_i + b_{σ^{-1}(i)}) forces
alternation of 0s and 2s, the alternation probability k!(k−1)!/(2k−1)! = 2/binom(2k,k) ✓, the
uniform weak-composition description of the gaps ✓, the signed sum [z^{2s−2k}] (1−z²)^{−k} =
binom(s−1, k−1) ✓, hence μ_k ✓; squaring and counting (2s)!/(k!²(2s−2k)!) vectors gives
4 binom(2s−2k, s−k)/binom(2s,s) ✓; limit by dominated convergence with ratio ≤ 2^{−ℓ} ✓.
Independent check (my own script, scratch): direct enumeration of Eulerian arc subsets with σ
fixed and all τ, n = 3..7: E[Z] = 0, 6, 0, 29/5, 0 = formula; and for n = 8 my own enumeration of
all 5040 cycle polynomials gives E[Z] = 198/35 = formula, with every mean coefficient equal to μ_k
(3.7 s).
Supporting files (not part of the catalog claim), read for coherence with the analytic steps
checked: second moment — the transfer-matrix identity C_{α,β} = t_m/multinomial, the Dirichlet
moment identity, the eigenvector bound ‖R(v)‖² ≤ 3/2, the localization and the O(r^{15}) cap
estimate are consistent (I re-derived the Dirichlet normalization and the exponent bookkeeping
n^8 · n^{−15/2} = n^{1/2}; numerically, the maximum of ‖R(v)‖² over unit v and of ρ(T(y))² over
unit y both come out 1.5000, 300 and 200 random starts); triangle fusion — the Plücker identity
checked by hand, the sampling argument (fixed reversal vector gives a uniform τ) ✓, n/(n)_r ✓;
the mod-4 parity input is the Fleischner–Stiebitz theorem as generalized by Petrov (abstract
read only).

## 3. Edge cases and hypotheses

n = 3 (multigraph, odd) included in the replay; n = 2 is degenerate and not needed. "Keep parallel
arcs distinct" is the convention under which Z equals the polynomial coefficient ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Barbados 2019 open problems (Dvořák #1) | question, orientation convention | page fetched and read |
| arXiv:2511.02892, Problem 2.1 | restatement; zero-mean remark | PDF read (§2) |
| Alon–Tarsi, Combinatorica 12 (1992) (added) | coefficient correspondence | standard; reference as listed in arXiv:2511.02892 |
| Petrov, arXiv:1512.06205 | supporting file: cycle-plus-triangles parity | abstract read |

## 5. Prior work

Zenodo: `"2511.02892"` (0), `"Alon-Tarsi" AND random AND "4-regular"` (0), `"Alon-Tarsi" AND
"Hamiltonian cycles"` (0), `"Eulerian subgraphs" AND "Hamiltonian cycles"` (0), `"3-choosable" AND
"4-regular"` (0), `"Cycles and Colourings"` (0), `+Alon +Tarsi` (20: Alon–Tarsi/Jaeger and
Latin-square notes, nothing on random 4-regular graphs), `"Eulerian subgraphs"` (2, unrelated),
`"cycle-plus-triangles"` (0). Web: the only recent work citing the question is arXiv:2610.41820
(Alon–Tarsi number of 4-regular circulants, 30 Oct 2026; abstract and the relevant passage read),
which only restates it as open. The arXiv API was rate-limited during this review, so I could not
run date-sorted arXiv queries; web search covered arXiv titles. Classification NO-EARLIER-MATCH.

## 6. Reproducibility

`python3 checks/check_hamiltonian_eulerian_mean.py` → n = 4..7 lines (6, 0, 29/5, 0), exit 0,
0.15 s; `python3 checks/check_hamiltonian_eulerian_second_moment.py` → n = 7..10 rows, exit 0,
0.2 s; `python3 checks/check_hamiltonian_eulerian_triangle_fusion.py` → "180 cubes passed …",
exit 0, 0.5 s. All SANITY-ONLY. Fixed the replay command path in the main file and added a
Reproducibility section.

## 7. Changes made

- e6e94e6 [Wave 6.5] Add prior-work and replay sections; fix replay path
- [Wave 6.5] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap in what is claimed. The source question (Pr[Z = 0] → 0) remains open, as the entry
says. Requests: none for shared files; the catalog row is accurate. Rank 252 fine for a
first-moment partial.
