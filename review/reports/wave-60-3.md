---
id: Wave 60.3
rank: 234
path: self-posed/wave-60-3-directed-grid-overlap-sharp-asymptotics/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends the square limit e^(-2) of MO 463479 (heuristic 2024; Lean proof merged 4 Dec 2026 in open-math-agents) to a uniform rectangular two-term asymptotic; no earlier match for the correction
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: f(N,M) = e^(−μ)(1 + (g(u)+g(v))/n + O(n^(−2))) uniformly for N, M ≥ 2; the overlap counts and the cancellation were rechecked exactly, the factorial-moment/Bonferroni argument is coherent, and Monte Carlo (up to 10×10, 4·10^7–10^8 samples) is consistent with the first-order term.
---

## 1. Statement reviewed

For the N×M grid (n = NM, N, M ≥ 2), f(N,M) = probability that a uniform permutation of cells maps no
horizontally adjacent ordered pair to a horizontally adjacent pair and no vertically adjacent pair to a
vertically adjacent pair (Bradley's definition, MO 463479, read via the Stack Exchange API with its
answer and comments). Claim: with u = 1−1/M, v = 1−1/N, μ = n(u²+v²)/(n−1) = E[X],
f = e^(−μ)(1 + (g(u)+g(v))/n + O(n^(−2))), g(z) = (z−1)(2z−1)(z²−z+1), with an absolute constant;
for squares f(s,s) = exp(−2(s−1)/(s+1))(1 − 2/s³ + O(s^(−4))). The source asks to "estimate f(N,M) as N,M
grow"; this is a self-posed sharpening, correctly labelled. Catalog/RANKING wording ("uniform two-term
rectangular directed-grid avoidance asymptotic; first exact-mean square correction is -2/s^3; leading
limit already public Lean") matches. No Lean formalization of this entry.

## 2. Correctness

Read the whole argument for coherence and in full: the factorial-moment expansion (1) (first-order
inclusion–exclusion over bad slot pairs, single-wedge term with probability 1/(n)_(2k−1)), the bound for
larger compatible components (vertex excess z−2 ≥ (q−1)/4 using that the grid has no triangles; walk
encoding giving ≤ n² C^q per component; the binomial/factorial bookkeeping), the Bonferroni truncation at
L = ⌊10 log n/log log n⌋, the summation (Σ(−1)^k λ^k (2k(k−1)+k)/k! = e^(−λ)(2λ²−λ), Σ(−1)^k C(k,2)λ^(k−2)/k!
= e^(−λ)/2), and the shift from λ to μ. The error bounds use only bounded degree and are uniform in the
shape; for small n the statement holds by enlarging the constant (f ≤ 1, μ ≤ 8/3) — not said in the text
but immediate.

Recomputed exactly (bundled script): I_HH = n(5u−2), I_VV = n(5v−2), I_HV = 4nuv, D = 2B − ΣI_ab², and
W = 2n²((2u−1)²+(2v−1)²+4u²v²) by brute force on 2×2, 2×5, 3×4, 4×4, 5×7 (and 6×6 in scratch); the
symbolic cancellation of u²v² terms and the identity "first-order coefficient = g(u)+g(v)"; the square
expansions 2g(1−1/s)/s² = −2/s³ + 6/s⁴ + … and μ(s,s) = 2(s−1)/(s+1).

Monte Carlo (scratch C program, xorshift RNG): n·(f e^μ − 1) against g(u)+g(v):
4×4: −0.140 ± 0.002 vs −0.203; 6×6: −0.159 ± 0.008 vs −0.191; 8×8: −0.135 ± 0.020 vs −0.167; 10×10:
−0.156 ± 0.032 vs −0.146; 3×12: −0.126 ± 0.008 vs −0.151; 5×9: −0.151 ± 0.012 vs −0.179. The residual
shrinks roughly like 1/n (0.063 at n = 16, about 0.03 at n = 36–45), consistent with an O(n^(−2)) error
in f, and the values are clearly away from 0, so the exact-mean Poisson term alone is not accurate to
O(1/n). This is evidence, not proof; the confidence is "medium" only because the combinatorial error
bound for general components was checked by reading, not by an independent computation.

## 3. Edge cases and hypotheses

N = 2 or M = 2 allowed (then g(1/2) = 0 for that direction). "Sufficiently large n" in (1) is absorbed in
the absolute constant. The torus version (Das's answer) is a different problem.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 463479 (Bradley 2024; Das's answer) | question; heuristic e^(−2) | opened via API, read |
| Left to Solve / open-math-agents `proofs/mo-463479.lean` (PR 165934, 4 Dec 2026) | credit for the square limit | statement file and proof file downloaded; `main_proof : Tendsto (fun N => f N N) atTop (𝓝 (exp (-2)))`; problem page gives merge date 2026-12-04 |
| Bonferroni inequalities | truncation | standard |

## 5. Prior work

Queries. Zenodo: `"463479"` (4, all unrelated), `"non-adjacent permutation"` (0), `"non-adjacent
permutations"` (0), `jigsaw AND permutation AND adjacent AND grid` (0), `"horizontally adjacent" AND
"vertically adjacent" AND permutation` (0), `permutation AND table AND "horizontally adjacent"` (0),
`grid AND permutation AND "preserved adjacency"` (0), `permuted grid AND adjacency AND Poisson` (3,
unrelated), `"directed grid" AND permutation` (1, unrelated), `"factorial moments" AND grid AND
permutation` (2, mesh patterns, unrelated), `tiles AND scrambled AND adjacent AND permutation` (1,
unrelated). arXiv full-text search: `random permutation grid adjacency preserved Poisson`, `jigsaw puzzle
permutation adjacent pieces probability`, `successions two-dimensional permutations grid`: nothing
relevant. MO page: one answer (heuristic), no later answers. `review/ZENODO-OVERLAPS.md`: no row.

The leading square limit is the MO conjecture, proved in Lean (merged 4 Dec 2026). The one-dimensional
analogue (permutations without successions) has classical second-order expansions; the method is
standard. No earlier source for the rectangular two-term formula or the −2/s³ correction was found.
Classification NEW-EXTENSION (extends the known leading limit).

## 6. Reproducibility

The entry had no checks (⬜). The proof relies on no computation. Added
`checks/check_grid_counts.py` (sympy): brute-force recount of I_ab, D, W on five grids and the symbolic
cancellation. Command `python3 checks/check_grid_counts.py` from the entry directory: exit 0, 3.9 s. The
Monte Carlo program is not bundled (evidence only). Status line left as ⬜; status_change ⬜→⚙️ is
requested.

## 7. Changes made

- 1c9cd2a [Wave 60.3] Add count/algebra replay, precise Lean credit and prior-work section
- (this report) [Wave 60.3] Add review report

## 8. Open gaps and coordinator requests

No open gap.
- Status ⬜→⚙️ (first bundled check).
- `catalog.tsv` credit column for Wave 60.3, replace with: "Credits Feb 2024 MO 463479 heuristics (Bradley, Das) and the Lean proof of the square limit exp(-2) in open-math-agents (proofs/mo-463479.lean, merged 4 Dec 2026); retained scope is the uniform rectangular second term and the square -2/s^3 correction."
- Rank 234 is reasonable for a self-posed second-order correction.
