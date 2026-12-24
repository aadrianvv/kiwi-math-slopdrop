---
id: Wave 52.8
rank: 188
path: results/discrete-geometry-and-tilings/wave-52-8-uniform-triangular-prism-minimum-dimension/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NEW-EXTENSION — Z^3 exclusion and Z^5 example in the 2021 MSE answer; Z^4 nonexistence asserted without proof in a 6 Mar 2021 comment; written Z^4 proof and height-ratio criterion not found elsewhere
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: A uniform triangular prism has integer vertices in Z^n iff n ≥ 5, and a right prism with equilateral base and squared height ratio T > 0 is rational in Q^4 iff in Q^3 iff 2T = s² + 3r²; the Lean statement is exactly this, and the credits to the MSE answer and the unproved comment are correct.
---

## 1. Statement reviewed

Theorem: (a) for every n, there are u, v, w ∈ Z^n with |u|² = |v|² > 0, 2u·v = |u|², u·w = v·w = 0,
|w|² = |u|² (a uniform triangular prism with vertices 0, u, v, w, u+w, v+w) iff n ≥ 5; (b) for rational
T > 0, such a configuration with |w|² = T|u|² exists in Q^4 iff in Q^3 iff 2T = s² + 3r² with s, r ∈ Q
(and in Z^n iff in Q^n by clearing denominators). For irrational T no rational realization exists
(T is a ratio of rational Gram entries) — stated in the file, not formalized.

Source: Kagey, MSE 4039962 (opened via the SE API, question, answer and all comments read): "Do there
exist uniform triangular prisms with all vertices in Z^3? If not, can it be done in Z^4, Z^5, etc?"
(a) answers the whole question (minimum dimension 5); (b) is an extension. Translating a lattice
vertex to 0 is harmless, so "vertices in Z^n" ⇔ u, v, w ∈ Z^n ✓.

Lean (`formalization/KiwiLean/Wave52_8.lean`, statements only): `Prism n T` is exactly the Gram
conditions above over ℚ; `LatticePrism n T` the same with integer vectors; `uniform_dimension (n) :
LatticePrism n 1 ↔ 5 ≤ n` is (a); `ratio_classification` / `lattice_ratio_classification (hT : 0 < T)`
give `Prism 4 T ↔ Prism 3 T` and `Prism 4 T ↔ ∃ s r, 2T = s² + 3r²`, i.e. (b). `#print axioms` lines are
present. The SCOPES.md row ("integer-lattice dimension threshold and the 3D/4D height-ratio
classification") and the ✅ badge describe this accurately. No mismatch.

## 2. Correctness

Basis Lean. The writeup was read for coherence: quaternion rescaling to side² = 2, rational
Householder normalisation to u₀ = (1,1,0,0), v₀ = (1,0,1,0), w = (r,−r,−r,s), the 3-adic descent at T = 1,
and the Eisenstein-norm argument in Q^3. These match the Lean structure (`product`, `similarity`,
`normalize`, `norm_necessary`, `norm_sufficient`, `pad`). Not re-read line by line.

## 3. Edge cases and hypotheses

T ≤ 0 excluded (degenerate); irrational T impossible (textual remark); n ≤ 2: covered by padding
monotonicity in `uniform_dimension`.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MSE 4039962 and answer 4040124 (RavenclawPrefect, 25 Feb 2021) | question; Z^3 exclusion, Z^5 example | opened via SE API, read in full |
| comment by cnikbesku, 6 Mar 2021 ("In Z^4, there is no solution too") | unproved assertion credited | opened via SE API |
| MSE 4046005 (2 Mar 2021), MO 385361 (2021) (added) | context only | opened via SE API, answers read |
| Lagrange four-square theorem, quaternion norm identity | rescaling | standard |

## 5. Prior work

Queries: SE API (question, answers, all comments on question and answer, linked and related
questions); MO 385361 answers; Zenodo `"4039962"` (0), `"uniform triangular prism"` (0),
`"triangular prism" AND description:lattice` (3, unrelated), `"triangular prism" AND
description:"Z^4"` (0), `description:prism AND description:Kagey` (0); arXiv `abs:"triangular prism" AND
abs:lattice`, `abs:"uniform triangular prism"`, `abs:"lattice embedding" AND abs:polytope AND
abs:rational` (nothing relevant); web search on lattice embeddings of uniform polyhedra (only
Deza–Shtogrin ℓ₁-embeddings, a different notion).

Findings: Z^3 impossibility and the Z^5 example are in the 2021 answer (credited); Z^4 impossibility is
an unproved 2021 assertion (credited). The general MO 385361 result embeds any rational-distance
configuration of affine dimension d in Q^{d+3} (here Q^6) and does not decide n = 4 or 5. The Z^4 case
is a routine Hasse–Minkowski computation in principle (the asserting user's MSE 4046005 asks for that
procedure), but no written proof or the T-classification was found. Class NEW-EXTENSION: what is added
is a written proof of the Z^4 case and the Q^3 ⇔ Q^4 ⇔ norm criterion. No Zenodo/arXiv overlap.

## 6. Reproducibility

Lean closure: `formalization/KiwiLean/Wave52_8Closure.lean` packages the exact dimension threshold and both height-ratio equivalences. `formalization/replays/check-wave52-8.sh` rebuilds both modules from empty local oleans with warnings as errors and `--error=hasSorry`; all 3 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE52-8-SCOPE.md`.

No bundled computation; the proof is analytic and Lean-checked.

## 7. Changes made

- 722aa72 [Wave 52.8] Pin down MSE credits and add campaign header
- 9616ab0 [Wave 52.8] Fix answer date
- (this report) [Wave 52.8] Add review report

## 8. Open gaps and coordinator requests

None. Catalog scope/credit text is accurate; optional credit refinement: "Credits RavenclawPrefect's 25 Feb 2021 MSE answer (no Z^3, Z^5 example) and cnikbesku's 6 Mar 2021 comment asserting no Z^4 without proof; retained scope is the written Z^4 exclusion and the Q^3/Q^4 norm criterion." Rank 188 looks reasonable.
