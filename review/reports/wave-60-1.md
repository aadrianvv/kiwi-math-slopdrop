---
id: Wave 60.1
rank: 94
path: results/analysis-probability-and-optimization/wave-60-1-exact-jensen-stability-on-finite-grids/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — TheoremDB P2550 (open; 1/2 ≤ C_8 ≤ 711/128, Kominek 1989 setting); continuous analogue Laczkovich 1999
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: C_256-grid constant = 1 and the uniform bound C_N ≤ 1 are Lean-checked; the hand-proved witnesses for all other N (doubling orbits, multiples of p, N = 8) and C_2 = 1/2, C_4 = 5/6 are correct; added prior-work and reproducibility sections.
---

## 1. Statement reviewed

On {0,…,N}, N ≥ 2, δ(u) = max |u_j − (u_a+u_b)/2| over a + b = 2j (all grid points), d(u) =
min over affine ℓ of max |u − ℓ|. Claim: C_N = sup d/δ equals 1/2 (N = 2), 5/6 (N = 4), 1
otherwise; in particular C_8 := C_256 = 1. Source TheoremDB P2550 (fetched): defines exactly this
on D = {k/256}, same-parity tests, asks for the exact rational value with primal data and a dual
certificate; status open, bounds 1/2 ≤ C_8 ≤ 711/128. The entry answers it exactly (rescaling is
immaterial) and adds all N. Lean (`formalization/KiwiLean/Wave60_1.lean`, statements read):
`affine_approximation` — for every N ≥ 2, MidpointBound N u ε ⇒ ∃ affine fit with error ≤ ε (i.e.
C_N ≤ 1 for all N); `sharp_jensen_256` / `sharp_dyadic_jensen_256` — the upper bound at N = 256 in
index and in i/256 coordinates plus the L = 255, p = 5 witness with defect exactly 1 and no fit
better than 1. So Lean covers C_256 = 1 and the universal upper bound; the 🟡 badge and the
SCOPES text ("Exact constant at denominator 256 and the uniform upper bound are checked; the
all-grid classification is not formalized") are accurate. The Lean upper bound goes through
Helly's theorem rather than the text's orbit certificate; the P2550 request for an explicit
rational dual certificate is met only by the text's description (orbit coefficients / 2), not by
a bundled certificate.

## 2. Correctness

Lean-covered parts not re-read line by line (orbit unrolling checked for coherence: coefficient
sum exactly 2 on entering a cycle). Read in full: witness 1 (doubling-orbit class closed under
b ≡ 2j mod N, covering both endpoints 0 and N; the (0, N/2, N) test has midpoint value 1);
witness 2 (existence of odd p ∈ (N/4, N/3] for N ≥ 32, N − L < p, parity of L, next multiple
L + p > N); witness 3 (N = 8, all six odd pairs checked by hand); N = 2 and N = 4 (all tests and
all span-2/3/4 chords; witness (0, 3/2, 1, −1/2, 0) has δ = 1 and chord deviation 5/3). Quick
recompute (not bundled): brute-force δ of witnesses 1–2 for 3 ≤ N < 300 (N ≠ 4, 8): all δ ≤ 1;
witnesses for N = 8 and N = 4 have δ = 1.

## 3. Edge cases and hypotheses

N = 3 (non-power of two, witness (0,2,2,0)), N = 16 (special L = 15, p = 5), N = 2, 4, 8
handled separately; every N ≥ 2 is covered. Trivial tests a = b are harmless.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| TheoremDB P2550 | target, bounds | opened (WebFetch) |
| TheoremDB R217 | Chebyshev alternation reformulation | opened: "established", support "reported", no replay; the identity is classical and the text sketches its proof |
| Kominek, Demonstratio Math. 22 (1989) | (added) source setting | as cited by P2550; not opened |
| Laczkovich, Aequationes Math. 58 (1999) Thm 3 | (added) continuous analogue | via Castillo et al. arXiv:math/0505291 (opened, Prop. 5 quotes Thm 3: 1-Jensen on a 1-dim convex set is within 2 of a Jensen function) |

## 5. Prior work

Queries: web "Laczkovich 'local stability of convexity, affinity and of the Jensen equation'
Aequationes constant interval"; arXiv API `abs:Jensen AND abs:stability AND abs:finite AND
abs:grid`, `abs:"approximately affine" AND abs:midpoint AND abs:discrete`, `abs:"Jensen equation"
AND abs:"optimal constant"`, `abs:midpoint AND abs:Hyers-Ulam AND abs:integers` (no relevant hits);
TheoremDB P2550 literature audit (R214) also found none. `NO-EARLIER-MATCH`.

## 6. Reproducibility

No bundled script; none needed (proof is by hand, N = 256 also in Lean). Lean not built (brief).
Added a Reproducibility section stating what Lean checks and what is hand-proved.

## 7. Changes made

- a227f75 [Wave 60.1] Add prior-work and reproducibility sections
- (this commit) [Wave 60.1] Add review report

## 8. Open gaps and coordinator requests

None. No Lean-statement mismatch. Rank 94 reasonable (exact answer to an open TheoremDB problem,
elementary).
