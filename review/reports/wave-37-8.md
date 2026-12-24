---
id: Wave 37.8
rank: 224
path: results/enumerative-combinatorics/wave-37-8-semipermutation-eulerian-transform/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — formula (1) is Gaiffi–Interdonato arXiv 2601.17945v2 (27 Sep 2026) Remark 5.15 in coefficient form; EGF, variance obstruction and L=2,3 classification not found earlier; later Zenodo 25058577 (10 Dec 2026 15:21 UTC) has the variance part
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The fixed-length formula (1) is already in Gaiffi–Interdonato v2; the joint EGF (2), the summed OGF (3), the variance identity Var = (n+1+L(L−1))/12 with the obstruction L(L−1) > 2n−4, and the classification "L=2 real-rooted only for n=4,6,8, L=3 never" all check independently and are the retained content.
---

## 1. Statement reviewed

B(n,k;t) = Σ over words of k distinct elements of [n] of t^(des(word) + #{unchosen j > first letter}), L = n−k
(Chow's b(n,k,i) is the coefficient of t^(i−1); Lin's / Gaiffi–Interdonato's parameter is k−1). Claims:
(1) B = A_n − Σ_{r=2}^{L} C(n,r) t [r−1]_t A_{n−r}; (2) the joint EGF
Σ B(L+k,k) x^L y^k/(L+k)! = y e^x (F(x)−F(y))/((x−y)F(x)); (3) the fixed-k OGF
x^k Σ_j A_{k,j}(t)/((1−x)^j (1−xt)^{k−j+1}); (4) Var = (n+1+L(L−1))/12 for k ≥ 2, so B is not
real-rooted when L(L−1) > 2n−4; (5) for L = 2, B is real-rooted iff n ∈ {4,6,8}; for L = 3 never.

Source: MO 489302 (Chow, 12 Mar 2025; read via the Stack Exchange API with all comments): Chow asks
whether the numbers were studied and what properties to add to OEIS; Sawin's comments (16:38, 16:39 UTC)
guess a nice full generating function, a fixed-k rational function with denominator (1−x)^k(1−xz)^k,
and suspect non-real-rootedness "when n is large with respect to k"; Alexandersson asks about
real-rootedness. The entry answers these comment-level questions partially (it says so: no
classification for general L). Catalog/RANKING wording ("Explicit fixed-k OGF and joint EGF ... plus
variance obstruction for k >= 2 and defect-2/3 real-rootedness classification") matches what is
proved. No Lean formalization.

## 2. Correctness

Read the whole file for coherence; checked in full the variance computation (edge-pair covariances
±1/12; C(L,2) head-sharing pairs at the first vertex, L+k−2 directed two-paths), the Bernoulli
variance bound, the gamma-basis sign argument, the tangent-number analytic estimate (ratio of
consecutive normalized odd tangent numbers < 4/π², giving 8/π² < 1 for odd n and 88/(9π²) < 1 for
even n ≥ 10), and the L = 3 reduction. The integral proof of (1) was read for coherence only; (1) is
confirmed by computation and is in the literature anyway.

Independent script (exact rationals, scratch): (1) equals brute force for n ≤ 8; (1) equals the
Gaiffi–Interdonato form for n ≤ 15; the EGF identity (2), cleared of denominators, holds coefficientwise
for total degree < 11 at t = 2, −1, 3/7, −5/2; (3) holds for k ≤ 5, n ≤ k+12 at two values of t; the
variance formula holds for all 2 ≤ k ≤ n ≤ 29; high-precision root finding (mpmath, 60 digits) finds
L = 2 real-rooted exactly at n = 4, 6, 8 among n ≤ 25, L = 3 never for n ≤ 25, and among all (n,k)
with k ≥ 2, L ≥ 2, n ≤ 18 the only real-rooted cases are (4,2), (6,4), (8,6); no real-rooted case
violates L(L−1) ≤ 2n−4. Gamma polynomials 1+2w, 1+37w+16w², 1+212w+1616w²+160w³ and L = 3 top
coefficients −2, −24, −736 reproduced. No issue found.

## 3. Edge cases and hypotheses

k = 1 (B = 1+…+t^(n−1)) is excluded from the variance statement and credited to Sawin; L = 0, 1 give
Eulerian polynomials (real-rooted). The obstruction is strict (L(L−1) > 2n−4); the equality case
(e.g. (n,k) = (5,2)) is also non-real-rooted (later Zenodo record; also seen numerically) — the entry
does not claim it. L = 2 starts at n = 3 (k = 1, not real-rooted), consistent with "precisely n = 4,6,8".

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Chow, MO 489302 and comments (Sawin, Alexandersson, Alekseyev answer 489319) | source questions; first-entry formula; denominator | opened (API), read |
| OEIS A381706, A381888 | definitions, Fertig–Miller recurrence, Luschny's EGF for sums over k | opened |
| Gaiffi–Interdonato, arXiv 2601.17945 v1 (25 Jan 2026) and v2 (27 Sep 2026) | bijections; v2 Remark 5.15 eqs. (5.18)–(5.19) = formula (1) | both PDFs opened; remark absent in v1, present in v2 |
| Lin, EJC 31(3) (2024) #P3.17 (arXiv 2204.13752) | Betti-number interpretation | arXiv v2 opened; no generating function or root results in it |
| Conger, arXiv math/0508112 | first-entry Eulerian refinement in (3) | not opened (standard; cited via Alekseyev and OEIS) |
| lefttosolve page for A381888 | mentioned as unrelated | page exists (HTTP 200) |
| Tangent product / partial fractions | analytic estimate | standard; checked |

## 5. Prior work

Queries: arXiv full-text search `semipermutation`, `semipermutations`, `prepermutohedral`,
`Lin Hessenberg Eulerian semipermutations` (only Lin 2204.13752 and Gaiffi–Interdonato 2601.17945
relevant); arXiv API queries were rate-limited and not completed; papers citing Lin/GI not
systematically traced beyond these. Zenodo: `"semipermutation"` (2 hits), `semipermutation*`,
`"489302"` (1), `"A381706"` (0), `"prepermutohedral"` (0), `"Gaiffi" AND "Interdonato"` (0),
`"generalization of Eulerian numbers"` (0), `"Eulerian" AND "real-rooted" AND "omitted"` (1, unrelated),
`"Sawin" AND "Eulerian"` (0), `"Hessenberg" AND "Eulerian" AND "Betti"` (0). `review/ZENODO-OVERLAPS.md`
lists record 25058577 for this entry.

Findings:
- **Gaiffi–Interdonato v2** (arXiv 2601.17945v2, submitted 27 Sep 2026 14:34 UTC), Remark 5.15,
  eqs. (5.18)–(5.19): the coefficient formula Σ_{d=0}^{k} C(n,d) Σ_{ℓ=1}^{n−d−1} E(d, i−ℓ). In this
  file's notation this is B − 1 = Σ_{j<k} C(n,j) t [n−j−1]_t A_j, equivalent to (1) through the
  classical Eulerian recurrence (checked for n ≤ 15). Before 2 Dec 2026, so (1) is known. The entry
  cited "Gaiffi–Interdonato v2" only generically and attributed (1) to a Fertig–Miller telescope.
  Nothing on generating functions, variance or roots in GI (v1 or v2) or in Lin.
- **Z. He, Zenodo 10.5281/zenodo.25058577**, created **2026-12-10 15:21:26 UTC** (single version),
  after the public release: PDF read. Same variance identity (in the form (n−1)/4 + (C(m,2)−m−(k−2))/6,
  algebraically equal), same Bernoulli-variance obstruction with the equality case included
  (m ≥ ⌈(3+√(8k−7))/2⌉, i.e. L(L−1) ≥ 2n−4), a general oriented-graph variance formula, and the
  observation that GI (5.19) already implies Sawin's eventual fixed-k assertion for n ≥ 2k+1 via
  Newton's inequalities. It has no EGF, no OGF and no L = 2, 3 classification. Cited in the proof file as
  a later record.
- A381888 (Luschny, Mar 2025) gives an EGF for the sums over k (stated as conjecture there); the entry's
  (2) is the bivariate refinement.

Classification NEW-EXTENSION: (1) is known (GI v2); the EGF (2), the summed OGF (3) (a routine summation
of the known refinement), the variance obstruction and the L = 2, 3 classification were not found
before December 2026. The entry's claim "proving Sawin's fixed-k suspicion" is correct, but the plain
eventual statement already follows from (1) by a coefficient-plateau argument; the variance bound is the
quantitative content.

## 6. Reproducibility

`python3 checks/semipermutation_eulerian_transform.py` from the entry directory: exit 0, 0.49 s, output
`528 pairs through n=32 checked; brute force through n=8; all defect signs through n=33`. The script
checks (1) against the first-entry convolution and brute force, the variance, an EGF coefficient
identity at four t-values, and the L = 2, 3 gamma signs. The classification's finite cases (three gamma
polynomials, three coefficients) are theorem-critical but small; the rest is sanity checking. Role MIXED.
Added a Reproducibility paragraph with command, runtime and expected output.

## 7. Changes made

- 9ab5413 [Wave 37.8] Credit Gaiffi–Interdonato Remark 5.15 for formula (1); add prior-work and replay sections
- (this report) [Wave 37.8] Add review report

## 8. Open gaps and coordinator requests

No open gap.
- `catalog.tsv` credit column for Wave 37.8, replace with: "Credits Lin (EJC 31(3) P3.17, 2024), Chow MO 489302 (Mar 2025), Alekseyev (first-entry formula via Conger 2005), Fertig–Miller recurrence (OEIS A381706) and Gaiffi–Interdonato arXiv 2601.17945v2 (27 Sep 2026), whose Remark 5.15 eqs. (5.18)-(5.19) already contain formula (1). Retained scope: joint EGF, summed fixed-k OGF, variance obstruction (k >= 2) and defect-2/3 real-rootedness classification. A later record (Zenodo 10.5281/zenodo.25058577, created 2026-12-10 15:21 UTC, after the public release) proves the same variance obstruction including its equality case."
- `review/ZENODO-OVERLAPS.md` row 232/Wave 37.8: PDF compared; the record overlaps the variance part only (same identity, slightly sharper threshold with equality), created after the release; not PARALLEL-WORK.
- Rank 224 is reasonable; the fixed-k formula is known, the root results are modest.
