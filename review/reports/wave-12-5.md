---
id: Wave 12.5
rank: 254
path: results/enumerative-combinatorics/wave-12-5-triangular-arrays-exact/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — formula guessed by Kauers–Koutschan (JIS 2023, Conj. 11), quasipolynomiality proved there (Thm 13); corrected form already in OEIS A195806 as a conjecture
replay: ADDED-PASS
computation_role: MIXED
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The three-parameter reduction, triple sum and rational generating function are correct and prove Kauers–Koutschan's Conjecture 11 with the index shift and the constant 19469; the replay the file described was not bundled and has been added.
---

## 1. Statement reviewed

For N ≥ 0 let a(N) be the number of fillings of the 12 non-corner cells of the size-5 triangle
with integers in [0, N] such that all rows and diagonals of equal length have equal sums (corners
0). Claim: Σ a(N) t^N is the displayed rational function (numerator degree 12, denominator
(1−t)^7(1+t)(1+t+t²)^3), and for N ≥ 1, a(N) equals Kauers–Koutschan's quasipolynomial evaluated
at n = N − 1 with the n ≡ 5 (mod 6) constant 19469 in place of 19496.

Source: Kauers–Koutschan, arXiv:2303.02793v2 and J. Integer Seq. 26 (2023) Article 23.4.5
(both PDFs opened), §5.1, Conjecture 11. Both versions print 19496, and both say entries lie in
{0,…,n} while the formula gives 16 at n = 0 (the cap-1 value, OEIS offset 1). So the entry's
reading — the conjecture holds with argument N − 1 and constant 19469, and is literally false
otherwise (non-integer 598513/48 at N = 6) — is accurate. The entry answers the whole conjecture.
No Lean badge.

## 2. Correctness

Read in full. Variable correspondence with the source's c_{i,j}: (a,b) = (c21,c22), (c,d,e) =
(c31,c32,c33), (f,g,h,i) = (c41,…,c44), (j,k,l) = (c52,c53,c54); the four chained equalities
match the source's system ✓. The parametrisation (f = b+α, i = a+β, j = a−α, l = b−β, g = d+e−k,
h = d+c−k with α = m−c, β = m−e) ✓; integrality iff c+e+k ≡ 0 mod 3 ✓. Counts for d (N+1 minus the
range of c,e,k) and for a, b (N+1 minus max deviation from the mean, via shift spans
max(|α|,|β|,|α+β|)) ✓. Gap condition p ≡ q mod 3, range 2q+3r, max deviation q+2r in both gap
orders ✓; multiplicities 12/6/6/1 ✓. The rational function is asserted ("follows by combining
these fractions"), not derived in the text; it is verified by the added replay (exact, with a
degree argument making the finite comparison a proof).

Independent recomputation: direct enumeration of all 3^12 arrays at N = 2 (and N = 0, 1) gives
1, 16, 105; exact elimination confirms the source's system has rank 6 with free entries
c21,c22,c31,c32,c33,c53; the resulting six-parameter count for N ≤ 10 matches the GF; the GF
matches the 29 OEIS data terms.

## 3. Edge cases and hypotheses

N = 0 gives 1 (all zeros) ✓; the quasipolynomial comparison is for N ≥ 1 (the source's index
starts at the cap-1 value). The degree-12 numerator is smaller than the denominator degree 14, so
the coefficient formula is a quasipolynomial from N = 0 on.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Kauers–Koutschan, arXiv:2303.02793v2 / JIS 26 (2023) 23.4.5, §5.1, Conj. 11, Thm 13 | the conjecture | both PDFs opened; Conj. 11 text compared |
| OEIS A195806 | data and conjectured residue polynomials | fetched (internal format) |

## 5. Prior work

Queries: OEIS A195806 entry (formula section: conjectured recurrence and quasipolynomial from
Kauers–Koutschan, 1 Mar 2023; no proof recorded); arXiv search `A195806`, `Kauers Koutschan
D-finite OEIS conjectures proof quasipolynomial` (nothing); web search for a proof of the A195806
conjecture (found only the KK paper and Dougherty-Bliss–Kauers arXiv:2309.00487, which treats a
different KK conjecture). Zenodo: `"A195806"`, `A195806`, `"2303.02793"` (0 hits each);
`"Kauers" AND "Koutschan" AND conjecture`, `Kauers AND Koutschan` (7 records, all on other KK
sequences, none on A195806); `title:triangular AND title:arrays`, `"equal line sums"`,
`"rows and diagonals" AND triangular`, `"Conjecture 11" AND Kauers`, `19469` — nothing relevant.
ZENODO-OVERLAPS.md has no row for Wave 12.5.

Classification NO-EARLIER-MATCH (negative search). Already known: the problem, the
quasipolynomial nature (KK Theorem 13), and the corrected values as a conjecture in OEIS. New: the
proof. The result is a finite lattice-point count that standard software (LattE, Barvinok, or
partition analysis) could in principle settle; the novelty is modest, as rank 254 reflects.

## 6. Reproducibility

Before review: ⬜, no checks, although the text said "The replay also enumerates…". Added
`checks/check_triangular_arrays.py` (pure Python 3, exact arithmetic). Command, from the entry
directory: `python3 checks/check_triangular_arrays.py` — exit 0, 3.4 s, prints "ALL CHECKS
PASSED". Theorem-critical parts: identity of the triple sum with the displayed rational function
(81 coefficients; both are proper rational functions with denominators of degree ≤ 20 and 14, so
agreement past degree 34 forces equality) and the comparison with the corrected quasipolynomial
for N = 1..42 (7 values per residue class for period-6, degree-6 quasipolynomials). Sanity part:
direct enumeration and the six-parameter count. Documented in a new Reproducibility section.

## 7. Changes made

- 76c4a92 [Wave 12.5] Bundle the replay and add prior-work section
- [Wave 12.5] Add review report (this file)

## 8. Open gaps and coordinator requests

None open. Status ⬜→⚙️ (first bundled check): please update the status cell in `catalog.tsv`,
`RANKING.md` and the README rows, and the header *Verification Status* line if the coordinator
maintains it. Catalog credit column (currently empty) could read: "Conjecture and
quasipolynomiality theorem: Kauers–Koutschan JIS 2023 (Conj. 11, Thm 13); corrected residue
polynomials already in OEIS A195806 as a conjecture; new: proof via a three-parameter reduction
and an exact rational generating function." Rank 254 looks about right.
