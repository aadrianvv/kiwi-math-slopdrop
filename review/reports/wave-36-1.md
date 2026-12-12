---
id: Wave 36.1
rank: 44
path: results/algebra-and-coding/wave-36-1-manin-variety-two-components/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — closest is the symmetric analogue (Barth's "big commuting variety", Math. Ann. 1981; Tyurin 1983)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The two explicit components Z (dim 2n²+3) and D (dim n²+3n) are correct in every characteristic and answer all of MO 468145 Q2 negatively; fixes were credit to Barth/Tyurin's symmetric version, CFR §9.4, a DOI for Benner–Van Dooren, and a reproducibility section.
---

## 1. Statement reviewed

For every n ≥ 2 and every algebraically closed K, the affine scheme X ⊂ M_n(K)^4 cut out by
`[a,c]=[b,d]=[a,d]+[b,c]=0` (= the source's `ac=ca, bd=db, ad−da=cb−bc`, i.e. `[a+tb,c+td]=0`
identically in t) has two irreducible components through 0 of dimensions 2n²+3 and n²+3n;
hence X (reduced or not) is reducible, its local ring at 0 is not normal and not Cohen–Macaulay.
Source: Chervov, MO 468145 (April 2024), Question 2 asks exactly "irreducible, normal and
Cohen–Macaulay?" (fetched via the StackExchange API; 0 answers, comments only concern Q1
counts). The entry answers all of Q2 and none of Q1/Q1b; the header scope line says so. No Lean.

## 2. Correctness

Read in full (the argument is short):
- Z = inverse image in M_n^4 of {rank[(ā,b̄),(c̄,d̄)] ≤ 1} ⊂ (W⊕W)², W = M_n/KI: irreducible
  (determinantal 2×m rank ≤ 1 locus × K⁴), dim 4+2(n²−1)+1 = 2n²+3, contained in X (checked: if
  (c̄,d̄)=λ(ā,b̄) all three brackets vanish; zero column trivially). **OK.**
- Fibre argument: a = distinct diagonal, b = cyclic shift. c diagonal; d ∈ K[b] (the shift is
  non-derogatory in every characteristic, cyclic vector e₁); [a,b^k] fills shift-k positions with
  a_{i+k}−a_i ≠ 0 and [b,c] lives on shift 1, so γ_k = 0 for k ≥ 2; then [b,c−γa] = 0 forces
  c−γa scalar. Kernel = span{(I,0),(0,I),(a,b)}, dim 3. Upper semicontinuity + "component containing
  Z has a dense open subset inside Z" is correct. **OK.**
- D = closure of simultaneously diagonalizable quadruples, dim n²+4n−n. Tangent space at
  (H,0,0,H): I re-derived the linearization `[H,δc]`, `[δb,H]`, `[H,δd−δa]`; three independent
  conditions per off-diagonal position, so dim T = n²+3n = dim D, P smooth, D a component;
  P ∉ Z. 2n²+3 ≠ n²+3n for all integers n. **OK.**
- Non-normal (≥ 2 minimal primes at 0 ⇒ not a domain) and not CM (CM local rings are
  equidimensional; dim R/p = dim of the component). **OK.**
- n=2 count via Λ²(M₂/KI) ≅ sl₂ (checked independence of E₁₂, E₂₁, E₁₁−E₂₂ in char 2) and the
  three cases: recomputed by hand, total q⁷(q⁴+2q³−q−1). **OK.**
- Invertible n=2 count (ancillary): checked the case split (Z weighted by M_j = Σ_v ν(v)^j,
  plus quadruples on a common line with invertible coefficient matrix: 2t², 4t³, t⁴−t³) and the
  line-type counts; expanded symbolically with sympy: equals q(q+1)(q−1)⁴(q⁵+q⁴−3q³+4q²−6q+4).
  **OK** (now bundled as a check).

## 3. Edge cases and hypotheses

n=1: all brackets vanish, X = A⁴ (stated). n=2: kernel argument has only shifts 0,1 and still
works (script confirms for p≥2). Distinct diagonal entries need |K| ≥ n — fine over K̄. Over F_q the
components are defined over the prime field. Characteristic 2: handled explicitly in both counts.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 468145 (Chervov 2024) | the question, n=2 polynomials | opened (API: body + comments) |
| Chervov–Falqui–Rubtsov arXiv:0901.0235 | origin; §9.4 asks about rep. spaces | opened, §9.4 read |
| Barth, Math. Ann. 258 (1981) 81–106 | symmetric analogue (added) | zbMATH review only |
| Tyurin, Math. USSR Izv. 20 (1983) | symmetric analogue (added; was an unnamed mathnet PDF link) | zbMATH review only (mathnet unreachable) |
| Benner–Van Dooren, LAA 2026, doi 10.1016/j.laa.2026.02.032 | "different notion" remark | Crossref metadata only |
| Left to Solve mo-468145 | target is Q1 | opened |

The original link text for Tyurin was `[commuting symmetric pencils](https://www.mathnet.ru/links/b4ecd8eaf079337d81026bd338113872/im1621_eng.pdf#page=1)`; replaced by the DOI.

## 5. Prior work

Queries: arXiv API `all:Manin AND all:matrices` (50 hits, titles scanned), `"Manin matrices" AND variety`,
`"Manin matrix" AND "commuting variety"`, `ti/abs:"commuting pencils"` (0 hits); web search
"Manin matrices variety irreducible components commuting pencils", "variety of commuting matrix
pencils irreducible components", "representation variety Manin matrix algebra … Cohen-Macaulay";
Crossref "commuting symmetric pencils", "commuting pencils Benner Van Dooren"; zbMATH API
"commuting pencils symmetric" and an:0477.14014; MO linked questions 468031, 471756, 470969,
468431, 469596 (answers grepped for irreducib/component/Cohen/normal: nothing relevant).
Closest: Barth's big commuting variety (symmetric 4-tuples with `[A₁+uA₂,B₁+uB₂]=0`, components for
n ≤ 4) and Tyurin's structure theorem for it — the symmetric subvariety, not the source's variety.
No statement of reducibility/non-normality/non-CM of the unrestricted Manin variety found.
`NO-EARLIER-MATCH`. The header's "prior Lean proof in open-math-agents covers a dimension-3
rank-stratum support" could not be checked (GitHub not reachable from this environment).

## 6. Reproducibility

Proof uses no computation. `python3 checks/manin_components.py` from a clean worktree: exit 0,
31 s (baseline 72 s), last line `11 7 linear kernel/jacobian exact`; n=2 brute counts
3712, 286497, 67890625 for p=2,3,5 match q⁷(q⁴+2q³−q−1). Code read: it builds the correct linear
maps (c,d) ↦ ([a,c],[b,d],[a,d]+[b,c]) and the tangent map; exact mod-p ranks. Added
`checks/invertible_count_expansion.py` (sympy, <1 s, PASS) and a Reproducibility section.

## 7. Changes made

- 572a46a [Wave 36.1] Credit Barth/Tyurin symmetric commuting-pencil variety and CFR §9.4
- 0244950 [Wave 36.1] Document replay and add expansion check for the invertible count
- (this commit) [Wave 36.1] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None mathematical. Suggested `catalog.tsv` scope/credit column (and header line 5) replacement:
"Scoped to MO 468145 Question 2 (all-n geometry) only; closest prior work is the symmetric
analogue (Barth 1981 big commuting variety, Tyurin 1983)." — keep the open-math-agents clause
only if the coordinator can confirm it. Rank 44 looks reasonable.
