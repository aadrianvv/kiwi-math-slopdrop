---
id: P2d
rank: 74
path: projects/speyer-g-polynomial-and-panzer-n2/proofs/panzer-n2.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — values predicted and computed by Panzer 2025 (Conj. 4.7, 4.8; n ≤ 60, n ≤ 40); no proof found; method extends Panzer Prop 3.19
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: Panzer arXiv:2506.18788 eq. (1.5), Thm 1.8, Thm 3.5 (= Ferroni arXiv:2311.01397 Cor 5.3), Lemma 3.18, Prop 3.19; Ferroni Thm 4.3
summary: The two-moment N_2 formula for graphic matroids and its evaluation on the cyclic-flat lattices of K_{3,n}, K_{1,1,1,n} and K_n are correct; checked against direct g-polynomial computations, by lattice evaluation up to n = 7 and n = 9, and the hard-coded derivative table was rechecked symbolically.
---

## 1. Statement reviewed

Write $`g_G(t)=t\sum_j N_j(G)(1+t)^j`$ (Panzer eq. (1.5)) for the Speyer polynomial of the cycle matroid. For biconnected $`G`$, $`N_0=1`$ and $`N_1=0`$ (Panzer Thm 1.8), so $`N_2=-g''(-1)/2`$. **Claim:** for all $`n\ge3`$,
* $`N_2(K_{3,n})=N_2(K_{1,1,1,n})=-n(n-3)/2`$;
* $`N_2(K_n)=(1+(-1)^n)/2`$.

Source comparison (Panzer, arXiv:2506.18788v1 §4.2, opened):
* Eq. (4.1) and the sentence after Conjecture 4.7 state the $`K_{3,n}`$/$`K_{1,1,1,n}`$ value as a consequence of the conjectured full polynomials, confirmed by computer for $`n\le60`$.
* After Conjecture 4.8 (a recursion for $`g_{K_n}`$, confirmed for $`n\le40`$), eq. (4.2) gives "$`N_2(K_n)=1`$ for $`n`$ even and $`0`$ for $`n`$ odd".

The note proves exactly these $`N_2`$ consequences, with the same conventions, and not the full conjectures. The README register row, the ranking blurb ("Uniform proofs … not discovery of the predicted formulas") and CORRECTIONS.md say so accurately.

## 2. Correctness

* **Two-rook count.** I recomputed the number of increasing column pairs in rows $`y<z`$: $`(h_z-h_y)(L-h_z)+\binom{L-h_z}2`$, which equals the displayed expression. Note that $`h`$ is nondecreasing.
* **$`u_A`$.** I re-derived it from Panzer (3.10) applied to $`N_0`$ and $`N_1`$ of $`M|A`$. A direct sum of $`b`$ biconnected blocks has $`g=\prod g_i=t^b(1+O((1+t)^2))`$, which gives aggregate $`N_1`$ equal to $`-(b-1)`$ and hence $`u_A=(r(A)-1)(X-1)+b-1`$. Correct.
* **General formula ($`\alpha_A,\gamma_A`$).** I did not re-derive the algebra by hand. Instead I tested it against an independent direct computation of $`g_M`$: the localization code of the bundled `checks/verify-quadratic-penultimate-small.py`, with $`N_j`$ extracted by expansion at $`t=-1`$. The tests covered 42 random biconnected graphs on 4–8 vertices with up to 13 edges, plus $`K_4,K_5,K_{3,3},K_{3,4},K_{1,1,1,3}`$ ($`N_2(K_{3,4})=-2`$). There were 0 mismatches. My implementation of the formula enumerates cyclic flats from vertex partitions into connected bridgeless parts and computes $`b`$ by biconnected components and the Möbius function directly.
* **Joins.**
  * I checked the gap-1 contribution: with $`r(A)=R-1`$, $`b=1`$, $`\alpha+\gamma=(R-2)\binom X2`$.
  * I checked the gap-2 contribution $`-2\alpha=-\binom X2-(L+1)X`$ and the Boolean moments ($`m_1=m_2=-1`$ at dimension 1; $`m_1=0`$, $`m_2=2`$ at dimension 2; both 0 at dimension $`\ge3`$).
  * I checked the type counts and nullities ($`X=L-1`$, $`n-1+s`$, $`L-3`$, $`n-2+s`$) against the terms of `panzer-n2.mjs`.
  * I checked that the excluded $`n=3,s=0`$ term has $`X=0`$.
  * Evaluating the general formula on the actual cyclic-flat lattices gives $`-n(n-3)/2`$ for $`3\le n\le7`$, which confirms the structural description (block types, Boolean upper intervals).
* **Complete graphs.**
  * The exponential-formula argument for $`\phi=1+x+y+x^2/2`$ is correct. $`\exp(F)=\phi`$ holds because $`\sum_{B\ge A}\mu(A,B)=0`$ except on a trivial interval; the two-light-atom set is trivial because merging two singletons is forbidden.
  * The operator $`K-u\partial_u`$ marks $`r(B)-r(A)=k-\#\text{blocks}`$.
  * I checked $`Y_1`$, $`Y_2`$, $`W_1`$, $`W_2`$ (ordered pairs via $`f_{yy}`$), $`y\partial_y`$ for $`b`$, and $`\mathcal L`$ and $`D_z`$ for $`L,n`$. I also matched term by term the $`A`$, $`B`$ expressions in the note, the coefficients $`\alpha,\gamma`$ (with $`r(A)=n-k`$, $`r(A)-R=1-k`$) and the code.
  * The **derivative table**, which is hard-coded in the script, was rechecked with sympy. All 7 entries are correct.
  * Lattice evaluation gives $`N_2(K_n)=(1+(-1)^n)/2`$ for $`3\le n\le9`$.

No errors found.

## 3. Edge cases and hypotheses

* $`n=3`$: $`K_{3,3}`$ and $`K_{1,1,1,3}`$ give $`0`$ (direct $`g`$ confirms), and $`K_3`$ gives $`0`$ ($`g=t`$).
* The EGF answer $`\cosh z-1+z-z^2/2`$ is correct only for $`n\ge3`$, as claimed.
* $`N_1=0`$ needs biconnected graphs. All three families are biconnected, and so is every block in the cyclic-flat restrictions.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| Panzer arXiv:2506.18788v1 eq. (1.5), Thm 1.8 | $`N_j`$, $`N_1=0`$ | opened (HTML), read |
| Panzer Thm 3.5 (= Ferroni arXiv:2311.01397 Cor 5.3), eq. (3.10) | chain decomposition | read in Panzer; Ferroni not opened separately |
| Ferroni Thm 4.3 / Panzer (3.8), Cor 3.15 | Delannoy count of $`N_i`$ for Schubert matroids | read in Panzer |
| Panzer Lemma 3.18, Prop 3.19 | interval isomorphism; template of the aggregation | read |
| Panzer Conj 4.7, 4.8, eqs (4.1), (4.2) | the predictions | read |

## 5. Prior work

Queries:
* arXiv API: `abs:Speyer AND abs:graph AND abs:polynomial`, `abs:"complete graphs" AND abs:Speyer`, `abs:"braid matroid"`, `abs:Panzer AND abs:conjecture AND abs:matroid`, `abs:"Speyer's polynomial"`, plus the P2c queries.
* Web: "Panzer conjecture Speyer polynomial complete graphs K_{3,n} proof g-polynomial N_2".

Results:
* The only paper on Speyer's $`g`$ for graph families is Panzer's itself.
* Braid-matroid hits concern Kazhdan–Lusztig and Chow polynomials, not $`g`$.
* The 2026 $`g`$-positivity papers (Gao–Xie, Wang) do not treat $`N_2`$.

Classification **NO-EARLIER-MATCH** for the proofs; the formulas themselves are Panzer's predictions and are credited as such. What is new is the $`N_2`$ two-moment formula, which extends Panzer's Prop 3.19, and its evaluation in closed form for the three families. This is a negative search, not a priority certificate.

## 6. Reproducibility

* `node checks/panzer-n2.mjs` (Node 22): **PASS**, exit 0, 0.15 s, with the expected output line. The script is THEOREM-CRITICAL for the $`K_n`$ simplification. It is exact: the dyadic coefficients are exactly representable in doubles.
* Scratch checks (not bundled): sympy derivative table (7/7 entries, plus $`Y_1`$ and $`Y_2`$); general formula vs direct $`g`$ (42 random graphs and 5 named graphs, about 4 min total); lattice evaluation for the families (joins $`n\le7`$, $`K_n`$ $`n\le9`$, 18 s). 0 failures.
* I added a `panzer-n2.mjs` section to `checks/REPLAY.md` and a Reproducibility section to the note.

## 7. Changes made

* `f7a7bb3` [P2d] Pin Panzer and Ferroni citations, add credit and replay sections
* (this report) [P2d] Add review report

## 8. Open gaps and coordinator requests

None. Rank 74 looks reasonable: these are full proofs of three conjectured invariants by an extension of Panzer's own method. `computation-roles.tsv` should record `checks/panzer-n2.mjs` as 🖥️ (theorem-critical).
