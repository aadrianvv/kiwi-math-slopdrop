---
id: P2k
rank: 207
path: projects/speyer-g-polynomial-and-panzer-n2/proofs/crowding.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NEW-EXTENSION — extends FSS v2 Cor 10.13 (i = r) to all degrees; size-excess-two formula extends FSS §12.1–12.2
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high (crowding.md); medium (top-excess-two.md)
depends_on: FSS v2 Thm 3.8, Lemma 4.1, Cor 10.13, Thm 10.16, Lemmas 12.3–12.4; Berget–Fink Lemma 7.6; Larson Prop 9.46; used by P2b (penultimate.md, case with no two disjoint bases)
summary: The all-degree crowding vanishing (including the union-of-components equality case used by P2b at i=r−1) was checked line by line against FSS v2 and by exhaustive computation on small matroids, and the algebra of the size-excess-two formula was recomputed; only expository additions were made.
---

## 1. Statement reviewed

**Crowding.** Let $`M`$ have rank $`r`$ and corank $`c`$, and let $`1\le i\le\min(r,c)`$. Then $`g_i(M)=0`$ in either of two cases:
- some $`A\subseteq E`$ has $`|A|-2r_M(A)>c-i`$;
- some $`A`$ has $`|A|-2r_M(A)=c-i`$ and is not a union of components.

Consequence: for connected $`M`$ with at least two elements, $`\deg g_M\le\min(r,c,\,c-1-\max_{\varnothing\ne A\subsetneq E}\mathrm{crowd}(A))`$. The statement is invariant under duality.

**Size-excess two.** Let $`M`$ be connected of rank $`r`$ with $`n=2r+2`$, and let $`D=D(M,M)`$. Then $`\omega(M)=0`$ unless $`D`$ is connected of rank $`2r-1`$. In that case $`\omega(M)=\frac18\sum_{d_P\ge3}(d_P-1)`$, summed over the points of the rank-3 matroid $`D^*`$.

## 2. Proof read

**The case used by P2b, confirmed.** P2b takes $`M`$ connected with $`2\le r\le c`$ and no two disjoint bases. Edmonds' base-packing theorem says two disjoint bases exist iff $`|E\setminus X|+2r(X)\ge2r`$ for all $`X`$. So there is $`X`$ with crowding $`\ge n-2r+1=c-(r-1)`$. Take $`i=r-1\in[1,\min(r,c)]`$.
- Crowding $`>c-i`$: the first clause gives $`g_{r-1}=0`$.
- Crowding $`=c-i`$: $`X\ne\varnothing`$ (crowding 0 would give $`c=r-1<r`$) and $`X\ne E`$ (crowding $`c-r`$). So $`X`$ is not a union of components of the connected $`M`$, and the equality clause applies.

For connected $`M`$, FSS Lemma 4.1 applies exactly as stated (its hypothesis is connected $`M`$). The argument below then gives $`g_{r-1}=0`$. **OK.** This case is now spelled out in the file.

**§1 (local restriction bound).**
- Projection: a loop of $`\mathrm{gr}_{z|X}(N|X)`$ is spanned by higher-weight elements of $`X`$, hence is a loop of $`\mathrm{gr}_z(N)`$. OK.
- Dimension: a cone of $`\mathrm{Berg}^\ell(N|X)`$ has one dimension per level, and every non-rank-increasing level consists of loops. So the dimension is $`\le r_N(X)+\ell`$. OK.
- Nonzero stable intersection: then a generic vector lies in $`\mathrm{Berg}^\ell-\mathrm{Berg}`$, and its projection to $`\mathbb R^X`$ is full-dimensional. Both fans contain the constant line, so the difference cones span at most $`2r_N(X)+\ell-1`$ dimensions. This gives $`|X|-2r_N(X)\le\ell-1`$. OK.

**§2.**
- FSS Thm 3.8 (opened): $`g_i=(-1)^{c(M)-1}(e_{i-1}(y_2,\dots)*\mathrm{Berg}(M))\cap_{\rm stab}\mathrm{Crem}^*\mathrm{Berg}_i(M^\perp)`$, for coloop-free $`M`$ with $`n\ge2`$.
- FSS Lemma 4.1 (opened): the weight on a flag of $`p-1=r-i`$ flats is $`\prod_{j<p}(\pm)\,\mathrm{Berg}(M_j)\cap_{\rm stab}\mathrm{Berg}^{n_j-2r_j+1}(M_j)\times\omega(M_p)`$. A nonzero coefficient forces a nonzero flag.
- A negative thickening is the zero weight, so $`\ell_j\ge0`$ for a nonzero flag. $`\omega(N_p)\ne0`$ forces $`n_p\ge2r_p`$.
- FSS Cor 10.13 (opened; stated for any matroid under the standing $`n\ge2r`$, disconnected allowed) gives $`d_p\le\ell_p`$, with equality only for a summand.
- Submodular rank telescoping: recomputed. $`\sum\ell_j=n-2r+p-1=c-i`$: recomputed.
- Equality case: every $`X_j`$ with $`j<p`$ is empty. I recomputed the rank identity showing that a summand of $`M/F`$ lying in $`E-F`$ is a summand of $`M`$. OK.
- Alternative proof for disconnected $`M`$: OK. It needs every component degree $`\ge1`$, which holds because $`g_0=0`$; added as a remark.
- Duality identity: recomputed.

**top-excess-two.md.** I recomputed:
- $`P(h,f)`$ and its linearity in $`h`$;
- the zero-record contribution $`\binom{r+1}2-\sum_\ell\binom{w_\ell/2}2+\sum_{d_P=2}\binom{w_P/2}2`$, via $`h=r+1-w_\ell/2`$ and $`|H|=n-w_P`$ for two lines covering $`E`$;
- the crowding-one contribution $`\frac12(d_P-1)a^2`$, using $`\sum_{\ell\ni P}w_\ell=n+(d_P-1)w_P`$;
- the identities $`\sum_\ell w_\ell=\sum_Pd_Pw_P$ and $`\sum_\ell w_\ell^2=n^2+\sum_P(d_P-1)w_P^2`$;
- the final cancellation to $`(d_P-1)/8`$.

The structural claims are terse but consistent:
- zero records are disjoint unions of $`D`$-circuits;
- at most two disjoint circuits;
- crowding-one records with connected $`D|Q`$ are exactly $`E-P`$ with $`d_P\ge3`$;
- the disconnected-$`D|Q`$ records cancel.

They were tested numerically (§6), and FSS Thm 10.16 was opened. FSS Lemmas 12.3–12.4, Berget–Fink Lemma 7.6 and Larson Prop. 9.46 were **not** opened. Hence medium confidence for this part.

## 3. Edge cases and hypotheses

- $`p=1`$ ($`i=r`$) is exactly FSS Cor 10.13.
- Loops and coloops give $`g=0`$.
- The bound is vacuous for $`A=\varnothing`$ and $`A=E`$.
- Lemma 4.1 needs connected $`M`$; the file's claim that it also holds for disconnected $`M`$ is not needed, since a separate component-product route is given.
- In the size-excess-two file the rank $`r=1`$ case ($`n=4`$) is included in the check.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| FSS arXiv:2411.19521**v2** (2026-03-25), Thm 3.8, Lemma 4.1, Cor 3.9 | flag formula | opened and read (HTML v2) |
| FSS v2 Cor 10.13, Lemmas 10.9–10.11, Prop 10.12 | top vanishing | opened and read |
| FSS v2 Thm 10.16 | record-chain formula (excess two) | statement opened |
| FSS v2 Lemmas 12.3–12.4, Prop 12.6 | excess-two structure | not opened |
| Berget–Fink Lemma 7.6; Larson Prop 9.46 | deficient/disconnected-D vanishing | not opened |
| Edmonds base packing | P2b case | classical |
| Eur–Fink–Larson arXiv:2510.05207v2 | checked for overlap | opened (HTML), no crowding/all-degree vanishing statement |

## 5. Prior work

arXiv API queries: `abs:"g-polynomial" AND abs:matroid`, `abs:"omega invariant" AND abs:matroid`, `abs:Speyer AND abs:crowd*`. Hits checked by title/abstract: FSS 2024/2026; Eur–Fink–Larson 2025 (HTML grep for crowding: none); split-matroid (2026-09) and paving (2026-09) g-positivity papers, which concern nonnegativity, not vanishing. There was no earlier all-degree crowding vanishing and no closed size-$`2r+2`$ formula. Classification: **NEW-EXTENSION** of FSS Cor 10.13 and FSS §12. The method (dimension of projected thickened Bergman fans) is new to this file as far as found. GitHub was not searched.

## 6. Reproducibility

The proof uses no computation. I added `checks/verify-crowding-small.py` (SANITY-ONLY). It reuses the enumeration and the localization computation of $`g`$ from the bundled `verify-quadratic-penultimate-small.py` (validated by the P2a/P2b reviewer). It checks:
- (a) the crowding vanishing in every degree $`i`$ for every loopless, coloopless matroid;
- the dual-crowding identity;
- (b) the size-excess-two formula, including the vanishing clause, on every connected $`n=2r+2`$ matroid.

The command, output and hash are in `checks/REPLAY.md` (new section), for NMAX = 7 (passes; 57 crowding certificates, 8 excess-two matroids with n = 4, 6). The NMAX = 8 run was stopped unfinished, so rank 3 on 8 elements is not machine-checked. The original "495 connected fixtures" computation quoted in top-excess-two.md is not bundled and was not replayed.

## 7. Changes made

See `git log` for `[P2k]` commits: replay script and REPLAY section; statement/notation, P2b case, prior-work and reproducibility sections in `crowding.md` and `top-excess-two.md`; this report.

## 8. Open gaps and coordinator requests

None. P2b's dependency on P2k is now discharged at first-read level. Optional `RANKING.md` blurb, unchanged in substance: "Vanishing certificates in every degree (extending FSS Cor. 10.13) and the dual Dilworth-plane formula at size 2r+2, without taking new credit for nominal top nonnegativity."
