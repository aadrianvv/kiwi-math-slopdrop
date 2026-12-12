> **ID:** `Wave 26.2` · **Category:** Self-Posed Follow-Up
> **Field:** Number theory and additive combinatorics · **Source Year:** —
> **Target / Source:** Self-posed
> **Verification Status:** ⚙️ Pure proof; sanity check bundled · Lean 4 not started
> **Scope & Prior-Work Credit:** Higher-fold same-step sign-balancing monotonicity (Chu 2019 two-fold and Kumar–Mohan–Pandey different-step credited). A sanity check was bundled in the 2026-12 verification campaign.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-26-2.md)

---

# Balancing signs increases mixed sumsets of two same-step progressions

**Target.** Motivated by [Chu (2019/2020)](https://math.colgate.edu/~integers/u87/u87.pdf), pose the higher-fold question: for a union $`A`$ of two finite arithmetic progressions with the same nonzero common difference, does $`|(k-s)A-sA|`$ increase as the signs become more balanced? We prove it does for every $`k`$, allowing arbitrary offsets, overlaps and lengths. Chu's $`k=2`$ same-step case is prior; the new statement is the entire higher-fold monotonicity sequence. Exact unequal-step results are outside this theorem.

**Theorem.** Let $`A\subset\mathbb R`$ be the union of two finite arithmetic progressions with the same nonzero common difference (any offsets, lengths, overlaps). For integers $`k\ge1`$ and $`0\le s\le k`$ write $`(k-s)A-sA=\{x_1+\dots+x_{k-s}-y_1-\dots-y_s: x_i,y_j\in A\}`$. Then $`|(k-s)A-sA|\le|(k-s-1)A-(s+1)A|`$ for $`0\le s<s+1\le k/2`$; by the symmetry $`|(k-s)A-sA|=|sA-(k-s)A|`$ the sequence is unimodal in $`s`$ with maximum at the balanced signs. For $`k=2`$ this is Chu's $`|A+A|\le|A-A|`$.

Scale, translate, and label to write $`A=[0,a]_{\mathbb Z}\cup(b+[0,c]_{\mathbb Z})`$ with integers $`0\le a\le c`$ and a real $`b`$. Set $`\omega=c-a`$ and $`r=k-s`$. For each $`s`$ we may translate the mixed sumset by $`s(b+c)`$. It becomes a union of $`k+1`$ lattice intervals indexed by $`0\le l\le k`$, each with lattice residue $`lb\bmod1`$ and endpoints

```math
L_l(s)=lb+\omega(l-r)_+,\qquad
R_l(s)=lb+ka+\omega\min(l+s,k). \qquad (1)
```

To see this, choose $`i`$ of the $`r`$ positive terms and $`j`$ of the $`s`$ negative terms from the second progression. For fixed $`i-j=l-s`$ the raw interval has endpoints $`(i-j)b-sa-j\omega`$ and $`(i-j)b+ra+i\omega`$. Its allowable $`i,j`$ pairs grow simultaneously and this makes their intervals nested. Take the largest $`j=\min(s,k-l)`$, and $`i=j+l-s`$, then translate as prescribed.

If $`b`$ is rational write $`q`$ for its reduced denominator; intervals interact only along chains of indices with the same residue modulo $`q`$. If $`b`$ is irrational or $`q>k+1`$, all are disjoint by lattice residue. The total cardinality is then the sum of their individual lengths plus one each; by (1), its derivative when interpolated to real $`s\in[0,k/2]`$ is $`\omega`$ times the number of indices $`l<r`$ minus the number with $`l>r`$, nonnegative. Values at integer $`s`$ are the desired cardinalities. We assume $`q\le k+1`$ below; the same reasoning also permits $`q=k+1`$.

## Separated-start regime $`b\ge0`$

In each chain, both endpoints in (1) increase with $`l`$, weakly if $`b=0`$. For real $`s`$ interpolate the cardinality by the ordinary length of the union of closed intervals $`[L_l(s),R_l(s)+1]`$ on each chain, summed across chains. At integer $`s`$ the chain starts all in one lattice residue and this length equals its lattice union cardinality. The interpolated function is continuous and piecewise linear. At nonbreakpoint $`s`$, each early $`l<r`$ expands its right endpoint at rate $`\omega`$ and contributes this rate only if its following gap is positive (or there is no successor). Each late $`l'>r`$ moves its left endpoint right at rate $`\omega`$ and loses that rate only if its preceding gap is positive (or there is no predecessor). This follows by the chain directed-gap formula (full span minus positive interior gaps). A gap identically zero on a cell has zero derivative, so the two potentially cancelling endpoint motions need not be counted there.

Pair each late index $`l'=k-l`$ with its distinct early reflection $`l<s\le r`$. Its predecessor exists iff the paired early index has a successor; if not, both motions are exposed. Otherwise let $`j=l+q`$ be that successor; the predecessor is $`k-j`$. From (1) the early following gap minus the late preceding gap (before taking positive parts) equals

```math
\omega\left[(j-r)_+-2s+\min(k-j+s,k)\right].
```

This is nonnegative: the bracket is respectively $`k-2s`$ for $`j\le s`$, $`r-j`$ for $`s<j\le r`$, and zero for $`j>r`$. Thus every exposed late loss is paired with an exposed early gain. The derivative of the sum is nonnegative, and continuity proves monotonicity.

## Nested-start regime $`-\omega\le b\le0`$

If $`b<-\omega`$, reflecting $`A`$ and translating replaces $`b`$ by $`-b-\omega>0`$ without changing $`a,c`$, so this is the only remaining regime. Put $`p=-b\in[0,\omega]`$. For each residue chain, moving $`l`$ toward the pivot $`r`$ from either side nests the intervals. At the pivot their theoretical endpoints are $`L_r=-pr`$ and $`R_r=-pr+kc`$. An index at distance $`d_-`$ to the left gives the interval with left endpoint moved right by $`p d_-`$ and right endpoint moved left by $`(\omega-p)d_-`$, measured from the pivot. To the right at distance $`d_+`$ these factors are interchanged. Only the nearest index on each side matters. When both exist, they are the same index or their distances sum to $`q\le k`$; their intervals overlap because each cross-endpoint inequality reduces to $`p q\le kc`$ or $`(\omega-p)q\le kc`$. Thus each chain contributes its pivot length $`kc+1`$ minus the sum of the smaller inward displacement at each end, treating a missing side as unavailable.

For integer $`s`$, first consider the hypothetical infinite chain in each residue, where the nearest left and right distances are $`d_-,d_+\in[0,q-1]`$; both are zero if the pivot belongs to the residue, otherwise $`d_-+d_+=q`$. The sum of the hypothetical losses across residues is independent of $`r`$, since as the integer pivot moves it merely permutes these distance pairs. In the actual range $`0,\ldots,k`$, the left side is missing exactly when $`d_->r`$, the right side when $`d_+>s`$. They cannot both be missing as $`q\le k+1`$. If one side is missing and the opposite distance is $`d`$, the extra loss relative to the infinite chain is

```math
E(d)=\bigl(\omega d-pq\bigr)_++\bigl(\omega d-(\omega-p)q\bigr)_+.
```

Indeed the available side alone loses $`\omega d`$, and the losses obtainable with the missing side would be the minima of its scaled distance $`q-d`$ and the corresponding available scaled distance $`d`$; subtracting these minima gives the formula. Thus the total extra loss is

```math
\sum_{d=1}^{(q-r-1)_+} E(d)+\sum_{d=1}^{(q-s-1)_+} E(d).
```

Since $`E(0)=0`$ and $`E`$ is nondecreasing, at a step $`s\to s+1\le k/2`$ the added term from the first sum is at most the removed term from the second, because $`q-r\le q-s-1`$. Hence the total loss cannot increase, proving the claimed monotonicity in the remaining regime.

## Prior work and what is new

[H. V. Chu, *Integers* 20 (2020) #A87, Thm. 1.1](https://math.colgate.edu/~integers/u87/u87.pdf) (arXiv:1906.03793) settles $`k=2`$ with common step, proving part of Chu's conjecture that no union of two arithmetic progressions is sum-dominant ([*J. Integer Seq.* 22 (2019) Art. 19.3.7, Conj. 17](https://cs.uwaterloo.ca/journals/JIS/VOL22/Chu/chu5.pdf)). [Kumar–Mohan–Pandey, *Integers* 26 (2026) #A58](https://math.colgate.edu/~integers/aa58/aa58.pdf) address the different-step $`k=2`$ conjecture and leave two cases with $`\max X_1>\min X_2`$ open. Comparisons of the generalized sumsets $`|\varepsilon_1A+\dots+\varepsilon_kA|`$ for general sets are the subject of the generalized-MSTD literature, starting with [Iyer–Lazarev–Miller–Zhang, *J. Number Theory* 132 (2012) 1054–1073](https://doi.org/10.1016/j.jnt.2011.10.006), which shows that every strict comparison of two sign patterns occurs for a positive proportion of sets; it contains no monotonicity statement for unions of progressions. None of these is asserted as part of this theorem. What this writeup adds is the higher-fold, balanced-sign monotonicity for every $`k`$ in the same-step case, with an exact interval-chain proof; no equivalent was found in targeted higher-fold/same-step, generalized-MSTD or public proof repository searches (repeated in the verification campaign, see the review report).

**The common-step hypothesis is essential.** For $`A=\{0,5\}\cup\{36,38,40\}`$ and $`k=8`$, the counts for $`s=0,1,2,3,4`$ are respectively $`241,302,315,314,315`$. In particular increasing the number of minus signs from two to three decreases the cardinality. The bundled check below verifies these exact counts by literal sums and differences.

## Reproducibility

Computation role: **SANITY-ONLY** (the proof uses no computation). The check was added in the verification campaign (the earlier finite checks were not bundled). From the repository root:

```
python3 self-posed/wave-26-2-two-progressions-mixed-fold-monotonicity/checks/check_mixed_fold_monotonicity.py
```

Standard library only, exact integer sets. It checks monotonicity for every $`A=q[0,a]\cup(B+q[0,c])`$ with $`0\le a\le c\le5`$, $`1\le q\le6`$, $`|B|\le q(c+3)`$ (separated, nested and reflected regimes; $`q`$ both $`\le k+1`$ and $`>k+1`$) and every $`1\le k\le9`$, and the counterexample counts. Expected output: `51408 same-step (A,k) cases monotone; different-step counterexample counts [241, 302, 315, 314, 315]`; runtime about 7 s.
