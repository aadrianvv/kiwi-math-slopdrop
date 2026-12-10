---
id: Wave 36.4
rank: 10
path: results/enumerative-combinatorics/wave-36-4-lis-first-value-limit/PROOF.md
read: second
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — not re-searched in this second read; ingredients Cator–Pimentel 2012 (Busemann/Hammersley), Tiskin (Monge LIS)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (external: Cator–Pimentel arXiv:0901.2450 Thm 2.2, (3.2), Prop 3.1(3), Prop 3.2, Cor 5.4–5.5)
summary: Independent second read of the proof as it stands (including the first-read repair of the boundary-output fact in §2); every step re-derived, cited Cator–Pimentel statements opened and matched, no gap found.
---

# Second read — Wave 36.4 (smallest first value of an LIS)

Independence: I did not open `review/reports/wave-36-4.md` or any `git log`/`git show`
output for this entry. I read `PROOF.md`, `supporting/LIS-FIRST-VALUE-SQUARE-ROOT.md` and
`checks/` as they stand.

## 1. Statement reviewed

$`\pi`$ uniform on $`S_n`$; a position is a *first point* if some LIS starts there;
$`M_n`$ = least value at a first point, $`R_n`$ = largest first position. Claim: (i)
$`(R_n,M_n)/\sqrt n\to(R,Y)`$ in law, where $`P(R\in dr,Y>y)=e^{-r}e^{-(1+r)y}dr`$; (ii)
$`\{M_n/\sqrt n\}`$ is uniformly integrable; (iii) $`P(Y>y)=e^{-y}/(1+y)`$ and
$`\mathbb EM_n/\sqrt n\to e\,E_1(1)=0.59634736\ldots`$; (iv) $`\mathbb ER_n/\sqrt n\to1`$; (v) the
first point at position $`R_n`$ has value $`M_n`$.

## 2. Proof read (what I re-derived)

**§1 coupling.** Strip $`(0,t_n)\times(0,\infty)`$, $`t_n=\sqrt n`$: heights of arrivals form a
rate-$`t_n`$ Poisson process, so $`V_n\sim\Gamma(n,t_n)`$, $`V_n/t_n\to1`$ a.s. by exponential
Chernoff tails and Borel–Cantelli (no independence needed) — OK. Horizontal marks i.i.d.
uniform and independent of heights — uniform permutation — OK. Test
$`L(0,q_n)-L((x,0),q_n)>0\iff`$ every longest path starts at $`x`$-coordinate $`<x`$: checked
from the box convention (points of $`(p,q]`$ strictly above-right of $`p`$) — OK. Busemann
stabilisation: I opened Cator–Pimentel (arXiv:0901.2450). Theorem 2.2(2) holds on one
probability-one event for **every** sequence $`z_n`$ with $`z_n/\|z_n\|\to(\cos\alpha,\sin\alpha)`$,
so the random, non-monotone endpoints $`q_n=(t_n,T_n)`$ (reflected) are covered; (3.2) gives
eventual equality of differences with $`B_\alpha`$; I also checked the direct coalescence
argument in the text (common point $`c`$ on both rays lies on both finite geodesics for large
$`n`$, lengths are additive along a geodesic through a Poisson point). Reflection through the
origin maps the north-east picture to $`\alpha=5\pi/4`$. Corollary 5.5 ($`\nu^\alpha=\bar\nu_{\lambda(\alpha)}`$,
$`\lambda=\sqrt{\tan\alpha}=1`$) gives the horizontal increments as a rate-one Poisson process;
Prop. 3.1(3) (diagonal symmetry, $`5\pi/2-\alpha=\alpha`$) gives the vertical ones — OK. Hence
$`R^{\rm coord}_n\to R`$, $`H^{\rm coord}_n\to H`$ a.s., both finite. Antichain of first points
(prefixing argument) — OK; so the rightmost first point has the least height and (v) holds.
Eventual equality with an actual Poisson point: values lie in the finite set of
$`x`$-coordinates of points in a bounded box, a convergent sequence in a finite set is
eventually equal to its limit — OK. Rank conversion by the Poisson SLLN at rational
$`x,y`$ plus monotone bracketing — OK.

**§2 dynamics.** Single-mark rule re-derived: for $`x<u`$,
$`L((x,v^-),q)=\max\{L((x,v^+),q),1+L((u,v),q)\}`$, and $`L((\cdot,v^+),q)`$ equals
$`L((u,v^+),q)`$ exactly on $`[s,u)`$ ($`s`$ = last particle left of $`u`$), so the increment is on
$`[s,u)`$: particle at $`s`$ removed, one created at $`u`$ — OK. Configuration at height $`y`$
depends only on points above $`y`$ (box convention), so it is independent of marks below — OK.
Equivalence "particle at $`R`$ at height 0 never moved on $`[0,y]`$" $`\iff`$ ($`S`$ does not move and no
mark in $`(0,S)\times(0,y)`$): both directions checked using "particles move right, the
nearest-left particle of $`u`$ jumps, so no overtaking" — OK.

*The repaired boundary-output fact* (blockquote in §2), checked line by line: crossings of
$`c`$ are exactly the marks $`u>c`$ with no particle in $`(c,u)`$; marks $`u\le c`$ do not affect
$`(c,\infty)`$; hence the configuration on $`(c,\infty)`$ and the crossing times are a fixed map
$`\Phi`$ of the shifted right-hand data. By the single-mark rule, $`L((c,\cdot),q)`$ jumps by one
when passing down through a mark iff $`s\le c<u`$, i.e. at a crossing, so crossing times =
vertical Busemann increments on $`\{c\}\times(0,y)`$, a rate-one Poisson process — so
$`P(\Phi(\text{input})\text{ has no crossing})=e^{-y}`$ for the input law (rate-one Poisson on
$`(0,\infty)`$, independent rate-one marks), which is the same for every $`c`$. Conditioning on
$`S=r`$: the Poisson process to the right of its first atom is again rate-one Poisson,
independent of $`\nu|_{(0,r]}`$ and of the marks; while the tagged particle sits at $`r`$ its
first jump is exactly the first crossing of $`r`$ — OK. Thus
$`P(R\in dr,\tau>y)=e^{-r}dr\cdot e^{-y}\cdot e^{-ry}`$ — OK. $`\tau<\infty`$ a.s.; the particle at
$`R`$ arrived via the mark $`(R,\tau)`$; distinct $`x`$-coordinates force $`Y=\tau`$ — OK.
Marginal $`\int_0^\infty e^{-r}e^{-(1+r)y}dr=e^{-y}/(1+y)`$, and
$`\int_0^\infty e^{-y}/(1+y)\,dy=e\,E_1(1)`$ — recomputed (mpmath: 0.596347362323194…).

**§3 means.** Insertion identity $`\mathbb ER_n=(n+1)(f_{n+1}-f_n)`$: re-derived (gaps
$`0,\dots,R_n-1`$ raise the LIS; new permutation uniform). Monge inequality
$`l[1,n+1]+l[2,n]\le l[1,n]+l[2,n+1]`$: re-derived via crossing piecewise-linear increasing
curves and tail exchange (positions stay in the right intervals because the curves start at
$`1/2,3/2`$ and end at $`n+3/2,n+1/2`$) — OK; averaging gives concavity. Secant bracketing:
$`\sqrt n\cdot 2\sqrt n(1-\sqrt{1-\varepsilon})/(\varepsilon n)\to 2(1-\sqrt{1-\varepsilon})/\varepsilon\to1`$
and symmetrically — OK. UI: $`\mathbb E(X_n-K)_+\to\mathbb E(R-K)_+`$ and
$`X\mathbf 1_{X>2K}\le2(X-K)_+`$ — OK. Inversion symmetry and $`M_n\le`$ largest first value —
OK, so $`M_n/\sqrt n`$ is UI and $`\mathbb EM_n/\sqrt n\to\mathbb EY`$.

**Supporting file** (order-only argument): deletion bound, rectangle bound
$`\limsup P(M_n/\sqrt n\le s)\le Ks+2/K`$ (Markov with $`\mathbb ER_n\le\mathbb EL_{n+1}\sim2\sqrt n`$)
and the $`1/24`$ integral — checked; not needed for the main theorem.

Not checked line by line: the formal Markov-time-reversal paragraph of §2 (it is explicitly
superseded by the repair and not used); Seppäläinen's stick-process paper (no longer used).

## 3. Edge cases and hypotheses
Points on the axes / equal coordinates have probability zero; the midpoint $`T_n`$ avoids
boundary points; small $`n`$ only affect UI through finitely many terms. The theorem is a
pure limit statement, so no explicit threshold is needed.

## 4. Cited results
| Citation | Used for | How verified |
|---|---|---|
| Cator–Pimentel, arXiv:0901.2450, Thm 2.2(2),(3), (3.2) | stabilisation of finite differences for every endpoint sequence | opened PDF, read statement |
| same, Prop 3.1(3), Prop 3.2, (3.4), Cor 5.4–5.5 | Busemann measures are rate-one Poisson (horizontal, vertical); Hammersley dynamics | opened, read |
| Cator–Groeneboom, arXiv:math/0506590, Thm 3.1 | "compare" reference for the Burke property | opened, statement matches |
| Tiskin arXiv:0707.3619; Korogi arXiv:2610.20983; Arlotto–Nguyen–Steele arXiv:1408.6750 Rem. 10 | Monge inequality credit / context | abstracts only (inequality re-proved independently) |

## 5. Prior work
Not repeated (second read is correctness-only). Credits in the file are consistent with what
I opened.

## 6. Reproducibility
`python3 checks/lis_first_value.py`: output matches REPLAY.md verbatim (46233 permutations,
~1 s). Independent SANITY-ONLY simulation (own Python code, not bundled, patience sorting for
LIS-from-each-position), $`n=4000`$, 3000 samples: mean $`M_n/\sqrt n`$ = 0.591, mean
$`R_n/\sqrt n`$ = 0.980; joint survival $`P(R_n/\sqrt n>r,M_n/\sqrt n>y)`$ vs
$`e^{-y}e^{-r(1+y)}/(1+y)`$: (0.5,0.5) 0.199 vs 0.191; (1,0.3) 0.159 vs 0.155; (0.2,1) 0.124 vs
0.123; the identity "value at position $`R_n`$ equals $`M_n`$" held in every sample. The C++
simulation was not rerun.

## 7. Changes made
None.

## 8. Open gaps and coordinator requests
None.
