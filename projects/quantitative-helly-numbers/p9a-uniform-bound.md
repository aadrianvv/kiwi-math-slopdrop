# A uniform bound for quantitative lattice Helly numbers

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r005.md)

> **Lean (✅):** The full uniform bound is checked in [`uniform_helly`](../../formalization/KiwiLean/P9a/UniformHelly.lean), including the exact common lattice points retained by the subfamily. The auxiliary bound (1) is checked in [`quasipolynomial_total`](../../formalization/KiwiLean/P9a/QuasiTotal.lean), with coefficient 96 in the exponential term. [Replay](../../formalization/replays/check-p9a.sh).

*Statement spelled out (verification campaign).* For $S\subseteq\mathbb R^d$ and an integer $k\ge0$, the quantitative Helly number $c(S,k)$ is the least $t\ge0$ such that whenever convex sets $C_1,\dots,C_m$ have exactly $k$ points of $S$ in common, some at most $t$ of them already have exactly $k$ points of $S$ in common ([Averkov et al., Definition 1](https://arxiv.org/abs/1602.07839)). For a polytope $P$ with vertices in $\mathbb Z^d$ let $g(\mathbb Z^d,k)$ be the largest number of vertices of such a $P$ having exactly $k$ lattice points that are not vertices; by [Averkov et al., (7)](https://arxiv.org/abs/1602.07839), $g(\mathbb Z^d,k)\le c(\mathbb Z^d,k)\le\max\{g(\mathbb Z^d,0),\dots,g(\mathbb Z^d,k)\}$. The source question is item 2 of the "Open questions" in the introduction of that paper: "What is the behavior of $c(\mathbb Z^n,k)$ when both $k$ and $n$ vary? Does one have $c(\mathbb Z^n,k)\le C\cdot2^n\cdot k^{\frac{n-1}{n+1}}$ for all $k,n\in\mathbb N$, where $C>0$ is some absolute constant?" The theorem below answers this affirmatively for all $d,k\ge1$ (the question's $n\ge1$, $k\ge1$; the case $k=0$ is Doignon's $c(\mathbb Z^d,0)=2^d$). Theorem, equation and appendix numbers of Averkov et al. refer to arXiv v1 (25 Feb 2016); the journal version is Averkov, González Merino, Paschke, Schymura and Weltge, Adv. Appl. Math. 89 (2017) 76–101.

We propose an affirmative answer to [Averkov, González Merino, Henze, Paschke and Weltge (2016), Open Question 2](https://arxiv.org/abs/1602.07839). There is an absolute $C$ such that, for all integers $d,k\ge1$,
$$
 c(\mathbb Z^d,k)\le C\,2^d k^{(d-1)/(d+1)}.
$$
Here $c$ is the least number of sets always sufficient to retain exactly $k$ common lattice points from a finite family of convex sets with that many common lattice points.

The key estimate uses the **total** lattice point count. Write $L(P)$ for this count in a lattice polytope $P$, $v(P)$ for its vertex count and $\alpha_d=(d-1)/(d+1)$. We prove
$$
 v(P)\le \exp(O(\log^2(2d)))\, L(P)^{\alpha_d}. \qquad(1)
$$
This has the Andrews exponent with a subexponential dependence on dimension. Counting lattice points instead of volume here matters even for the unit simplex.

The argument groups vertices by the first scale at which the lattice fills a thin neighborhood of their supporting plane. At that scale we still have few parallel lattice layers locally. We use both regularities at once by averaging over balls centered outside the polytope.

## 1. Slicing and normalization

Use ambient dimension $d$, allowing affine lattices and lower-dimensional polytopes. Write $A_d$ for the least coefficient in (1), so $v(P)\le A_d L(P)^{\alpha_d}$. It is finite by [Averkov et al., Theorem 4 and (7)](https://arxiv.org/abs/1602.07839), with the empty case covered by parity. Alternatively our argument below works inductively starting at dimension four with the finitely many smaller dimensions known.

In dimension $j$ the lattice points of a polytope with $L$ lattice points lie on at most $D_j L^{1/j}$ parallel lattice hyperplanes, where $D_j=32j^4$. Indeed, the [width argument](supporting/geom26/uniform.md) uses only $u=\lfloor L^{1/j}\rfloor+1$ before its last substitution. For a lower-dimensional lattice polytope one hyperplane suffices. Each slice's lattice is affinely isomorphic to $\mathbb Z^{j-1}$, and every original vertex in a slice stays extreme when taking the hull of the lattice points there.

Let $d\ge4$, $m=\lceil d/2\rceil$ and $\theta=2m/(m+1)$. For any $m\le j\le d-1$ and any $j$-dimensional ambient lattice, successive slicing gives
$$
 v(P)\le d^{O(1)} A_m L(P)^{1-\theta/j}. \qquad(2)
$$
In fact the estimate starts with coefficient $A_m$ at $j=m$. By concavity a step from $j-1$ to $j$ costs at most $D_j^{\theta/(j-1)}$ since
$$
 \sum_i L_i^{1-\theta/(j-1)}
 \le (D_j L^{1/j})^{\theta/(j-1)} L^{1-\theta/(j-1)}.
$$
The product of these costs is polynomial in $d$, since $\sum_{j=m+1}^{d}(\log D_j)/(j-1)=O(\log d)$.

Take a full-dimensional $P$, deferring the lower-dimensional case to (3). Normalize affinely so the Euclidean unit ball $B$ satisfies $B\subset P\subset dB$ by John's theorem. The lattice now has the form $a+\Lambda$ with covolume $\Delta$. Set $V=\mathrm{vol}(P)/\Delta$, $R=1/d$ and $H=d^6$. For a unit vector $n$ and $0<s\le R$ let
$$
 E(n,s)=\{z: |\pi_{n^\perp}z|\le s,\quad |\langle z,n\rangle|\le s^2/R\}.
$$
Write $h_E(w)=\max_{z\in E}\langle w,z\rangle$. Call a scale filled for $n$ if every nonzero dual vector $w\in\Lambda^*$ has $h_{E(n,s)}(w)\ge H$.

At any filled scale, every translate of $E(n,s)/d$ meets $a+\Lambda$. Otherwise the flatness bound [Averkov et al., Theorem 12](https://arxiv.org/abs/1602.07839) gives $2h_E(w)/d\le d^{5/2}$ for a nonzero dual vector. Consequently one can tile space up to null sets by cells of volume $\Delta$ about lattice points, each inside the translate of $E(n,s)/d$ there. For example, split a measurable fundamental domain among the countably many covering translates by taking the first containing translate, translate each piece back to the cell about $a$, and extend by $\Lambda$-periodicity.

## 2. First filled scales

Choose an outward unit normal $n_v$ at each vertex. If scale $R$ fails to be filled for any one of these, some nonzero dual vector has length at most $H/R$ since $RB\subseteq E(n_v,R)$. We can then slice $P$ into at most $1+2dH/R$ levels. Using the bound in dimension $d-1$ and concavity gives
$$
 v(P)\le (1+2dH/R)^{2/d} A_{d-1} L(P)^{1-2/d}.
 \qquad(3)
$$
If the dual vector is nonprimitive we may divide it by its content. The same estimate covers dimension drop using just one slice.

Henceforth every chosen normal has scale $R$ filled. We have $V\le O(L(P))$. Indeed the corresponding tiling at scale $R$ has cell radius at most $\sqrt 2 R/d$. The body $(1-\sqrt 2 R/d)P$ is covered by cells centered in $P$, by convexity and $B\subseteq P$. Compare volumes.

For each vertex choose the smallest filled dyadic scale $s=R2^{-i}$, $i\ge0$, for $n_v$. This exists since the support in any fixed nonzero dual direction tends to zero as $s$ decreases. Write $U_s$ for the group of vertices at this scale. For each of them we have a nonzero dual vector with
$$
 h_{E(n_v,s)}(w)<4H, \qquad(4)
$$
by failure at $s/2$ and $E(n_v,s)\subseteq 4E(n_v,s/2)$.

## 3. Localizing the vertices

For $v\in U_s$ put $z_v=v+Rn_v$. Fix $y$ in space and count all such vertices with $|z_v-y|\le s$. If there are any, choose one of them $v_0$ and use $n=n_{v_0}$, $E=E(n,s)$. Write $p$ for the nearest point of $P$ to $y$. Since projection onto a closed convex set is nonexpansive and $v$ is the projection of $z_v$, all these vertices satisfy $|v-p|\le s$. Also
$$
 |z_v-z_{v_0}|^2=|v-v_0|^2+R^2|n_v-n|^2+
 2R\langle v-v_0,n_v-n\rangle\le4s^2 .
$$
Both terms $\langle v-v_0,n_v\rangle$ and $\langle v_0-v,n\rangle$ in the last inner product are nonnegative. Thus
$$
 |\pi_{n^\perp}(v-p)|\le s,\qquad
 -2s^2/R\le\langle v-v_0,n\rangle\le0.
$$
This cylinder is a translate of $E$, with the tangential center given by $p$ and the normal coordinate centered at $\langle v_0,n\rangle-s^2/R$.

Let $\kappa_j$ denote unit ball volume in dimension $j$ and put
$$
 M_s=\mathrm{vol}(E)/\Delta=2\kappa_{d-1}s^{d+1}/(R\Delta).
$$
The cylinder has at most $(1+1/d)^d M_s\le e M_s$ lattice points by the filled-scale tiling. Also $M_s\ge1$ for each occupied scale since even $E/d$ contains a full cell. By (4) the lattice points of the cylinder lie on at most $8H+1$ parallel lattice hyperplanes. On each take the hull of those points of **$P$** also in the cylinder and hyperplane. Each vertex being counted remains a vertex of the corresponding hull. Apply (2) in dimension $d-1$ and sum by concavity. Writing $\beta=\theta/(d-1)$, the count at $y$ is at most
$$
 d^{O(1)} A_m M_s^{1-\beta}. \qquad(5)
$$
Crucially, the enlargement factor in the lattice count was $(1+1/d)^d$. Using a ball of radius $2s$ about $v_0$ for the tangential bound would lose an exponential factor.

## 4. Averaging and closing the induction

All $y$ contributing to the count have distance from $P$ in $[R-s,R+s]$. This shell has volume $O(ds)\mathrm{vol}(P)$. For $s=R$ use $P+2RB\subseteq (1+2R)P$ and $ds=1$. For $s<R$ take the difference of the outer and inner parallel volumes. Indeed $P+(R+s)B\subseteq(1+2s)(P+(R-s)B)$, the smaller body lies in $(1+R)P$, and $ds\le1$. Integrate (5) over $y$. Each vertex contributes $\kappa_d s^d$, so
$$
 |U_s|\le d^{O(1)} A_m
 \frac{\mathrm{vol}(P)}{\kappa_d s^{d-1}} M_s^{1-\beta}
 \le d^{O(1)} A_m V^{\alpha_d} M_s^{2/(d+1)-\beta}. \qquad(6)
$$
For the second inequality use $\kappa_{d-1}/\kappa_d=O(\sqrt d)$,
$$
 V s^2=V^{\alpha_d} M_s^{2/(d+1)}
 \left(\frac{R\mathrm{vol}(P)}{2\kappa_{d-1}}\right)^{2/(d+1)},
$$
and $\mathrm{vol}(P)\le d^d\kappa_d$.

The exponent saving is small but strictly positive,
$$
 \beta-\frac{2}{d+1}
 =\frac{2(2m-d+1)}{(m+1)(d-1)(d+1)}\gg d^{-3}.
$$
The occupied $M_s$ are at least one, separated by factors of at least $2^{d+1}$. Thus summing (6) costs only $O(d^2)$ by a geometric series. Since $V\ll L(P)$, we get
$$
 A_d\le\max\left\{(1+2d^8)^{2/d}A_{d-1},\ d^{O(1)} A_{\lceil d/2\rceil}\right\}.
$$
Iterating the first option costs $\exp(O(\sum_{j\le d}\log(2j)/j))$. The second option occurs at most $O(\log d)$ times and costs a polynomial per occurrence. This proves (1).

## 5. From total counts to the Helly number

In dimension one a lattice polytope has at most two vertices. In higher dimensions suppose there are $k\ge1$ nonvertex lattice points. If $v(P)\le k$, apply (1) with $L(P)\le 2k$, absorbing $\exp(O(\log^2(2d)))$ into $C2^d$. Otherwise $L(P)<2v(P)$ and (1) implies $\log k=O(d\log^2(2d))$. For sufficiently large $d$ this is within the range of the [two-exponent slicing estimate](supporting/geom26/uniform.md), which gives the required bound on $v(P)$. For bounded dimensions use Averkov et al., Theorem 4. The zero-nonvertex case gives at most $2^d$ vertices by parity. Taking the maximum over nonvertex counts up to $k$ now gives the asserted bound on $c$ by Averkov et al., (7).

## Scope and literature

This is an unrefereed proposal. The main new estimate is (1), with the local argument in §§2–4. The classical volume theorem of Andrews (1963) is discussed in [Averkov et al., Appendix B](https://arxiv.org/abs/1602.07839) and [Dillon's account of the Konyagin–Sevast'yanov proof](https://arxiv.org/abs/2606.30856). The argument here uses total counts throughout the induction. [The earlier range estimate](supporting/geom26/uniform.md) supplies the remaining case where the vertices outnumber the nonvertices. The bound does not determine the optimal absolute constant.

Searches for discrete quantitative Helly and Doignon bounds and lattice polytope vertex counts included arXiv, DataCite, Crossref dissertation records and the two comparison repositories. No matching uniform bound surfaced. Some dissertation and citation queries were rate-limited, so priority remains uncertain.

## Prior work and what is new

*Added by the verification campaign.* Credited ingredients, none of them new here: the polytopal description $g\le c\le\max_{\ell\le k}g(\cdot,\ell)$ ([Averkov et al., Theorem 2 and (7)](https://arxiv.org/abs/1602.07839)); the linear bound $c(S,k)\le\lfloor(k+1)/2\rfloor(h(S)-2)+h(S)$ ([Averkov et al., Theorem 3](https://arxiv.org/abs/1602.07839)); the fixed-dimension bound $c(\mathbb Z^n,k)\le(3n)^{5n}k^{(n-1)/(n+1)}$ ([Averkov et al., Theorem 4](https://arxiv.org/abs/1602.07839)), used only for finitely many dimensions; the flatness theorem with $\mathrm{Flt}(n)=n^{5/2}$ ([Averkov et al., Theorem 12](https://arxiv.org/abs/1602.07839), which cites Barvinok, *A Course in Convexity* (2002), Thm. 8.3); John's theorem; the dimension-slicing induction of the proof of Averkov et al., Theorem 4; Doignon's theorem $g(\mathbb Z^d,0)=2^d$. The sublinear bound $c(\mathbb Z^n,k)\le 2^n k\,e^{-\Omega(\log^{1/7}k)}$ is [Chestnut, Hildebrand and Zenklusen, Theorem 3.9](https://arxiv.org/abs/1512.07126); Andrews' vertex–volume theorem is discussed in [Averkov et al., Appendix B](https://arxiv.org/abs/1602.07839) and reproved in [Dillon (2026), Theorem 1](https://arxiv.org/abs/2606.30856), both with unspecified or superexponential dimension dependence. What this writeup adds: the vertex–lattice-point estimate (1) with coefficient $\exp(O(\log^2(2d)))$, proved by the filled-scale localisation of §§2–4 and an induction that halves the dimension, and, combined with the range estimate of the [supporting note](supporting/geom26/uniform.md), an affirmative answer to Question 2. The verification campaign's search (arXiv, citing works of Averkov et al., Zenodo; see the [report](../../review/reports/r005.md)) found no earlier statement of (1) or of the uniform bound.

**Reproducibility.** The proof uses no computation; nothing is bundled for this part (the script in `supporting/geom26/check.py` belongs to the six-point part P9c).

**Comparison with Question 2.** [Averkov et al., Theorem 4](https://arxiv.org/abs/1602.07839) give the factor $(3d)^{5d}$ with the same power of $k$. Their second open question asks for $C2^d$ with $C$ absolute. Earlier [sublinear estimates](https://arxiv.org/abs/1512.07126) do not imply this dependence on dimension. [Dillon, Theorem 1](https://arxiv.org/abs/2606.30856) bounds vertices in terms of volume. Passing to the total lattice point count with uniform dimension control is the additional step in (1).
