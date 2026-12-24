# The surface-area coordinate in the polytopal boundary flag law

Use the hypotheses and notation of [*Random samples on the boundary of a polytope: flag laws and two limiting regimes*](random-polytope-wall-fluctuations.md), hereafter the flag theorem, including $d\ge3$, $M=(\log n)^{d-2}$ and either sampling model. Put
$$
 D_n=n\big(V_{d-1}(K)-V_{d-1}(Q_n)\big),\qquad \mathbf W=(\mathbf f,D_n),
$$
where $2V_{d-1}$ is surface area on full-dimensional bodies.

**Theorem.** For a vector $m$ and matrix $V$ common to the two sampling models,
$$
 M^{-1}\mathbb E\mathbf W\to m,\qquad
 M^{-1}\operatorname{Cov}\mathbf W\to V,\qquad
 \frac{\mathbf W-\mathbb E\mathbf W}{\sqrt M}\Longrightarrow N(0,V)
$$
in law and all polynomial moments. All mean and variance coefficients are strictly positive. The rank is **$d-1$**. The face block has the flag universality of the flag theorem; no such universality is asserted for the added coordinate. Joint convergence with the independent missing-volume limit remains valid.

## 1. Radial allocation

Fix $o$ as in the flag theorem and $\epsilon_0>0$ small enough that with exponentially high probability $Q_n$ contains $B(o,2\epsilon_0)$; one can enforce this by the same fixed neighborhoods. For a mixed lower-cap facet $F$ let $h_F$ be its signed supporting distance from $o$ (positive if $o$ lies strictly on the occupied side) and write $\pi(x)$ for radial projection from $o$ onto $\partial K$. Assign to this oriented tuple the extra weight
$$
 W(F)=\frac n2\big[\mathcal H^{d-1}(\pi F)-\mathcal H^{d-1}(F)\big]\mathbf1_{\{h_F\ge\epsilon_0\}},
 \tag{1}
$$
using zero directly if the test fails. Use zero for wall subfacets. Except on the exponentially rare event, the sum is exactly $D_n$: the images of all facets partition $\partial K$ up to null sets, and old wall facets project identically. Errors are exponentially small in every fixed $L^q$, since the cutoff bounds the Jacobian and the count has polynomial moments.

On the part projecting to an old wall $H$ with support distance $h_H$ from $o$, the radial Jacobian is
$$
 J_F(x)=\lambda(x)^d h_F/h_H,\qquad \pi x=o+\lambda(x)(x-o).
 \tag{2}
$$
Indeed spherical projection of surface area from a plane at distance $h$ has Jacobian $h/|x-o|^d$, by orthogonal projection onto the tangent plane of the sphere. The cutoff bounds $\lambda$ by $\operatorname{diam}(K)/\epsilon_0$. An assigned tuple has all coordinates in $|b_l|\le C e^{-t_l}$, so its $(d-1)$-area is $O(e^{-T})$ by expanding its wedge of differences: every component in the frame omits one exponent $t_l\le m_{\rm top}+O(1)$ where $m_{\rm top}=\max(t_{d-1},t_d)$, and $T=\sum t_l-m_{\rm top}$. Thus $|W(F)|\le C y$ in the label notation $y=ne^{-T}$. The extra factor is harmless in the moment bound (6) of the flag theorem and in its proof under tilted intensities. Equations (7)–(10), (19) and the associated arguments there hold unchanged.

At every fixed limit label of §3 of the flag theorem, the added weight converges. Indeed, keeping the anchor columns in $w$ coordinates fixed, expand $n$ times the oriented wedge of differences. Terms omitting coordinate $l$ carry factor $y e^{t_l-m_{\rm top}}$. Only the two terminal terms survive. They yield a nonzero limiting wedge: the cutting plane in the scaled coordinates has strictly positive coefficients $\beta_l$ by (13) there, and the unscaled normal is proportional in the dual basis to $(e^{t_l}\beta_l)_l$. Equivalently the two surviving minors of the $w$ differences are nonzero components of that scaled normal. Thus the outward normal converges to a positive combination, normalized, of the two outward terminal normals. All anchors tend to $v$, and $h_F$ tends to the corresponding support distance of $K$, larger than $\epsilon_0$.

For a relative interior point of $F$ with fixed strictly positive barycentric coordinates, every earlier $w_l$ is positive, as are both terminal coordinates because the tuple is mixed. On reaching an incident wall from that point along the outward radial ray, the excess factor $\lambda-1$ for that wall is its inward linear slack divided by the slack at $o$ minus that at the point. Earlier walls have larger order of slack than the terminal pair, by the first nonzero index property and strict gaps. Nonincident walls cannot win since their slacks stay bounded below. For the terminal pair the leading excesses are $e^{-t_i}w_i/\rho_i$ with $\rho_i$ the corresponding coordinates of $o$. Their comparison is fixed up to a common factor; ties have zero simplex measure as the tuple includes points from both walls with their other terminal coordinate positive. Also $\lambda\to1$. By bounded convergence in (2) over the barycentric simplex, (1) therefore has a limit. This argument works in the common first frame for either of the two shifted scores.

Consequently the mean and covariance limits are given by (15) in the flag theorem with the extra limiting weight just described, integrating and summing **over the actual partial flags** instead of multiplying the result for a single flag by their number. The same cumulant and likelihood proofs give the joint Gaussian law and moment convergence. It remains to show genuine additional variance and a positive mean.

## 2. A continuous perturbation with identical face counts

Use the old singleton sites, $p=1$, of §4 of the flag theorem. Denote the wall of the variable by $H_i$. The $d-1$ other points there form a simplex $B$ of dimension $d-2$ with the crossing point in its relative interior. The opposite-wall point is $z$, and $F=\operatorname{conv}(B,z)$ is the mixed facet before the variable moves out. Think of the fixed hull $Q^0$ without the variable. In a sufficiently small crossing neighborhood, an outward move of the variable $u$ within $H_i$ adds precisely the pyramid over $F$ with apex $u$. Indeed only $F$ is strictly visible: at the crossing its old ridge $B$ has exactly the old wall and $F$ incident to it; the variable stays on the old wall and moves past $F$. The uniform guards of the flag theorem exclude new visibility through an exterior point, and the finitely many buffer tests give a common crossing neighborhood. The same reasoning applies to small generic perturbations of the prescribed locations. In particular every sufficiently small strictly outward move yields the same face vector.

Write $A_0=\operatorname{conv}(B,u)$ for the wall portion added, and use $|G|$ for $(d-1)$-area. Let $\nu_F$ be the outward normal of $F$ before the addition and $\nu_i$ the old wall normal. The increase of surface area is the sum of the areas of all new pyramid sides (including $A_0$), minus $|F|$. The vector areas of these sides sum to $|F|\nu_F$ by the divergence theorem on the pyramid. Hence the increase is at least
$$
 (1-\nu_i\cdot\nu_F)|A_0|.
 \tag{3}
$$
Since $t_i=t_j$ at the sites and the plane in $w$ coordinates is near $\sum w_l=1$, the angle factor is bounded below by a positive constant for large fixed gaps, uniformly over sites. Indeed the earlier normal components relative to the terminal ones are $O(e^{-B_0})$ in that basis. At a fixed small transverse displacement $\eta>0$ in $w$ coordinates the area $|A_0|$ is at least $c\eta e^{-T}$: all its difference vectors are on $H_i$, with restricted Jacobian a constant times $\prod_{l\ne i} e^{-t_l}=e^{-T}$.

At a much smaller but still strictly outward displacement $\eta'>0$, the surface increase is at most $C\eta' e^{-T}$. At zero displacement the new mixed sides triangulate $F$ and $A_0$ has zero area. Each side area varies by at most $C\eta'e^{-T}$ by the same wedge expansion as in §1 (bounded scaled coordinates and a common bound for every minor difference). All comparisons persist with fixed factors in sufficiently small open balls, first picking $\eta$, then $\eta'$ and finally the ball radii. Since $n e^{-T}$ is bounded above and below by positive constants there, the two outside alternatives give identical face counts and a uniformly positive separation in $D_n$.

Use exactly the conditional experiment of the flag theorem with these two balls as the alternatives. To allow for continuous changes within the balls, one may take conditional expectations given the independently selected alternative labels: for each good site and every choice elsewhere, the signed change in $D_n$ has the same sign and magnitude bounded below, with no change in $\mathbf f$. For a projection $b\cdot\mathbf f+cD_n$ with $c\ne0$, its first-order conditional projections onto the independent site labels are orthogonal and each has variance at least a constant times $c^2$ since both label probabilities are bounded below. The sum of these variances is a lower bound for the full conditional variance, by orthogonal projection. The expected number of good sites is $\gtrsim M$. This establishes the additional rank, the remaining directions having the rank proved in the flag theorem. For the mean, compare each choice to the simultaneous selection of the larger hull additions (the $\eta$ alternative) at all good sites. Surface area is monotone under convex inclusion by the Cauchy projection formula, so the resulting deficit remains nonnegative. Switching back to any smaller-displacement alternative increases the deficit by at least the stated positive gap, independently of other locations. The expected number of such switches is $\gtrsim M$, proving positivity of the mean coefficient.

## 3. Independence from bounded local data

More generally in either model the centered normalized Gaussian limit above is asymptotically independent of any convergent uniformly bounded vector of statistics of the process in deterministic regions $E_n$ such that
$$
 n\mu(E_n)=O(1),\qquad
 n\mu(E_n\cap P_A(t))\to0
 \tag{4}
$$
at almost every fixed limiting label of §3 of the flag theorem. Indeed the proof in its §6 resamples the process inside $E_n$ and gives $o(M)$ for the variance of the change in each integrated score by (10), (4) and dominated convergence. This gives independence in the Poisson law and joint polynomial moment convergence by uniform integrability. Its (19) transfers the conclusion to fixed size for every bounded local factor. Thus (4) applies in particular to the vertex balls of radius $R n^{-1/(d-1)}$ for fixed $R$. The missing-volume result follows by the same approximation (21) there.

For later use, one may include in $E_n$ any finite collection of tubes of radius $R n^{-1/(d-k)}$ about fixed $(k-1)$-faces, $2\le k\le d-2$. In each wall, project the face orthogonally to the wall's plane, obtaining a polytope of dimension at most $k-1$. Its radius-$h$ neighborhood within the bounded wall has measure $O(h^{d-k})$ by orthogonal coordinates; in a radius-$r$ ball with $h\le r\le1$ it has measure $O(r^{k-1} h^{d-k})$ by enlarging its containing affine space to dimension $k-1$. This proves (4), since typical patches shrink to a vertex and $k-1>0$. $\square$
