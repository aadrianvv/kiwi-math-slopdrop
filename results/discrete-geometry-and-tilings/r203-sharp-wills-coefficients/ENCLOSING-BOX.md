# A diagonal-projection sharpening of Davenport's bound and the enclosing-box inequality

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r203.md). This proposed proof is independent of the [two-sided discrepancy estimate](PROOF.md).

## Prior work and what is new

In [*Bounds on the lattice point enumerator of convex bodies*, Oberwolfach Report 39/2004, p. 2089](https://ems.press/content/serial-article-files/45962#page=23), M. Henk asks whether the volume and half-surface coefficients of Wills' proposed upper bound can be retained, and reports a sharper enclosing-box conjecture of Ehrhart, known there in dimensions at most three. We prove both by a planar trapezoid estimate and induction on dimension.

[Ehrhart's original three-dimensional Conjecture (6), 1964, p. 145](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Ehrhart/Erhart2.pdf#page=8) uses widths in the coordinate directions and equality for lattice boxes parallel to the axes. The all-dimensional formulation used here is the one recorded by Henk. The box is coordinate-parallel, not a box chosen among arbitrary rotations or changes of lattice basis. The projection bound below implies the result for arbitrary real endpoints as well as for integer endpoints.

## Statements

Use $G(K)=\#(K\cap\mathbb Z^n)$ for compact convex $K\subset\mathbb R^n$. Write $K_I$ for its orthogonal projection onto the coordinates $I\subseteq[n]$, and $|K_I|_{|I|}$ for the volume in that coordinate space. In dimension zero the volume is $1$ for a nonempty set and $0$ for the empty set. All functionals below vanish on the empty set. Write $|K|=|K|_n$ and use the intrinsic volumes normalized by
$$
 |K+rB|=\sum_{j=0}^n\kappa_{n-j}r^{n-j}V_j(K),
$$
where $B$ is the Euclidean unit ball and $\kappa_i$ the volume of the $i$-dimensional unit ball. Thus $V_n(K)=|K|$, and $V_{n-1}(K)$ is half the surface area in full dimension.

For $v\ne0$ define
$$
 P_v(K)=\|v\|_2\,|\operatorname{proj}_{v^\perp}K|_{n-1},
 \qquad
 \Phi_n(K)=2^{-n}\sum_{\varepsilon\in\{-1,1\}^n}P_\varepsilon(K).
$$
In particular $\Phi_1$ is the nonemptiness indicator.

**Theorem.** For every $n\ge1$ and compact convex $K\subset\mathbb R^n$,
$$
 G(K)\ \le\ |K|+\Phi_n(K)
        +\sum_{\substack{I\subseteq[n]\\ |I|\le n-2}}|K_I|_{|I|}.
 \tag{1}
$$
This replaces the entire codimension-one sum in the classical coordinate-projection bound by the mean diagonal-projection term. By (6) below, for a full-dimensional body the new term is at most half the surface area, whereas the original sum is at least half the surface area. For comparison, the classical upper bound follows at once by placing disjoint-interior unit cubes at the lattice points and expanding $|K+[-1/2,1/2]^n|$ by successive extrusion; see also [Henze, Lemma 1.1](https://arxiv.org/pdf/1203.4075#page=2).

**Corollary (enclosing box).** For every coordinate box $Q=\prod_i[a_i,b_i]\supseteq K$,
$$
 \boxed{\quad G(K)\ \le\ V_n(K)+V_{n-1}(K)+\sum_{j=0}^{n-2}V_j(Q).\quad} \tag{2}
$$
In particular this holds for the smallest enclosing lattice box, with $a_i=\lfloor\min_K x_i\rfloor$ and $b_i=\lceil\max_K x_i\rceil$ for $K\ne\varnothing$. The box convention is coordinate-parallel; in fact real endpoints suffice. For full-dimensional $K$ and this smallest lattice box, equality holds precisely for lattice boxes.

**Corollary (first two intrinsic-volume coefficients).** For $n\ge2$,
$$
 G(K)\le V_n(K)+V_{n-1}(K)+\sum_{j=0}^{n-2}\binom nj V_j(K). \tag{3}
$$
Both leading coefficients are sharp, by $K=[0,N]^n$ for integers $N\to\infty$. This is not the false bound with coefficient one on every intrinsic volume of $K$. Nor is it a bound solely by volume and surface area as in [Henk–Wills, Theorem 1.1](https://arxiv.org/pdf/0705.2088#page=1), which uses a larger surface coefficient and an affine spanning hypothesis on the lattice points.

## 1. The planar step

For a compact convex set $C$ in the $(x,y)$-plane let $C_k=\{x:(x,k)\in C\}$ and write $w_C(\ell)=\max_C\ell-\min_C\ell$ for the width in a linear functional $\ell$, zero for the empty set. For any $c>0$,
$$
 \sum_{k\in\mathbb Z}\bigl(|C_k|_1+c\,{\bf1}_{C_k\ne\varnothing}\bigr)
 \le |C|_2+\frac{w_C(x+cy)+w_C(x-cy)}2+c\,{\bf1}_{C\ne\varnothing}.
 \tag{4}
$$
Indeed, if there are occupied integer rows they are consecutive, say $p,\ldots,q$, with intervals $[a_k,b_k]$ of lengths $\ell_k$. The trapezoids joining consecutive rows lie in $C$ and have disjoint interiors, whence
$$
 |C|_2\ge\sum_{k=p}^q \ell_k-\frac{\ell_p+\ell_q}{2}.
$$
Testing opposite endpoints in the first and last rows gives
$$
 w_C(x+cy)\ge b_q-a_p+c(q-p),\qquad
 w_C(x-cy)\ge b_p-a_q+c(q-p).
$$
Adding proves (4), also for $p=q$ and for zero-length rows. If no row is occupied there is nothing to prove.

## 2. Integrating the planar step

Write $n=m+1\ge2$, $D=K_{[m]}$ and $K^k=\{z\in\mathbb R^m:(z,k)\in K\}$. We claim
$$
 \sum_{k\in\mathbb Z}\left(|K^k|_m+\Phi_m(K^k)\right)
 \le |K|+\Phi_n(K)+\Phi_m(D).
 \tag{5}
$$
For each $\eta\in\{-1,1\}^m$ take $c=\sqrt m$ and $u=\eta/c$. For $w\in u^\perp\subseteq\mathbb R^m$ apply (4) to
$$
 C(w)=\{(x,y):(w+xu,y)\in K\}
$$
and integrate in $w$. The length terms integrate to $|K^k|_m$, the area to $|K|$, and the nonemptiness terms multiplied by $c$ integrate to $P_\eta(K^k)$ on the left and $P_\eta(D)$ on the right.

The width in $x\pm cy$ is the length of the image of $C(w)$ under that linear functional. In the $(x,y)$-plane its kernel is the line spanned by $(c,\mp1)$, and its normalizing factor is $\sqrt{1+c^2}$. Projection of $K$ orthogonally to $(\eta,\mp1)^\perp$ leaves the $w$-coordinate fixed and projects each planar fiber onto that functional's unit direction. Thus the integrated width is exactly $P_{(\eta,\mp1)}(K)$. This calculation uses Fubini on compact convex sets and their projections; for $m=1$ the base has dimension zero. Averaging over $\eta$ proves (5).

## 3. Projection comparisons

We need
$$
 \Phi_d(A)\le V_{d-1}(A)\le
 \sum_{i=1}^d |A_{[d]\setminus\{i\}}|_{d-1}. \tag{6}
$$
For a full-dimensional polytope $A$, projection along $v$ gives
$$
 P_v(A)=\frac12\sum_{F\ {\rm facet}} |F|_{d-1}\,|v\cdot\nu_F|,
$$
with $\nu_F$ its outer unit normals: the two sides over almost every projected point give exactly two endpoints, and each facet projects with factor $|v\cdot\nu_F|/\|v\|_2$. Now
$$
 \mathbb E_\varepsilon|\varepsilon\cdot\nu_F|
 \le(\mathbb E_\varepsilon(\varepsilon\cdot\nu_F)^2)^{1/2}=1
 \le\sum_i|(\nu_F)_i|.
$$
This proves (6). In dimension one it also holds directly. By Hausdorff continuity of projection volumes and intrinsic volumes the inequalities extend to every compact convex $A$, including lower-dimensional sets. For example, take outer polytopes between $A$ and $A+\delta B$, and for intrinsic volumes interpolate the Steiner polynomials from their values at $d+1$ fixed radii.

## 4. Induction

In dimension one (1) is the interval count. Apply (1) in dimension $m$ to each $K^k$, then sum. The two leading terms are controlled by (5). For every $I\subseteq[m]$, the elementary interval count along the last axis and integration in the $I$-coordinates give
$$
 \sum_{k\in\mathbb Z}|(K^k)_I|_{|I|}
 \le |K_{I\cup\{n\}}|_{|I|+1}+|K_I|_{|I|}. \tag{7}
$$
Indeed $(K^k)_I$ is the slice at height $k$ of $K_{I\cup\{n\}}$. The empty-index case is just the count on the last coordinate projection.

For $|I|\le m-2$ the two terms in (7) account for every projection in the remainder of (1) exactly once, except for subsets of $[m]$ of size $m-1$. The sum over these remaining subsets bounds $\Phi_m(D)$ by (6). This proves (1).

## 5. Consequences and equality

For a coordinate box $Q$, $V_j(Q)=\sum_{|I|=j}|Q_I|_j$: in the outer parallel body, partition by the face containing the nearest point in its relative interior. Each $j$-face contributes its $j$-volume times $2^{-(n-j)}\kappa_{n-j}r^{n-j}$, and there are $2^{n-j}$ copies for each choice of free coordinates. Degenerate boxes follow by continuity. Thus (1), (6) and inclusion give (2).

To see (3), a coordinate projection has $j$-volume at most $V_j(K)$. Let $L$ be the image of $K$ under that projection and $B'\subset B$ the unit ball in the perpendicular subspace. Indeed the coefficient of $r^{n-j}$ in $|K+rB'|$ is exactly $|L|_j\kappa_{n-j}$ by Fubini and the leading term of the Steiner polynomial in every nonempty fiber (divide by $r^{n-j}$ and let $r\to\infty$; boundedness of the fibers gives domination). This coefficient is at most the corresponding coefficient $\kappa_{n-j}V_j(K)$ for $B$, as required. Here we use standard mixed-volume polynomiality and monotonicity (R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Chapter 5).

Finally suppose $K$ has nonempty interior and attains equality in (2) with the smallest lattice box. Then $K$ must itself be a lattice polytope: if it has no lattice points equality is impossible, and otherwise apply (1) to $A=\operatorname{conv}(K\cap\mathbb Z^n)$. All projection terms are monotone and $|A|<|K|$ if $A\subsetneq K$. Hence equality requires $A=K$ and $\Phi_n(K)=V_{n-1}(K)$. Every facet normal must then give equality in the expectation estimate in Section 3, so $(\varepsilon\cdot\nu_F)^2$ is constant over all signs. Multiplying by $\varepsilon_i\varepsilon_j$ for $i\ne j$ and averaging yields $2(\nu_F)_i(\nu_F)_j=0$. Thus every facet is coordinate-parallel, and a full-dimensional bounded intersection of such facet halfspaces is a box. Conversely an integer box with side lengths $N_i$ gives equality by expanding $\prod_i(1+N_i)$.

## Reproducibility

No numerical calculation or case search enters this proof. The induction starts with the interval bound, including points and empty sections.
