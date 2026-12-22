# Large simplex faces of nonsimple polytopes with small facet excess

17 December 2026. Research note. Let a \(d\)-polytope mean a bounded, full-dimensional convex polytope. Its facet excess is \(k=f-d\), where \(f\) is the number of its facets; \(k\ge1\).

**Theorem.** Every \(d\)-polytope of facet excess \(k\) has a simplex face of dimension at least
\[
\left\lceil \frac{d}{a_k}\right\rceil,\qquad
 a_1=1,\qquad a_k=2\cdot3^{(k-2)/2}\quad(k\ge2). \tag{1}
\]
No simplicity or rationality hypothesis is needed. In particular, for any \(\varepsilon>0\), if \(k\le(2/\log 3-\varepsilon)\log d\), the dimension guaranteed in (1) tends to infinity with \(d\). Here simplex faces include the whole polytope when it is itself a simplex. When there is even one simple vertex, a separate stronger bound is \(\lceil d/k\rceil\), with equality in the guarantee for balanced products of \(k\) simplices when \(k\le d\). No optimality is claimed for (1).

## 1. The ray-selection lemma and a reduced-excess vertex figure

Apply the slack embedding for the irredundant inequalities of \(P\). In slack coordinates it is affine-isomorphic to
\[
Q=\{x\in\mathbb R^f:x\ge0,\; Ax=b\},
\]
where \(A\) has rank \(k\). There is a feasible strictly positive \(x\), the image of an interior point. The slack description comes from an injective affine map: otherwise the original normals have a common nonzero null direction, contradicting boundedness. Its \(d\)-dimensional affine image is the displayed affine space. When \(k=1\), boundedness and the strictly positive point force the one equation to have all coefficients of the same nonzero sign (otherwise a nonzero vector \(x\ge0\) is in the recession kernel), so the single-equation model is a simplex.

At a vertex \(v\) of \(Q\), let \(B=\{i:v_i>0\}\), \(r=|B|\), \(D=[f]\setminus B\). The columns of \(A_B\) are independent, since a dependence would allow two opposite small perturbations preserving feasibility. Conversely a feasible solution with independent support is a vertex: in any midpoint decomposition its zeros force the same zeros on both points, and independence makes them equal. Let \(\bar A_D\) denote the columns of \(A_D\) projected to the quotient of \(\mathbb R^k\) by \(\operatorname{im}A_B\). In the \(D\) variables the tangent cone of \(Q\) at \(v\) is linearly identified with
\[
C=\{u\in\mathbb R^D:u\ge0,\;\bar A_Du=0\};
\]
the \(B\)-coordinate changes \(L(u)\) are the unique solution of \(A_B L(u)=-A_Du\). The quotient map has rank \(k-r\) on these columns. The strictly positive feasible point projects to a strictly positive \(u\in C\), so the cone has dimension \((f-r)-(k-r)=d\). Its positive section \(W=C\cap\{\sum u_j=1\}\) is a compact \((d-1)\)-polytope, with at most \(f-r\) facets since these come from the nonnegative coordinates. Thus its facet excess, for \(d\ge2\), is at most \(k-r+1\).

If \(W\) has a simplex face of dimension \(t\), the cone over it is a simplicial face of \(C\) with \(t+1\) independent rays \(g_j\). (Exposing a face of \(W\) gives a homogeneous supporting functional on \(C\) by subtracting a multiple of \(\sum u_j\).) Let \(u=\sum_j \eta_jg_j\) on this cone, \(\eta_j\ge0\). Exact feasible points in \(Q\) with these \(D\) coordinates have \(B\) coordinates \(v_B+L(u)\), so their only additional restrictions are
\[
\sum_j a_{ij}\eta_j\le1 \quad(i\in B),\qquad
a_{ij}=-L_i(g_j)/v_i.
\]
For each ray \(j\), its largest coefficient \(a_{ij}\) is positive; otherwise the full ray is feasible in bounded \(Q\). Assign it to a maximizing \(i\), breaking ties arbitrarily. At least \(\lceil(t+1)/r\rceil\) rays share one maximizing index, and on the subcone spanned by those rays that single row dominates each other row coefficient by coefficient. The retained feasible region is exactly a simplex of that dimension.

It is a face, not merely a section. A face of a simplicial cone is given by retaining any specified subset of its rays; a face of a face is a face of \(C\). Every face of \(C\), in its defining linear space, sets some of its nonnegative defining coordinates to zero (use the tight inequalities at any relative interior point). Thus retaining our cone face sets precisely some \(D\) coordinates of \(Q\) to zero, a genuine face of \(Q\). This proves the ray-selection bound. If \(v\) is simple then \(r=k\), \(C=\mathbb R^D_+\), and \(W\) is a \((d-1)\)-simplex. The stronger \(\lceil d/k\rceil\) assertion follows. In a Cartesian product of positive-dimensional simplices a simplex face cannot have positive-dimensional factors in two blocks, since the product would have more vertices than dimension plus one. Products with balanced dimensions summing to \(d\) have exactly \(d+k\) facets and largest simplex-face dimension \(\lceil d/k\rceil\).

## 2. When every vertex uses at most two positive slacks

The rank-one case is already settled, so suppose \(k\ge2\). One can normalize the slack slice to
\[
\sum_j x_j=1,\qquad \sum_j x_j p_j=0,\qquad p_j\in\mathbb R^{k-1}. \tag{2}
\]
Here is a direct justification. For an original irredundant facet matrix \(T\), its normals positively span by boundedness. For each row express its negative as a nonnegative combination of rows and add the resulting relations to get a strictly positive vector in \(\ker T^\top\). The corresponding positive combination of slacks is a strictly positive constant. Scaling the slacks makes the equation \(\sum x_j=1\), and subtracting multiples of it from the remaining equations gives the other equations in (2). The \(p_j\) span dimension \(k-1\) by rank.

If every vertex has support at most two, every nonzero \(p_j\) must have an antiparallel companion among the \(p_i\): otherwise coordinate \(j\) cannot be positive at any vertex, contradicting strict positivity at an interior point, which is a convex combination of vertices. The distinct unoriented lines of the nonzero \(p_j\) are linearly independent. Otherwise take a minimal linear dependence among representatives of these lines, of length at least three, and replace representatives by appropriate signed multiples present among the columns, to make the dependence strictly positive. The chosen \(p_j\) have precisely that one linear relation up to scale and it has nonzero sum of coefficients; hence the augmented columns \((1,p_j)\) are independent. Normalizing the positive coefficients to sum one yields a vertex of (2) using at least three points, a contradiction. Consequently there are exactly \(k-1\) such lines.

Keep all the coordinates with \(p_j=0\). On every unoriented line keep all coordinates on its more populous ray and one on the opposite ray, and set all other coordinates to zero. The \(p_j\)-equation resolves separately on every line, since the line directions are independent. The one opposing coordinate on each line is uniquely a positive linear combination of the retained majority-ray coordinates, with no further inequalities. The remaining nonnegative variables obey a single positive weighted sum equal to one, and hence give a simplex coordinate face. If \(m_0\) is the number of zero columns and \(m_\ell^\pm\) are the ray multiplicities, its dimension is
\[
m_0+\sum_\ell\max(m_\ell^+,m_\ell^-)-1\ \ge\ \left\lceil\frac{f}{2}\right\rceil-1
\ \ge\ \left\lceil\frac d2\right\rceil .
\]
This special case also includes every facet-excess-two polytope.

## 3. Induction and scope

We prove (1) by induction in the facet excess \(k\), for all dimensions simultaneously. Dimension one is a segment and \(k=1\) is the simplex case above. For \(k\ge2\), if all vertices have support at most two, Section 2 suffices since \(a_k\ge2\).

For a vertex with support \(r\ge3\) we have \(k'=f(W)-(d-1)\le k-r+1<k\). By induction its simplex has dimension \(t\ge\lceil (d-1)/a_{k'}\rceil\), and the ray-selection bound found in Section 1 gives a simplex in \(P\) of dimension at least
\[
\left\lceil \frac{1+\lceil(d-1)/a_{k'}\rceil}{r}\right\rceil.
\]
Here \(a_{k'}\ge1\) and \(1+\lceil(d-1)/a_{k'}\rceil\ge d/a_{k'}\). Also \(r\le3^{(r-1)/2}\) for every integer \(r\ge3\). If \(k'\ge2\), \(r a_{k'}\le a_k\) since \(k-k'\ge r-1\). If \(k'=1\), \(r\le k\le2\cdot3^{(k-2)/2}=a_k\). Thus the last displayed bound is at least \(\lceil d/a_k\rceil\). This completes the induction.

[Kalai’s cube–simplex conjecture (1990; author's statement and scope)](https://gilkalai.wordpress.com/2026/09/11/jesus-a-de-loera-ethan-x-fang-shengtao-guo-junwei-lu-and-hailun-zheng-proved-the-simplex-cube-conjecture-for-simple-polytopes/) asks for simplex or cube faces of any fixed dimension in sufficiently high dimension. [De Loera–Fang–Guo–Lu–Zheng, Theorem A](https://arxiv.org/html/2609.00397v1) treats all simple polytopes, with no restriction on their facet excess, and their Theorem C gives a 3-face with at most 13 facets in all sufficiently high-dimensional polytopes, not a required simplex or cube. [Kalai, *Some aspects of the combinatorial theory of convex polytopes*, Lemma 2.3](https://math.huji.ac.il/~kalai/aspects.pdf) guarantees a large simplex face under a bound on **vertices**, not facets; dualizing his result produces a simplex **face figure**, not a simplex face of the original polytope. [Blind–Blind 1990](https://doi.org/10.1007/BF02811879) already force a triangular face when the number of facets is below \(2d\), a stronger facet range for triangles only; [McMullen–Shephard’s \(d+2\)-facet classification, as restated in Lemma 2.1 here](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/944AEBD9464F9ABDF16D27F528746829/S0008414X26102284a.pdf) also handles the first excess-two example. The general facet-excess estimate is a restricted nonsimple-case theorem, not a claim about unrestricted facet counts or a classification of extremizers.
