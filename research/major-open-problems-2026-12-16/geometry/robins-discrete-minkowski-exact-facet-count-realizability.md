# An exact finite criterion for Robins's lattice-facet Minkowski problem

**Theorem.** Fix a list \(U=(u_1,\ldots,u_m)\) of distinct primitive outward-normal rays, \(u_i\in\mathbb Z^d\setminus\{0\}\). There are effectively computable positive integers \(Q_U,C_U\) such that, if a bounded full-dimensional real polytope has exactly the prescribed facet normals and counts \(\alpha_i\ge0\) of lattice points on its closed facets, then some realization, not necessarily a translate of the original one, is
\[
 P(g/q)=\{x:u_i\cdot x\le g_i/q\ (1\le i\le m)\},\qquad
 1\le q\le Q_U,\quad g\in\mathbb Z^m,\quad
 \|g\|_\infty\le C_U(1+\max_i\alpha_i).
 \tag{1}
\]
The bounds have bit lengths polynomial in the bit length of the normal list, even when \(d\) varies. In particular (1), together with checking genuineness of the facets and their counts, is a finite necessary-and-sufficient criterion, including **zero-count facets**. For fixed dimension, the binary input realizability problem is in NP. The linear dependence in (1) is in general necessary even for fixed \(U\).

This treats [Sinai Robins, Problem 13 of the August 2007 AIM workshop list, PDF p. 4](https://aimath.org/WWN/fourierconvex/fourierconvex.pdf#page=4), which asks for a polytope with given facet normals and given numbers of integer points on its facets, and whether extra conditions are needed. We use the specified list as the entire normal list; if directions are unoriented, one can try their finitely many orientations. We also give explicit balanced but impossible positive counts below. The setting allows rational or irrational support numbers in the initial question, and does not assume lattice vertices. Targeted searches did not locate the quantitative finite reduction. Bare decidability alone could instead be obtained by expanding all \(\alpha_i\) point variables in mixed real-integer linear arithmetic; that does not supply the support bound or polynomial-bit certificate. The cited [classical Minkowski existence theorem](https://repositorio.usp.br/directbitstream/2918778d-cdad-4a0a-baf8-3a350e24b69b/3124749.pdf#page=241) concerns Euclidean facet volumes, which differ from these lattice counts.

## 1. Uniform grid and preserving the normal fan

If the normals do not positively span \(\mathbb R^d\), reject immediately: there is a nonzero common recession direction. Zero normals or negative counts cannot occur. Normalize each distinct outward ray to its primitive integer vector. Write \(P(h)=\{x:Ux\le h\}\). For each \(d\)-element independent row set \(J\), let \(v_J(h)=U_J^{-1}h_J\). The signs of the finitely many rational linear forms \(u_i\cdot v_J(h)-h_i\) determine the set of feasible basic vertices and all their active inequalities. Clear each form's denominator by a positive integer and denote the resulting integral form by \(L_{Ji}\). This includes zero forms, whose sign is just zero.

At any realized \(h\), a support vector of the same sign profile is again full-dimensional with exactly the specified genuine facets. For full dimension, choose one original vertex, an interior point, and the direction from the vertex to that interior point. This direction strictly decreases all constraints active at the vertex. It does so from the corresponding vertex for the new support numbers as well; taking a sufficiently small step also preserves all originally strict inequalities. For genuineness of facet \(i\), choose an original vertex on it and a direction from that vertex to a point of the relative interior of the facet. It is tangent to \(i\) and strictly decreases every other active inequality. The same small-step argument gives equality at \(i\) and strict inequality at each other facet for the new numbers. Distinct outward rays and full dimension ensure such a relative-interior point is strict for the other inequalities. These arguments apply also to nonsimple vertices, since the *entire* active set of each feasible basic vertex is recorded.

For integer \(x\), all tests \(u_i\cdot x\le h_i\), and all equalities \(u_i\cdot x=h_i\), depend only on \(\lfloor h_i\rfloor\) and the flag that \(h_i\) is integer. Preserve these flags and integer parts, together with the sign profile, by linear equalities and strict inequalities in \(h\). Add an auxiliary \(\delta\in[0,1]\) as common slack to all strict inequalities, retain the exact equalities, and maximize \(\delta\). This is a feasible compact rational LP because \(h_i\) is constrained to its original length-one cell, and its maximum is positive. Take a vertex maximizing it. By Cramer's rule, all \(h_i\) there have one common positive denominator \(q\) bounded by a basis determinant of the fixed integer constraint matrices, independently of the integer parts. If \(H=\max(2,\max_{ij}|u_{ij}|)\), the cleared coefficients of the \(L_{Ji}\) are at most \(K_0=(d+1)!(H+1)^{d+1}\), by the cofactor formula; all added coefficients are at most one. For example take
\[
 Q_U=(m+1)!\,K_0^{m+1}.
\]
Thus a realization has \(h=g/q\), preserving its facet counts and sign profile. Translate by a lattice vector to put some point of the resulting polytope in \([0,1)^d\), so \(g_i\ge -q dH\) for every \(i\). Such translation preserves the denominator and all sign data.

## 2. A lattice ray decomposition with Minkowski addition

Fix the realized \(q\) and sign profile. The closed rational polyhedron \(\mathcal K\) in \(g\)-space is specified by \(g_i\ge -q dH\) and the sign profile, translated to \(L_{Ji}(g)=0\), \(L_{Ji}(g)\ge1\), or \(L_{Ji}(g)\le-1\). These inequalities are equivalent to the corresponding strict signs at every integral \(g\). Every real point of \(\mathcal K\) also has the same signs, so §1 keeps all facets genuine throughout \(\mathcal K\). It is pointed because its coordinates are bounded below. Write it as the convex hull of its finite vertex set plus its finite extreme-ray cone.

We use the following elementary version of lattice ray decomposition. A point of a pointed rational polyhedron is a convex combination of vertices plus a nonnegative combination of at most the ambient dimension many extreme rays (conic Carathéodory). Multiply each ray vector by any sufficient positive integer to make it an integer vector with any further specified divisibilities. For an integer point, subtract the floors of the ray coefficients times these chosen vectors. The remaining point is still integer and in the polyhedron, in a fixed bounded set: it is a convex combination of vertices plus a combination of at most the ambient dimension many rays with coefficients in \([0,1)\). For rational polyhedra in \(s\) coordinates with integer coefficients and right sides bounded by \(K\), Cramer's rule bounds the sup norms of their vertices and of some primitive integer extreme-ray vectors by \(s!K^s\). Indeed at a vertex choose \(s\) independent active constraints, and for a ray choose \(s-1\) independent homogeneous active constraints and use cofactors. This also applies to lower-dimensional pointed polyhedra.

Any ray direction \(b\in\operatorname{rec}(\mathcal K)\) gives a nonempty bounded polytope \(P(b/q)\), possibly lower dimensional. To see the needed addition law, let \(\xi\) be any direction and choose a feasible basic vertex \(v_J(g/q)\) maximizing \(\xi\) for one \(g\in\mathcal K\). Its normal cone is generated by its active \(u_i\), which are the same at that basic vertex for every \(g'\in\mathcal K\). Taking the slope in \(v_J((g'+tb)/q)\) as \(t\to\infty\) shows that \(v_J(b/q)\) is feasible and satisfies all those active equalities. Consequently it maximizes \(\xi\) for \(P(b/q)\) as well. The identical argument for all \(\xi\) proves
\[
 P((g'+tb)/q)=P(g'/q)+tP(b/q),\qquad
 F_i((g'+tb)/q)=F_i(g'/q)+tF_i(b/q),
 \quad t\ge0, \tag{2}
\]
where \(F_i\) denotes the exposed face with outer normal \(u_i\). For \(P(b/q)\), this face is nonempty and its support number is \(b_i/q\): use a feasible basic vertex on facet \(i\) at some \(g'\in\mathcal K\) and its active equality for \(b\). Thus (2) also follows directly by taking exposed faces in the support-function sum.

On each \(F_i(b/q)\), select two distinct vertices if it is positive-dimensional, otherwise select its one vertex. The denominators of these at most \(2m\) vertices divide numbers \(q|\det U_J|\): even in lower dimension a vertex of a bounded polytope has \(d\) linearly independent active normals from its defining system. Scale the chosen integer ray vector \(b\) by the product of those denominators. Each ray face now contains an integer point, or at least two when nontrivial. Only these selected points must be made integral, not all the vertices of each ray polytope. The multiplier is at most \((q d!H^d)^{2m}\).

We obtain from the lattice ray decomposition
\[
 g=g_0+\sum_{j=1}^r t_j b_j=g_0+B t,\qquad
 0\le r\le m,\quad t\in\mathbb Z_{\ge0}^r,\quad
 g_0\in\mathcal K\cap\mathbb Z^m
 \tag{3}
\]
with \(g_0\) uniformly bounded, and with each used ray satisfying the integral-point condition. Every \(g_0+B t'\) for \(t'\ge0\) stays in \(\mathcal K\). Adding any of the chosen rays in integer multiples cannot decrease any facet count: the Minkowski sum injects the old lattice points by adding a fixed integer vertex of that ray face. If the ray face contains two distinct integer points and the old facet count is positive, it increases by at least one per unit addition: the two integer translates of a finite nonempty point set have a union strictly larger than the original. If the ray face is a singleton, its integral translate preserves the count exactly.

## 3. Bounded baseline and preservation of zero counts

For any facet \(i\) with prescribed \(\alpha_i>0\), consider the auxiliary rational polyhedron in \((s,z)\) coordinates
\[
 \mathcal K_i=\left\{(s,z):
 s\in\mathbb R_{\ge0}^r,\quad q\,U z\le g_0+B s,\quad
 q\,u_i\cdot z=(g_0+B s)_i\right\}.
 \tag{4}
\]
It contains an integer point \((t,z)\) because the original realized facet has a lattice point. It is pointed: a lineality direction has zero \(s\)-coordinates by nonnegativity, and then zero \(z\)-coordinates because the normals span \(\mathbb R^d\). Apply the same lattice ray decomposition to this integer point, with integral generators of the auxiliary rays. Their \(s\)-coordinates are nonnegative, so the resulting bounded integer remainder \((s^{(i)},z^{(i)})\) satisfies \(0\le s^{(i)}\le t\) coordinatewise. Its existence gives a nonempty lattice-point set on facet \(i\) at \(g_0+B s^{(i)}\). This is an effective small baseline argument, not an assertion that the first lattice point appears promptly along any single ray.

Let \(s_0\) be the componentwise maximum of these \(s^{(i)}\) over positive-count facets; if there are none let \(s_0=0\). Then \(0\le s_0\le t\), it is uniformly bounded, and all positive-count facets already have a lattice point at \(g_0+B s_0\), by the monotonicity derived from (2). Call a ray active if its face is positive-dimensional for at least one positive-count facet. The original \(t_j\) on every active ray satisfies
\[
 t_j-(s_0)_j\le \alpha_i-1
\]
for any such facet \(i\), since increasing that coordinate alone from \(s_0\) supplies one additional point per step and the final vector \(t\) dominates the result. For every other ray reset \(t_j\) to \((s_0)_j\). Positive counts do not change: each deleted ray face there is a singleton integral translate, so compare smaller and larger polytopes via (2). Zero counts cannot increase on deletion, by the injection from the smaller exposed face into the larger one. All the specified exposed faces remain genuine facets because the new support vector is still in \(\mathcal K\), not merely because counts were preserved. This proves (1).

For explicit effective bounds use \(K=\max(K_0,Q_U dH,2)\). The vertices and primitive rays in §2 are bounded by \(m!K^m\) in sup norm. Each ray after scaling is bounded by \(R=m!K^m(Q_U d!H^d)^{2m}\), and \(\|g_0\|_\infty\) by \(G=m!K^m+mR\). In (4) the coefficients and right sides are bounded by \(K'=\max(Q_U H,R,G,2)\). Each auxiliary remainder is bounded by
\[
 T_0=(1+m+d)(m+d)!(K')^{m+d}
\]
in sup norm, by the same Cramer and conic Carathéodory bounds. One can thus take \(C_U=1+G+mR(1+T_0)\), an integer with polynomial bit length as stated. To decide realizability, enumerate (1) and keep exactly those vectors passing the rational facet tests and exact lattice counts. For a finite brute-force count, each bounded candidate polytope has all vertices among its basic intersections, which give a computable bounding box. For the NP claim in fixed \(d\), instead guess the polynomial-bit \(q,g\), check dimension and genuineness by rational linear feasibility (or enumerate the basic intersections), and use [Barvinok's 1994 fixed-dimensional counting theorem](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Barvinok/barvinokpolytime.pdf) on each rational facet polytope. In variable dimension we only claim the polynomial-bit geometric witness and finite algorithm, not polynomial-time verification of exact counts.

## 4. Balanced obstructions and order of the bound

For normals \(-e_1,\ldots,-e_d,(1,\ldots,1)\), require all counts to equal a positive \(a\). Positivity forces all supporting values to be integers. Subtract the integral lower corner; the simplex becomes \(x_j\ge0,\ \sum_j x_j\le N\) with \(N\ge1\) integral. Every facet count is exactly \(\binom{N+d-1}{d-1}\), including the top facet by the stars-and-bars count of equality compositions. Thus for \(d\ge3\) the uniformly balanced count \(a=2\) is impossible, as are infinitely many arbitrarily large balanced \(a\). The balance is even the natural continuous normalized-volume balance \(\sum_i a u_i=0\), and the list is a genuine bounded full-dimensional normal fan.

Finally axis-parallel boxes of integer side lengths \(L,1,\ldots,1\), \(d\ge2\), have positive facet counts \(2^{d-1}\) on the two end facets and \((L+1)2^{d-2}\) on the others. In any realization with this list and positive counts, all supporting coordinate planes are integral, and the facet-count ratios force exactly these side lengths. Thus some opposite support values have sum \(L\) after any translation, and \(\|g\|_\infty\ge L/2\) in any common-denominator realization, confirming the claimed sharp order.
