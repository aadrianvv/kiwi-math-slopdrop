# A simplex's uniform distribution is determined by its halfspace depth

Research draft, December 18, 2026.

**Theorem.** In every dimension \(d\ge1\), if a Borel probability measure \(Q\) on \(\mathbb R^d\) has at every point the same halfspace depth as the uniform probability \(P\) on a full-dimensional simplex \(T\), then \(Q=P\). No assumption on atoms, absolute continuity, symmetry or moments of \(Q\) is needed.

**Exact question and scope.** This answers the simplex clause of [Nagy–Schütt–Werner, *Data depth and floating body*, arXiv:1809.10925, §8 Problem 12, p.43](https://arxiv.org/pdf/1809.10925#page=43), and the planar triangle case in [Nagy, GeMS Problem 1 (2019), p.2](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems.pdf#page=2). The authors' general depth characterization question was answered negatively for general distributions by [Nagy, arXiv:1810.09207](https://arxiv.org/abs/1810.09207); the present result does not answer the finite-expectation or general characterization clauses. Prior partial reconstruction [Laketa–Nagy, arXiv:2208.03959](https://arxiv.org/abs/2208.03959) builds on halfspace-minimizer geometry to recover features of a general measure. The distinctive point here is the full set of projection tails in an open neighborhood of every facet direction of a simplex, combined with an elementary local support argument. No exact overlap was located by searches targeted at the simplex clause, triangle clause, and those authors' follow-ups. This is consistent with the companion counterexample for uniform bodies when all sufficiently shallow depth levels are withheld.

## 1. An open family of uniquely minimizing simplex caps

Use the standard barycentric affine chart
\[
T=\{x_i\ge0,\ i=1,\dots,d,\ \sum_i x_i\le1\},\quad v_0=0,\quad v_i=e_i,\quad
x_0=1-\sum_{i=1}^d x_i.
\]
Put \(c=d/(d+1)\). For \(A=(A_1,\ldots,A_d)>0\) and an offset \(0<r<c\min_i A_i\), write \(s_i=r/A_i\), and let
\[
H_r=\{A\cdot x\le r\},\qquad
p_r=(s_1/d,\ldots,s_d/d),\qquad \delta_r=P(H_r)=\prod_i s_i.
\]
The cap is the simplex with vertices \(0,s_1e_1,\ldots,s_de_d\); \(p_r\) is the centroid of its slicing facet. The larger simplex
\[
T^*=\operatorname{conv}(0,c^{-1}s_1e_1,\ldots,c^{-1}s_de_d)
\]
lies in \(T\), has centroid \(p_r\), and has relative volume \(c^{-d}\delta_r\). By [Grünbaum's centroid inequality](https://msp.org/pjm/1960/10-4/pjm-v10-n4-p18-s.pdf#page=4), any halfspace through \(p_r\) cuts at least \(c^d\operatorname{vol}(T^*)\) from \(T^*\), hence has \(P\)-mass at least \(\delta_r\). Thus \(H_r\) minimizes depth at \(p_r\).

Moreover \(H_r\) is the unique such minimizer. If the open halfspace contains any vertex \(e_i\), it gains a positive \(d\)-volume beyond \(T^*\), since \(c^{-1}s_i<1\) implies \(e_i\notin T^*\), and the ambient simplex has positive volume in any relative neighborhood of \(e_i\). Such a cut is strictly more expensive. Otherwise some vertex must lie in the open halfspace because \(p_r\) is in the interior of \(T\), so this vertex is \(0\). The halfspace then cuts out a simplex from \(0\) with intercepts in \((0,1]\), including the case of an edge endpoint on its boundary. Write its equation as \(B\cdot x\le B\cdot p_r\) with all \(B_i>0\). The volume fraction is
\[
\frac{(B\cdot p_r)^d}{\prod_i B_i}
=\frac{(\sum_i B_i s_i/d)^d}{\prod_i B_i}
\ge\prod_i s_i
\]
by arithmetic–geometric mean, with equality only when the \(B_i s_i\) agree, i.e. \(B\) is proportional to \(A\). This uniqueness proof needs only the inequality, not its equality classification.

## 2. Reading the corresponding tail probabilities from the depth

For a Borel probability \(\mu\), define
\[
D_\mu(p)=\inf_{\|u\|=1}\mu\{x:u\cdot(x-p)\ge0\}.
\]
For uniform \(P\) on \(T\), the cap masses are jointly continuous in \((u,p)\) since hyperplanes are null. The central region \(M_\delta=\{D_P\ge\delta\}\) is the intersection of retained halfspaces
\(\{x:u\cdot x\le b(u,\delta)\}\), where \(b\) is the unique offset of the cut with outer mass \(\delta\). For fixed \(0<\delta<1\), \(b\) is continuous in \(u\): use compactness, continuity of cap masses, and uniqueness of the offset, as the volume tail is strictly decreasing between the two supporting extreme values.

For \(\delta=\delta_r<c^d\), the region \(M_\delta\) has interior: the centroid of \(T\) has \(D_P\ge c^d\) by Grünbaum, and \(D_P\) is continuous. At \(p_r\) precisely one retained halfspace is tight by §1. It follows that the opposite halfspace direction to that of the retained set, namely the outward normal of \(M_\delta\), is uniquely determined by \(H_r\). Here is a direct normal-cone argument: if the active constraint is \(u_0\cdot x\le b(u_0,\delta)\), every vector \(v\) with \(u_0\cdot v<0\) moves \(p_r\) into \(M_\delta\) for sufficiently small positive steps. Near \(u_0\) all constraints move inward by continuity, while away from \(u_0\) there is uniformly positive slack by compactness. Every supporting normal at \(p_r\) must therefore be a nonnegative multiple of \(u_0\). Also any point interior to \(M_\delta\) has \(D_P>\delta\): no constraint may be tight at an interior point, and cap masses are continuous on the compact sphere.

Suppose \(D_Q=D_P\). Take a minimizing sequence of oriented closed halfspaces for \(D_Q(p_r)\), all with boundary through \(p_r\). Pass to a convergent subsequence of unit normals. By Fatou's lemma the resulting limiting *open* halfspace \(H^\circ\) has \(Q\)-mass at most \(\delta_r\): each point strictly inside it is eventually in all the sequence's halfspaces. Its bounding plane must support \(M_{\delta_r}\) with the open side outward. Otherwise the open side contains an interior point \(q\) of \(M_{\delta_r}\) (move any strict point in the region slightly toward its interior). The parallel closed outward halfspace through \(q\) is contained in \(H^\circ\), yielding \(D_Q(q)\le\delta_r\), contradicting \(D_P(q)>\delta_r\). Thus the unique normal proves \(H^\circ=H_r^\circ\), and by definition of \(D_Q(p_r)\) we have
\[
Q\{A\cdot x<r\}\ \le\ \delta_r\ \le\ Q\{A\cdot x\le r\}.
\tag{1}
\]
This allows arbitrary mass on hyperplanes before the argument. For fixed \(A\), vary \(r'\downarrow r\) in the same open offset interval. Then \(Q\{A\cdot x\le r\}\le Q\{A\cdot x<r'\}\le\delta_{r'}\to\delta_r\). Consequently
\[
Q\{A\cdot x\le r\}=P\{A\cdot x\le r\}
\quad\text{for every }A>0,\quad 0<r<c\min_i A_i.
\tag{2}
\]

The depth also forces \(\operatorname{supp}Q\subset T\). For any probability measure, every point in the interior of the closed convex hull of its support has positive depth. For each orientation, the open halfspace through such a point contains a small ball of positive measure (it contains a support point), and the same ball remains in the halfspace for all orientations in a neighborhood. A finite cover gives a uniform positive bound. Conversely points outside that closed convex hull have zero depth by strict separation. Since the interior of \(T\) has positive \(P\)-depth, the closed convex hull of the support of \(Q\) contains \(T\). A support point outside \(T\) would then give interior points of the larger convex hull outside \(T\), with positive \(Q\)-depth and zero \(P\)-depth. This proves the asserted support containment, without assuming boundedness of \(Q\) a priori.

## 3. Open sets of equal tails locate the signed measure

Let \(\sigma=Q-P\), now compactly supported in \(T\). Use coordinates \(t=\sum_{i=1}^d x_i\) and \(y=(x_1,\dots,x_{d-1})\) (for \(d=1\), just \(t=x_1\)). Fix any \(0<r_0<c\). By (2), for all \(s\in\mathbb R^{d-1}\) sufficiently close to \(0\) the pushforward of \(\sigma\) under \(t+s\cdot y\) is zero on \((-\infty,r_0)\). Indeed the coefficients are \(A_i=1+s_i\) for \(i<d\) and \(A_d=1\); the cap equalities hold over all \(0<r<r_0\), with no negative mass due to the support and no atom at \(0\) by continuity from above as \(r\downarrow0\).

Take any test function \(\varphi\in C_c^\infty((-\infty,r_0))\). Differentiating \(\int\varphi(t+s\cdot y)\,d\sigma=0\) in \(s\) at \(0\), justified by compact support, gives
\[
\int y^\beta\varphi^{(|\beta|)}(t)\,d\sigma=0
\]
for every multiindex \(\beta\). The \(t\)-pushforward of the weighted finite measure \(y^\beta\sigma\) therefore has its \(|\beta|\)-th distribution derivative zero on the half-line \((-\infty,r_0)\). When \(|\beta|>0\) it must agree there with a polynomial distribution of degree at most \(|\beta|-1\) (iterate the elementary fact that a distribution with zero derivative on an interval is constant). That polynomial vanishes on the negative half-line since our measure is supported at \(t\ge0\), so the weighted pushforward is zero on \((-\infty,r_0)\). When \(\beta=0\) this follows directly from the zero pushforward.

It follows that \(\sigma\) itself vanishes on \(\{t<r_0\}\): for each smooth compact cutoff \(\varphi(t)\) supported in this range, the finite measure \(\varphi(t)\sigma\) integrates all coordinate monomials \(t^\ell y^\beta\) to zero by the weighted pushforward result. Polynomial density on its compact support implies \(\varphi(t)\sigma=0\), and cutoffs exhaust the open halfspace. This localized Radon argument uses only ordinary moment differentiation and no regularity of \(Q\).

Taking \(r_0\uparrow c\) shows that \(\sigma\) is supported where \(t\ge c\), or \(x_0\le1/(d+1)\). Repeat the argument after permuting barycentric coordinates to obtain the same upper bound for all \(x_i\), \(i=0,\dots,d\). Their sum is one, so the intersection is the singleton centroid. The compact signed measure \(\sigma\) has total mass zero and is supported on that singleton, hence vanishes.
