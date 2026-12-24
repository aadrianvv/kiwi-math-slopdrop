# The fifth Busemann–Petty problem with many orthogonal blocks

Research draft. Proposed proof, pending independent review.

## 1. Statement and scope

For an origin-symmetric convex body \(K\subset\mathbb R^n\) consider the condition
\[
             h_K(p)\operatorname{vol}_{n-1}(K\cap p^\perp)
                              =C\qquad (p\in S^{n-1}).            \tag{1}
\]
Here \(h_K\) is the support function. This is [Busemann–Petty Problem 5 (1956)](https://doi.org/10.7146/math.scand.a-10457), in the formulation of [Alfonseca, Nazarov, Ryabogin and Yaskin, pp. 1–3](https://arxiv.org/pdf/2101.08384), who solve the problem near ellipsoids without a block assumption.

**Theorem.** Let \(n\ge3\). Suppose that in some linear coordinates \(K\) is invariant under the block action
\[
     \prod_{\ell=1}^q O(d_\ell)
             \quad\text{on}\quad \bigoplus_{\ell=1}^q\mathbb R^{d_\ell},
             \qquad \sum d_\ell=n,
\]
where at most two block dimensions are less than three. If (1) holds, then \(K\) is an ellipsoid.

The result includes \(O(1)\times O(1)\times O(n-2)\) for \(n\ge5\), but not general unconditional bodies or arbitrary bodies. No smoothness or proximity assumption is imposed. The converse for ellipsoids is immediate by linear equivariance: the product in (1) equals \(n\) times the maximum cone volume with the prescribed central section as base and apex in \(K\).

We may assume the indicated coordinates directly. The case \(q=1\) is clear, and \(q=2\) is the [two-block theorem](PROOF.md). Suppose \(q\ge3\), so \(n\ge5\). Choose a pair \(i\ne j\) containing every block of dimension less than three, adding arbitrary indices to complete the pair if necessary. We will prove that after a rescaling these two blocks merge into one orthogonal block. The result then follows by induction, since the remaining blocks have dimension at least three.

The key is to replace a signed longitudinal covariance by a positive integral on a codimension-three section in four extra dimensions. After this replacement a maximum of a derivative ratio propagates in both directions between nearby configurations of block radii.

## 2. Removing regularity assumptions

Write
\[
 F(x)=\|x\|_K^2=U(r_1^2,\ldots,r_q^2),\qquad r_\ell=|x_\ell|
\]
in block notation. The convex function \(F\) is locally Lipschitz, bounded above and below by positive multiples of \(|x|^2\), and, wherever differentiable, \(|\nabla F(x)|\le C_K |x|\). Let \(S_0\) denote the span of the singleton blocks (dimension at most two).

First \(h=h_K\) is differentiable at every nonzero normal outside \(S_0\). Indeed for unit \(p\) the integral
\[
                   Z(p)=\int_{p^\perp} e^{-F(y)}\,dy
\]
is a fixed multiple of the section volume by layer integration, and \(h(p)\) is proportional to \(1/Z(p)\). If \(p\notin S_0\), its hyperplane samples almost every point in the differentiability sense: the image of its volume measure under block lengths is absolutely continuous on the positive orthant, and the coordinate boundary has measure zero. To see this, eliminate one longitudinal coordinate in a block of size at least two in which \(p\) is nonzero. The other blocks are unrestricted, and in the eliminated block there is still at least one free perpendicular coordinate, giving an absolutely continuous length variable conditionally on the other blocks. The norm profile as a function of positive lengths is differentiable almost everywhere, and at such a tuple so is \(F\). Differentiation of the integral by rotating the hyperplane is therefore valid, with difference quotients bounded by \(C_K |y|^2 e^{-c_K|y|^2}\). This proves the assertion, in particular that every support face with normal outside \(S_0\) is a point.

Next \(h\) is strictly convex along segments between independent vectors. Here are details of the strictness step in the section argument. In any two-plane \(L\), put
\[
           g(z)=\operatorname{vol}_{n-2}
                       \{w\in L^\perp:z+w\in K\},\quad z\in L .
\]
On the interior of the projection, \(g\) is strictly log-concave. In fact the fibers are convex bodies there. Fix \(w_0\in L^\perp\) outside the projection of \(S_0\), possible since \(n-2\ge3\). The support value of the fiber in direction \(w_0\) is a concave function of \(z\) and is strictly concave: equality between distinct points would, by taking a supergradient at an interior interpolation point, give a segment of maximizers in \(K\) for a normal with \(L^\perp\)-component \(w_0\), impossible. Thus each interpolated fiber strictly contains the corresponding Minkowski interpolation. Brunn–Minkowski and the arithmetic-geometric mean inequality give the claimed strict log-concavity.

For clarity, \(N(v)=(\int_0^\infty g(tv)\,dt)^{-1}\) is strictly convex between independent directions. Normalize \(N(v)=N(w)=1\), and let \(t=t(\lambda),s=s(\lambda)\) be the positive radial quantiles along \(v,w\), so \(t'=1/g(tv),\ s'=1/g(sw)\), \(0<\lambda<1\). These formulas use continuity and positivity inside the projection. Put \(r=2ts/(s+t)\), \(\alpha=r/(2t)\), \(\beta=r/(2s)\), so \(\alpha+\beta=1\). Then
\[
 \begin{split}
 g(r(v+w)/2)&>g(tv)^\alpha g(sw)^\beta,\\
 r'&=\alpha\,\frac{r}{t\,g(tv)}+\beta\,\frac{r}{s\,g(sw)}
     \ \ge\ \frac{(2\alpha)^\alpha(2\beta)^\beta}
                    {g(tv)^\alpha g(sw)^\beta}.
 \end{split}
\]
The numerator is at least one. Integrating shows \(N((v+w)/2)<1\). By (1), \(N\) is already proportional to the support function \(h\) restricted to \(L\) after a quarter-turn: for a unit normal in \(L\) its section volume is twice the indicated radial integral. Hence the strict normalized midpoint inequality precludes any segment on the unit sphere of \(h\).

It follows that \(K\) has a unique normal at each boundary point: two nonparallel support normals at one point would give a segment on the unit sphere of \(h\) after normalization. Thus \(F\) is \(C^1\) off the origin, by the usual supporting-plane criterion for a convex gauge (continuity follows by compactness of subgradients). Rotating the hyperplanes in \(Z\) now shows \(h\) is \(C^1\) at **all** nonzero normals. In particular \(K\) is strictly convex.

For \(r_\ell>0\) write \(D_\ell(r)\) for \(U_\ell(r_1^2,\ldots,r_q^2)\). It is continuous even when other coordinates vanish, interpreted as \(\partial_{r_\ell}F/(2r_\ell)\) in a fixed coordinate profile. It is homogeneous of degree zero, and
\[
          0<D_\ell(r)\le C_K |r|/r_\ell\qquad(r_\ell>0).          \tag{2}
\]
Indeed, holding the other blocks fixed, the strictly convex even profile in that block direction increases with positive derivative for positive radius. The bound comes from the gradient bound. Consequently the unit outer normal \(p(r)\) at the boundary point on the ray of \(r\), in block lengths, is continuous and has exactly the same positive coordinates as \(r\). For positive coordinates \(p_\ell(r)\) is proportional to \(r_\ell D_\ell(r)\), with a common positive factor.

## 3. The positive lift

Fix unit first directions in the blocks. Write a unit normal in these coordinates as \(p=(p_1,\ldots,p_q)\) with \(p_\ell\ge0\), and denote by \(y_\ell\) the first scalar coordinate of the \(\ell\)-th block of an integration point \(y\) (so its block length is \(r_\ell\)). For now take \(p_\ell>0\) for all \(\ell\). The unique support point has first coordinates \(X_\ell\ge0\) and zero perpendicular coordinates by invariance. We have
\[
       -2\int_{p^\perp} y_i y_j D_i(r)e^{-F(y)}\,dy
                    = Z(p)\,p_i X_j/h(p).                       \tag{3}
\]
Indeed for the tangent variation \(e_j-p_j p\) of the unit normal, rotating the hyperplane gives velocity \(-y_jp\) at \(y\in p^\perp\), where \(e_j\) denotes the \(j\)-th first direction. Differentiating \(hZ=\mathrm{const}\), and denoting normalized section averages by \(\mathbb E\), gives
\[
        \mathbb E[y_j\,p\cdot\nabla F(y)]=p_j-X_j/h(p).
\]
Integrating the derivative of \(y_j e^{-F}\) along \(e_i-p_i p\) within \(p^\perp\) then gives
\[
      2\mathbb E[y_i y_j D_i]-p_i\mathbb E[y_j\,p\cdot\nabla F]=-p_i p_j,
\]
which proves (3). The bounds in §2 justify all derivatives and remove the boundary term at infinity.

Now lift the dimensions of \(i,j\) by two each, writing
\[
  d'_\ell=d_\ell+2\mathbf1_{\{\ell=i\text{ or }\ell=j\}} .
\]
Every \(d'_\ell\ge3\). In the lifted space write \(v_\ell=(z_\ell,w_\ell)\in\mathbb R^3\oplus\mathbb R^{d'_\ell-3}\), \(r_\ell=|v_\ell|\). Use Euclidean section measure on the subspace
\[
                       H_p=\{\textstyle\sum_\ell p_\ell z_\ell=0\}.
\]
For every radial weight \(W(r)\) for which both sides are absolutely integrable,
\[
    -\int_{p^\perp}y_i y_j W(r)\,dy
                   =\frac{p_i p_j}{2\pi}\int_{H_p}W(r)\,dv .      \tag{4}
\]
Here the left radii are original and the right radii lifted.

To check this, use \(W=\exp(-\sum t_\ell r_\ell^2)\) with all \(t_\ell>0\), and put \(S=\sum p_\ell^2/t_\ell\). The original Gaussian section mass is
\[
           Z_t=(\pi S)^{-1/2}\prod_\ell(\pi/t_\ell)^{d_\ell/2}.
\]
The conditional covariance of \(y_i,y_j\) there is \(-p_i p_j/(2 t_i t_j S)\), by projecting independent normal coordinates of variances \(1/(2t_\ell)\) onto their conditioned law given \(\sum p_\ell y_\ell=0\). Equivalently subtract the regression on this sum. In the lift there are three independent such constraints, so the mass is
\[
    (\pi S)^{-3/2}\prod_\ell(\pi/t_\ell)^{d'_\ell/2}
                         =Z_t\,\pi/(t_i t_j S).
\]
This proves (4) for the Gaussian weights. After weighting both measures by \(e^{-\sum r_\ell^2}\) the pushforwards under \((e^{-r_\ell^2})_\ell\) are finite signed measures on the compact cube; taking \(t_\ell=1\) plus nonnegative integers proves equality of all moments with the indicated multiplier. Polynomial approximation gives equality of the measures and hence (4).

Define
\[
                 B_\ell(p)=\int_{H_p}D_\ell(r)e^{-U(r^2)}\,dv,
                  \qquad \ell=i,j ,
\]
where \(r^2\) denotes the tuple of squares. For positive \(p\), every lifted radius is positive almost everywhere and these integrals are finite by (2): in a standard Gaussian on \(H_p\), the three first components in block \(\ell\) are independent normals of variance \(1-p_\ell^2>0\). Thus the inverse radius is even square-integrable against any centered isotropic Gaussian on \(H_p\). Combining (3) and (4) with the analogous identities for \(j\), and taking \(p=p(x)\) for positive radii \(x\), gives the averaging identity
\[
            G(x):=\frac{D_i(x)}{D_j(x)}
              =\frac{p_i X_j}{p_j X_i}
              =\frac{B_i(p)}{B_j(p)}.                            \tag{5}
\]
The final ratio is the mean of \(G(r)\) with nonnegative density proportional to \(D_j(r)e^{-U(r^2)}\) on \(H_p\).

## 4. Preventing escape of the maximum

We check uniform bounds before applying a maximum principle to (5), since a lifted block of size three can collapse when its normal coordinate tends to one.

For \(p_\ell\) bounded away from one, \(B_\ell(p)\) is bounded above and below by positive constants, for \(\ell=i,j\). For the upper bound use (2), Gaussian comparison \(U(r^2)\ge c_K |r|^2\), Cauchy–Schwarz and the three-coordinate Gaussian estimate just given. For the lower bound sample on a fixed bounded annulus with \(r_\ell\) bounded below by a positive constant, on which \(D_\ell\) is uniformly positive by continuity. There is a uniform positive mass of such points by the same Gaussian marginal. We use here and below the elementary continuity of the standard Gaussian on \(H_p\) in \(p\), including at normals with zero coordinates: one may project a full standard Gaussian orthogonally to \(H_p\), with the projection matrix continuous in \(p\). Equivalently, near any limiting normal one can identify the spaces by continuously varying orthonormal frames. On bounded regions Gaussian and Euclidean section measures are uniformly comparable.

In fact
\[
               B_j(p)\ge c_*>0\quad\text{for all positive }p.     \tag{6}
\]
Only the limit \(p_j\to1\) needs checking. If \(d'_j>3\), then \(H_{e_j}\) still allows \(r_j>0\) via \(w_j\), so a bounded open region of positive mass with \(r_j\) separated from zero gives the same lower bound. Suppose \(d'_j=3\). Pick a third index \(l\ne i,j\). At the tuple \(r^0\) with \(r^0_i=r^0_l=1\) and all other entries zero, the normal \(p(r^0)\) has two positive components. Thus for positive \(r\) sufficiently near \(r^0\) the \(i,j\) entries of \(p(r)\) are both bounded away from one. By the preceding bounds and (5), \(G(r)\le C\) there, and \(D_i(r)\) is bounded below since \(r_i\) is separated from zero. This proves \(D_j(r)\ge c>0\) throughout that positive neighborhood, even as \(r_j\downarrow0\). The tuple \(r^0\) is attained in \(H_{e_j}\), where only \(z_j=0\) is required. Every fixed neighborhood therefore has uniformly positive lifted mass for \(p\) near \(e_j\), and the radii there are positive almost everywhere for positive \(p\). This proves (6).

Consequently \(G\) is bounded above on the whole positive orthant. Indeed for \(r_i\le\varepsilon |r|\), with \(\varepsilon>0\) sufficiently small, the \(i\)-th entry of \(p(r)\) is bounded away from one by continuity, compactness and preservation of the positive coordinates. Thus (5), (6) give \(D_i(r)\le C D_j(r)\) there. Elsewhere (2) gives \(D_i(r)\le C/\varepsilon\). Integration on any \(H_p\) now gives \(B_i(p)\le C B_j(p)+C'\), using Gaussian comparison, proving the assertion by (5)–(6).

Let \(M=\sup G\) over all positive tuples and choose a maximizing sequence of positive unit tuples \(x_\nu\), with \(p^\nu=p(x_\nu)\to p^*\) along a subsequence. We can arrange that \(p^*\) is **not** a pure normal \(e_\ell\) with \(d'_\ell=3\). In fact, if the limit is such a normal, (5) says that the average deficit \(M-G(r)\) tends to zero on the lifted spaces, with the probability weights there. A uniform fraction of this mass lies near a tuple with \(r_\ell=0\) and all other radii 1. To justify this, if \(\ell\ne j\) the denominator \(B_j(p^\nu)\) is bounded above by the first estimate of this section, and \(D_j\) is bounded below near the indicated tuple. If \(\ell=j\), \(B_i(p^\nu)\) is bounded above, so (5) and \(M>0\) bound \(B_j(p^\nu)\) above as well. Near the indicated tuple \(D_j\) is bounded below by the same reasoning as in (6), since at least two remaining radii are positive, one of them \(i\). In either case attainability on \(H_{e_\ell}\) gives positive limiting mass in any fixed such neighborhood. Taking successively smaller neighborhoods and a diagonal subsequence therefore supplies positive tuples approaching the indicated tuple with \(G\to M\). Normalize them to length one. Their limiting normal has at least two positive components, as required.

For such a \(p^*\) the space \(H_{p^*}\) contains a point with **all** radii positive. If one normal coordinate is 1, its block has a free perpendicular coordinate; otherwise choose nonzero longitudinal vectors balancing the constraint. We claim every positive tuple realized on this space has \(G=M\). Indeed \(B_j(p^\nu)\) is bounded above: the only extra case beyond \(p_j^*<1\) is \(p_j^*=1\), when \(B_i\) is bounded above and (5) applies. Near a realized positive tuple the weight \(D_j e^{-U}\) is bounded below on a sufficiently small bounded neighborhood, with uniformly positive section mass as before. A strict deficiency would persist by continuity, contradicting the vanishing average deficit. In particular the maximum is attained in the positive orthant.

## 5. Two-way propagation

At any positive maximizer \(x\), equality in (5) forces \(G=M\) at every positive tuple realized in \(H_{p(x)}\), by continuity and positivity of the weight. We shall show that the set of positive maximizers is open.

Write \(p=p(x)\). Choose \(y_i,y_j>0\) with \(p_i y_i=p_j y_j\), and take all other \(y_\ell\) equal to a sufficiently small positive number. The lengths \(p_\ell y_\ell\) satisfy strict polygon inequalities: every one is smaller than the sum of the others. Thus there are vectors \(z_\ell\in\mathbb R^3\) of lengths \(y_\ell\) with \(\sum p_\ell z_\ell=0\), and we can take \(w_\ell=0\). This uses only the elementary polygon criterion in a plane: the possible magnitudes of a sum of vectors of given lengths form the interval from the positive part of twice the largest length minus the total length, to the total length, by induction from the triangle inequalities. So \(G(y)=M\).

The ratio formula for the normals now gives
\[
      \frac{p_i(y)}{p_j(y)}=M\frac{y_i}{y_j}
                    =M\frac{p_j(x)}{p_i(x)}=\frac{x_j}{x_i}.
\]
Thus \(p_i(y)x_i=p_j(y)x_j\). The remaining \(p_\ell(y)x_\ell\) are positive and tend to zero as the other \(y_\ell\) shrink, while this common product stays bounded away from zero, by continuity of the normal and its support in the same blocks as the point. For sufficiently small fixed choice the reverse polygon inequalities are strict too. They persist for all tuples \(x'\) close to \(x\), now holding the normal \(p(y)\) fixed. Hence all those tuples are realized on \(H_{p(y)}\) and maximize \(G\). This proves openness.

By continuity and connectedness \(G\equiv M\). Therefore \(U_i=M U_j\) on the open orthant of squared variables. Holding all other variables fixed, \(U\) is constant on segments \(M r_i^2+r_j^2=\mathrm{const}\) in these variables, and continuity covers the axes. Rescaling the \(i\)-th block merges the pair as claimed. Induction completes the proof.
