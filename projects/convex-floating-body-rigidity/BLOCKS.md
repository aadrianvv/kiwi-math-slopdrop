# All-scale rigidity for homothetic floating bodies with orthogonal block symmetry

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r450.md). This is not peer review or formal verification.

Proposed proof, pending independent review.

## 1. Theorem

For a convex body \(K\subset\mathbb R^n\) and \(0<\delta<|K|/2\), write \(K_\delta\) for the intersection of closed halfspaces omitting volume at most \(\delta\) of \(K\). We use absolute cap volume.

**Theorem.** Let \(n\ge3\). Suppose in some affine coordinates \(K\) is invariant under
\[
     O(d_1)\times\cdots\times O(d_q)
        \quad\text{on}\quad \mathbb R^{d_1}\oplus\cdots\oplus\mathbb R^{d_q},
      \qquad \sum d_\ell=n ,
\]
where at most two \(d_\ell\) are less than three. If \(K\) is homothetic to \(K_\delta\) for a single such \(\delta\), then \(K\) is an ellipsoid.

This includes every centrally symmetric body of revolution, as well as \(O(1)\times O(1)\times O(n-2)\) symmetry for \(n\ge5\). No proximity, smoothness, curvature or further restriction on the scale is imposed. We do not resolve general symmetric rigidity without block assumptions in \(n\ge3\). For the question see [Schütt and Werner (1994)](https://doi.org/10.1007/BF01264033) and [Werner and Ye](https://arxiv.org/pdf/0911.0642). Werner and Ye already prove all-scale rigidity for the individual families of \(\ell_p^n\) balls and body-dependent small-cut rigidity in general. Here we use their regularity observations, not a small-cut theorem. The argument uses a displaced analogue of the Gaussian lift for the fifth Busemann–Petty problem; here the lifted normal lengths have to close a polygon with an extra prescribed side. We give all lift and propagation details below.

Affine changes preserve homothety when \(\delta\) is rescaled with volume, so use the indicated coordinates. Then \(K=-K\), and the floating body is origin-symmetric with interior, hence the condition is
\[
                          K_\delta=cK,\qquad 0<c<1 .             \tag{1}
\]
Conversely ellipsoids satisfy this by affine equivariance and symmetry of the ball.

Suppose \(q\ge2\), since one block already gives a ball. Fix a pair \(i,j\) containing every index with \(d_\ell<3\), completing it arbitrarily if necessary. We shall prove that after rescaling, these blocks merge into a single orthogonal block. This proves the theorem by induction, since all other dimensions are at least three.

## 2. Differentiating caps and controlling axes

Let \(h=h_K\) be the one-homogeneous support function and \(F=\|\cdot\|_K^2\) the squared gauge. For any nonzero normal \(p\), let
\[
 V(p,s)=|\{y\in K:p\cdot y\ge s\}|,\qquad
 J_b(p,s)=\frac1{|p|}\int_{p\cdot y=s,\ y\in K} b(y)\,d\mathcal H^{n-1}(y)
\]
for polynomial weights \(b\). Write \(A=J_1\). By [Werner and Ye, Lemmas 1–2](https://arxiv.org/pdf/0911.0642#page=4), \(K\) is strictly convex and \(\partial K\) is \(C^1\) under (1). These statements do not use their smallness condition for higher regularity. Every cut at height \(c h(p)\) is sharp:
\[
                          V(p,c h(p))=\delta.                    \tag{2}
\]
Indeed the sharp cutting heights are continuous on unit normals by strict variation through the interior. At each boundary point of \(cK\) some defining halfspace must be active, by compactness. Its normal is forced by the unique normal there.

The moments \(J_b\) are \(C^1\) on the interior section range. In fact the plane there intersects the \(C^1\) boundary transversely, since a tangency plane would support the body. In moving coordinates on the plane the boundary is locally a \(C^1\) graph with the parameters by the implicit function theorem, and integration in a finite partition of unity gives the assertion. The first derivatives of the cap volume are
\[
                    V_s=-A,\qquad V_{p_a}=J_{y_a}
\]
for any scalar coordinate \(a\), by slicing. Also
\[
                    V_{p_a p_a}=-\partial_s J_{y_a^2}.           \tag{3}
\]
For example these identities follow first distributionally by differentiating \(\mathbf1_{p\cdot y\ge s}\), then classically by the stated continuity of section moments and their first derivatives. In particular (2) gives \(h\in C^2\) off zero.

Use aligned normals with every block pointing along its first coordinate, writing \(p_\ell\ge0\) for these scalar coordinates and \(X_\ell\) for those of the supporting point \(X=\nabla h(p)\). The other coordinates of \(X\) vanish by symmetry. Below \(y_\ell\) denotes a scalar first coordinate, while \(r_\ell\) denotes the full length of the corresponding block.

We claim that for unit normals the ratios
\[
                              X_\ell/p_\ell                     \tag{4}
\]
extend continuously and positively at all axes. For \(p_\ell>0\), \(X_\ell>0\) by symmetry and uniqueness of the outer normal at \(X\): if the block of the point vanished, reflection would give another normal. At \(p_\ell=0\) the continuous extension is \(h_{p_\ell p_\ell}\) by reflection symmetry and \(C^2\) regularity. Equations (2)–(3) give there
\[
       c A(p,s) h_{p_\ell p_\ell}(p)=-\partial_s J_{y_\ell^2}(p,s),
                          \qquad s=c h(p).
\]
The moment is a positive constant multiple of the section volume in an auxiliary convex body formed by increasing dimension \(d_\ell\) by two, keeping the very same norm profile in the block lengths. Indeed the plane constraint is independent of that block and polar coordinates in the block replace its radial weight \(r_\ell^{d_\ell-1}\) by a constant times \(r_\ell^{d_\ell+1}\). This body is centrally symmetric and strictly convex: its gauge is convex by the triangle inequality in each block and monotonicity of the absolute norm profile; equality for two different unit vectors would require equality first in the strictly convex profile on block lengths and then in all the corresponding Euclidean block triangle inequalities. By Brunn–Minkowski the section volume to the reciprocal section dimension is even and strictly concave through the interior: the Minkowski interpolation of distinct parallel interior slices is compactly inside the intermediate slice by strict convexity. Hence the derivative of the moment is strictly negative at \(0<s<h(p)\). This proves (4).

Write \(F=U(r_1^2,\ldots,r_q^2)\), and \(D_\ell(r)=U_\ell(r_1^2,\ldots,r_q^2)\) for positive radii, so that \(\partial_{y_\ell}F=2D_\ell y_\ell\). These degree-zero functions extend continuously and positively to the whole nonnegative orthant off zero. Indeed at the boundary point on the given ray take its unit normal \(p\) in the aligned frame; \(\nabla F(X)=2p/h(p)\), so \(D_\ell=1/(h(p)(X_\ell/p_\ell))\) by (4). Normal dependence is continuous. These facts apply as well when dimensions are increased without changing the profile: the lifted \(F\) is \(C^1\) off zero, with block derivatives twice the block vectors times the corresponding \(D_\ell\). At a vanishing block this follows also by integrating the bounded partial derivative in the squared length variable.

## 3. A displaced positive lift

Raise block dimensions \(d_i,d_j\) by two each. All resulting dimensions \(d'_\ell\) are at least three. For a lifted vector \(v\) let \(z_\ell\in\mathbb R^3\) be the first three coordinates of block \(\ell\), the remaining coordinates being unrestricted, and write \(r_\ell\) for this block's length. The squared lifted gauge is denoted by \(\widetilde F(v)=U(r^2)\). For an aligned unit normal \(p\) and \(s>0\) set
\[
       H_{p,s}=\left\{v:\sum_\ell p_\ell z_\ell=(s,0,0)\right\}.
\]
Use Euclidean measures on the indicated spaces. For every block radial weight \(W(r)\) with absolute convergence we have
\[
 \int_{p\cdot y\ge s} y_i y_j W(r)\,dy
              =\frac{p_i p_j s}{2\pi}\int_{H_{p,s}}W(r)\,dv.       \tag{5}
\]
The radii on the left are original and those on the right lifted. In particular the sign for a positive cap is opposite to that of the corresponding central-section covariance.

Here is an elementary verification. For \(W=\exp(-\sum t_\ell r_\ell^2)\), \(t_\ell>0\), put \(S=\sum p_\ell^2/t_\ell\) and let \(N\) be the original total Gaussian mass. Conditional on \(p\cdot y=u\), the mixed moment of \(y_i,y_j\) is
\[
          \frac{p_i p_j}{t_i t_j S^2}(u^2-S/2)
\]
by subtracting the regression on \(p\cdot y\). This scalar has density \(e^{-u^2/S}/\sqrt{\pi S}\), so integrating over \(u\ge s\) gives on the left
\[
        \frac{N p_i p_j s}{2 t_i t_j S\sqrt{\pi S}}e^{-s^2/S}.
\]
The lifted total mass is \(N\pi^2/(t_i t_j)\) and the three independent constraints have joint density \((\pi S)^{-3/2}e^{-s^2/S}\) at the specified target. Their rows are orthonormal. This gives (5). After weighting both measures by \(e^{-\sum r_\ell^2}\) and pushing forward by \((e^{-r_\ell^2})_\ell\), the Gaussian identities at all \(t_\ell\in1+\mathbb Z_{\ge0}\) give equality of all moments of two finite signed measures on the compact cube. Polynomial approximation proves (5) for general radial weights.

Take \(s=c h(p)\) and put
\[
 \begin{split}
  \Sigma_p&=\{v\in H_{p,s}:\widetilde F(v)=1\},\\
  B_\ell(p)&=\int_{\Sigma_p}
       \frac{D_\ell(r)}{|\nabla_{H_{p,s}}\widetilde F(v)|}
                    \,d\mathcal H^{n}(v) \qquad(\ell=i,j).
 \end{split}
\]
The lifted ambient dimension is \(n+4\); hence \(H_{p,s}\) has dimension \(n+1\). It meets the interior of the lifted body: take the lifted aligned support point with first coordinates \(X_\ell\), scaled by \(c\). Thus the boundary in the slice is transverse, because a vanishing restricted gradient would put the whole affine space in a support plane. In particular \(B_\ell(p)>0\) and the integrals are continuous even at normals with zero coordinates. This follows in local moving frames by transversality and \(C^1\) parametrization of the compact section boundaries; the weight is continuous.

Apply (5) with \(W=D_\ell \mathbf1_{\{1\le U(r^2)\le1+\tau\}}/\tau\) and let \(\tau\downarrow0\). By coarea and transversality, or by radial dilation on the left and local graphs in the slice on the right,
\[
 \int_{\partial K,\ p\cdot y\ge s}
       \frac{y_i y_j D_\ell(r)}{|\nabla F(y)|}\,d\mathcal H^{n-1}(y)
                   =\frac{p_i p_j s}{2\pi} B_\ell(p).            \tag{6}
\]
On the left the cap edge is null in boundary area.

The divergence theorem on the cap for the field \(y_j e_i\), with \(e_i\) the \(i\)-th first direction, gives twice the left side of (6) for \(\ell=i\) equal to \(p_i J_{y_j}(p,s)\). By differentiating (2), this is \(p_i c A(p,s)X_j\). The same holds with the indices exchanged. Dividing the two identities at positive normals and extending by (4) gives
\[
     G(x):=\frac{D_i(x)}{D_j(x)}
            =\frac{X_j/p_j}{X_i/p_i}
            =\frac{B_i(p)}{B_j(p)}                               \tag{7}
\]
for every tuple of boundary radii \(x\) with aligned normal \(p\). Here \(X_\ell=x_\ell\); continuous extensions are understood. In particular \(G(x)\) is a weighted average of \(G(r)\) over the lifted section boundary \(\Sigma_p\), with strictly positive continuous weight. If \(x\) maximizes or minimizes \(G\), every radii tuple realized on \(\Sigma_p\) has that same extreme value, since every relative neighborhood of a point of the regular section boundary has positive measure.


## 4. Propagation through the displaced section

Let \(T=\{x\ge0:U(x^2)=1\}\) and \(T^+=T\cap(0,\infty)^q\). Call an index a *shell* if \(d'_\ell=3\). Fix \(x\in T\), write \(p=p(x)\) for the aligned unit normal, and for a possible target \(y\in T\) put
\[
       b_\ell=\frac{p_\ell y_\ell}{h(p)},\qquad S=\sum b_\ell\le1 .
\]
Then \(y\) is realized on \(\Sigma_p\) precisely when
\[
      S\ge c,\qquad 2 b_\ell\le S+c\quad\text{at every shell}.    \tag{8}
\]
Indeed the vectors \(p_\ell z_\ell/h(p)\) have length \(b_\ell\) at a shell, and may have any length between 0 and \(b_\ell\) at a nonshell, with independent orientations. Their attainable resultant lengths form an interval by connectedness, with upper endpoint \(S\) and lower endpoint
\[
          \Delta=\max\big(\{0\}\cup\{2 b_\ell-S:\ell\text{ a shell}\}\big).
\]
If no length dominates the sum of the others, vectors of all the prescribed full lengths close a polygon (the polygon criterion obtained by successive triangle inequalities). If a nonshell dominates, shorten it to the sum of the others; if a shell dominates, oppose all the others to it. Rotation gives any prescribed resultant direction. This proves (8), including both equalities.

Both extrema of \(G\) on \(T\) occur on \(T^+\). To see this start at any extremum \(x\). If \(p\) has only one positive entry, say \(\ell\), put \(R_\ell=\max_{z\in T}z_\ell\) and take \(y_\ell=cR_\ell\). We can choose all other coordinates positive by starting at this interior axis point and increasing along a fixed positive direction in the remaining coordinates until hitting the boundary. Then \(S=c\) and (8) holds. If at least two entries of \(p\) are positive, every corresponding coordinate of \(x\) is positive. If (8) is strict at \(y=x\), perturb \(y\) to a positive tuple. Otherwise start at \(x\) and move continuously on \(T\) to a tuple with all products \(p_\ell y_\ell\) for \(p_\ell>0\) equal and positive, keeping those coordinates positive throughout (normalize a linear interpolation by the gauge). Then \(\Delta<S\) throughout. Initially \(S=1,\ \Delta\ge c\), finally \(\Delta=0\). At the first boundary of the set \(\{\Delta<c\}\) we have \(\Delta=c<S\), so nearby along the path there is a point with \(\Delta<c<S\). Again we can perturb to a positive tuple. In each case (7) transfers the extreme value to that tuple.

On \(T^+\) the coordinates
\[
                 \gamma_\ell(x)=\frac{p_\ell(x)x_\ell}{h(p(x))}
\]
give a homeomorphism onto the open probability simplex. Indeed, for any positive weights summing to one, maximize the corresponding weighted sum of logarithms of coordinates over the radii body \(U(x^2)\le1,\ x\ge0\). The maximum exists with all coordinates positive, lies on the boundary, and is unique by strict concavity. The first-order condition gives exactly the stated weights, and conversely it suffices by concavity. The optimizer varies continuously by compactness, since weights bounded below locally exclude vanishing coordinates. Thus with \(L=(1+c)/2\) the set
\[
                \mathcal G=\{x\in T^+: \gamma_\ell(x)<L
                                      \text{ at every shell}\}
\]
is open, connected and nonempty (take uniform weights). For every \(x\in\mathcal G\) the choice \(y=x\) satisfies (8) strictly. Thus by (7), within \(\mathcal G\) the maximum set is relatively open as well as closed, and likewise the minimum set.

It remains to show that each extremum reaches \(\mathcal G\). A positive tuple \(x\) outside that set has a unique shell \(\ell\) with \(\gamma_\ell(x)\ge L\). For each \(0\le t<R_\ell\), among the radii in the body with \(y_\ell=t\) choose \(y(t)\) maximizing the product of the remaining coordinates. All those coordinates are positive, the maximizer is unique as above, and lies on the boundary. It is continuous up to both endpoints, with \(y(R_\ell)\) the axis point. Indeed compactness and approximation of each competing point at nearby slice levels by interpolating toward an appropriate axis endpoint prove continuity for \(t<R_\ell\); at \(R_\ell\) the slice is a singleton by strict convexity and symmetry. At \(0<t<R_\ell\) the first-order condition in the slice gives equal weights \(\gamma_j(y(t))\) for all \(j\ne\ell\), because the gradient restricted to these coordinates is nonzero.

Hold \(p=p(x)\) fixed and form the products in (8) at \(y(t)\), writing \(a(t)=p_\ell t/h(p)\). At zero \(a=0\); at \(R_\ell\) all other products vanish and \(a\ge\gamma_\ell(x)\ge L>c\). Choose an interior \(t\) with
\[
                    a(t)=\max\{c,\max_{j\ne\ell} b_j(t)\}.
\]
Now \(S>c\). If \(a>c\), at least two maximal products are equal and \(2a\le S\); if \(a=c\), then \(2a<S+c\). In both cases (8) holds, \(a\le\max(c,1/2)\) since \(S\le1\), and
\[
                \frac{y_\ell(t)}{x_\ell}
                     =\frac{a(t)}{\gamma_\ell(x)}
                     \le\frac{\max(c,1/2)}{L}<1 .
\]
For \(q\ge3\), all weights of \(y(t)\) off \(\ell\) are at most \(1/(q-1)\le1/2\). If \(q=2\), both blocks have been lifted and at most one can be a shell since \(n\ge3\). Hence only the same index \(\ell\) could remain bad. Iterating the step while necessary preserves the extreme value and decreases this radius geometrically, but every bad tuple with that shell must have \(x_\ell\ge L R_\ell\), since \(h(p)\ge p_\ell R_\ell\). The iteration must therefore enter \(\mathcal G\).

Consequently the maximum and the minimum both hold throughout \(\mathcal G\). They coincide, proving \(D_i/D_j=M\) constant and positive on \(T\), hence on all nonzero tuples by homogeneity. On the positive orthant \(U_i=M U_j\), so integration along line segments of fixed \(M r_i^2+r_j^2\) shows that \(U\) uses just this combination of the two variables. The same holds on the boundary by continuity. After the coordinate change multiplying block \(i\) by \(\sqrt M\), the two blocks merge as claimed. This finishes the induction.
