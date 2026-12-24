# Large-area planar lattice avoidance: a sharp variational constant, actual maximizers, and the ellipse gap

**Historical scope.** [Bárány (2007), printed p. 415](https://www.renyi.hu/~barany/cikkek/106.pdf#page=2) asked for a largest probability at fixed volume, after proving its order \(1/A\) in the plane. [Roldán-Pensado (2012), printed p. 290](https://link.springer.com/content/pdf/10.1007/s00454-011-9389-x.pdf#page=3) proved the thin double-limit constant \(1/4\), conjectured that the same constant works without the small-width hypothesis, and suggested that perhaps no maximizing body exists and very thin ellipses get arbitrarily close (also [published-text mirror](https://www.academia.edu/90380523/The_Probability_that_a_Convex_Body_Intersects_the_Integer_Lattice_in_a_k-dimensional_Set)). The companion ellipse counterexample is used only to certify a strict positive gap from \(1/4\). The flatness/primitive-layer reduction is credited to Bárány and Roldán-Pensado; in particular, the latter already bounds configurations meeting a lattice layer but no lattice point by \(O(A^{-2})\) in [Lemma 4 and Section 5](https://link.springer.com/content/pdf/10.1007/s00454-011-9389-x.pdf#page=11). The new assertions here are a uniform limiting optimization with width retained, existence of finite-area maximizers for large \(A\), the strict gap for all ellipses, and corners on optimizing profiles, not an explicit computation of the maximum or identification of its exact finite-area argmax.

Let \(p(K)\) be the probability that a uniformly rotated and independently mod-\(\mathbb Z^2\) translated planar convex body \(K\) misses \(\mathbb Z^2\). Write \(\mathcal P\) for the primitive nonzero integer vectors modulo sign. Our compact profile space is
\[
 \mathcal C=\{C\subset[-1,1]\times[-1/2,1/2]:
  C\text{ is compact and convex},\ (0,\pm1/2)\in C,\
  w_C(e_1)=1\}.
\]
Put \(W_C(s)=h_C((s,1))+h_C((-s,-1))\), with homogeneous support functions. For \(t>0\) set
\[
 \Phi_t(C)=\frac{t^2|C|}{\pi}\sum_{m\in\mathcal P}
            \int_{\mathbb R}(1-t|m| W_C(s))_+\,ds.
\tag{1}
\]
There is a continuous extension to \(t=0\),
\[
 \Phi_0(C)=\frac{|C|\,|(C-C)^\circ|}{6\zeta(2)}\le\tfrac14.
\tag{2}
\]
Moreover \(\Phi_t=0\) for \(t\ge1\).

**Theorem.** With \(M=\max_{t\in[0,1],\,C\in\mathcal C}\Phi_t(C)\),
\[
   \sup_{|K|=A} p(K)=M/A+O(A^{-2}),\qquad
   M\ge 0.25001379603009173347>\tfrac14.
\tag{3}
\]
The supremum is attained for every sufficiently large \(A\). All maximizing profiles have \(0<t<1\), are centrally symmetric up to translation, and have a pair of opposed corners. Near-maximizing area-diverging sequences have widths in a fixed compact subinterval of \((0,1)\), and all subsequential normalized profiles are maximizing. The limsup of \(A\,p(K)\) over ellipses is strictly smaller than \(M\).

## 1. Uniform primitive-layer approximation

Both \(|C|\in[1/2,1]\) and
\[
             \max(1,|s|-1)\le W_C(s)\le1+|s|
\tag{4}
\]
hold uniformly. Indeed the vertical segment gives width at least one, the horizontal extremes give the other lower bound, and horizontal width and height give the upper bound. The two triangles having the vertical segment as common side and left and right horizontal extremes as third vertices give area at least \(1/2\) (allow one triangle to degenerate).

For any given \(K\) choose a width-minimizing unit direction \(n\), with minimum width \(t\). The disk \(tB\) lies in \(K-K\) by support comparison, so \(tn\in K-K\); thus \(K\) has a chord in direction \(n\) between its two support lines. Turn this chord vertical and translate its midpoint to zero. If \(L\) is the horizontal width, then \(K=\operatorname{diag}(L,t)C\) for \(C\in\mathcal C\), with \(A=Lt|C|\). Conversely we will allow all \(K=\operatorname{diag}(L,t)C\) with \(C\in\mathcal C\), even if \(t\) is not precisely the physical minimum width.

Use a universal planar flatness constant \(F\ge1\): any lattice-free body has lattice width at most \(F\), i.e. \(|m|w(m/|m|)\le F\) for some \(m\in\mathcal P\). This is [Bárány's Theorem 3.4](https://www.renyi.hu/~barany/cikkek/106.pdf#page=6), citing Khintchine. If the true minimum width exceeds \(F\), then \(p=0\) and \(\Phi_t=0\). Otherwise \(0<t\le F\); for arbitrary profiles consider the same range, so \(L\gg A\). Let \(q=|m|\) and \(\theta\) the angle modulo \(\pi\) from the current vertical axis of the body to \(m\), with \(|\theta|\le\pi/2\). If its width \(w=w(m/|m|)\) satisfies \(qw\le F\), the vertical chord and horizontal extremes give
\[
  qt|\cos\theta|\le F,\qquad qL|\sin\theta|\le F+qt|\cos\theta|\le2F.
\]
For large \(A\) it follows that \(q\le 2F/t\) and \(|\theta|\le4F/(Lq)\). If candidate angular intervals from two distinct axes intersect, their angular separation is at most \((4F/L)(1/q+1/q')\); it is at least \(1/(qq')\) by the nonzero integer determinant. This would give \(1\le16 F^2/(Lt)\), impossible when \(A\) is sufficiently large. The total measure of candidate orientations is \(O(1/(Lt))=O(1/A)\), since \(\sum_{1\le|m|\le R}|m|^{-1}=O(R)\) for \(R\ge1\), by the elementary disk lattice count and dyadic shells.

At a candidate orientation, the probability of missing all \(m\)-layers, the parallel lines \(m\cdot x\in\mathbb Z\), is \((1-qw)_+\). The spacing along each layer between integer points is \(q\), since \(m\) is primitive. In coordinates perpendicular to the layers the section-length function is concave, and its maximum is at least \(A/w\). Its superlevel interval \(J\) of lengths at least \(q\) therefore has length at least \(w(1-qw/A)\), by linear interpolation with a maximizing section from both ends of the width interval. Encountering any lattice layer in \(J\) forces a lattice point, so the conditional void probability is at most \((1-q|J|)_+\), at most \(F^2/A\) greater than \((1-qw)_+\). This proof of the layer error is included for clarity. Away from the candidate orientations flatness excludes avoidance. Consequently the sum of strip-gap probabilities equals \(p(K)+O(A^{-2})\) uniformly.

For an individual strip probability put \(s=(L/t)\tan\theta\). Then \(w=t\cos\theta\,W_C(s)\) and \(d\theta=(t/L)(1+(ts/L)^2)^{-1}ds\), with angular Haar density \(1/\pi\). On the union of the supports of the exact and of the proposed integrand in (1), the exact width has \(qw\le1\) (the proposed width is larger), so the preceding bounds apply. In particular \(|s|\le C_F/(tq)\), \(tq W_C(s)\le2\) and both \(\cos\theta\) and the Jacobian factor differ from one by \(O_F(L^{-2})\). Replacing both by one in the sum of integrals makes an error before multiplying by \(A\) of at most
\[
 O_F\left(\frac{t}{L^3}\sum_{q\le 2F/t}\frac1{tq}\right)
   = O_F(1/(tL^3)).
\]
Thus uniformly in \(C,\ 0<t\le F\) and large \(A=Lt|C|\),
\[
             A\,p(\operatorname{diag}(L,t)C)=\Phi_t(C)+O(A^{-1}).
\tag{5}
\]
At true minimum widths \(t>F\), both sides are zero except the irrelevant error. The same holds for ellipses, whose normalized profile is always the radius-\(1/2\) disk.

## 2. Compactification and existence

The profile space is Hausdorff compact by Blaschke selection: all its defining conditions are closed in the fixed box, and the area lower bound ensures nonempty interior. The support functions and areas vary continuously. For \(t>0\), (4) makes the sum in (1) locally finite and the integrals compactly supported, proving continuity. For the endpoint, the elementary primitive-vector count is
\[
 N_{\mathcal P}(R)=\frac{\pi R^2}{2\zeta(2)}+O(R\log(2R)).
\]
Indeed Möbius inversion of \(\#(\mathbb Z^2\cap RB)=\pi R^2+O(R+1)\), after subtracting the origin and dividing by two, gives this by summing \(O(R/k+1)\) for \(k\le R\) and the absolutely convergent main term. Hence for \(v\downarrow0\),
\[
 v^2\sum_{m\in\mathcal P}(1-v|m|)_+
   = v^3\int_0^{1/v}N_{\mathcal P}(R)\,dR\longrightarrow
      \frac{\pi}{6\zeta(2)}.
\]
The expression is bounded for all \(v>0\), by the elementary quadratic upper count. Use \(v=tW_C(s)\) in (1). On bounded \(s\) the convergence is uniform in \(C\) by (4), while the integrand is bounded by an absolute multiple of \(W_C(s)^{-2}\) with uniform integrable tails. Substituting \(u=(s,1)/\sqrt{1+s^2}\) gives \(\int_\mathbb R W_C(s)^{-2}ds=|(C-C)^\circ|\): this is the polar's radial-square integral over its upper half, equal to the full area by symmetry. Brunn–Minkowski gives \(|C-C|\ge4|C|\), and the symmetric Blaschke–Santaló inequality gives \(|C-C|| (C-C)^\circ|\le\pi^2\); together with \(\zeta(2)=\pi^2/6\) they give (2). The disk attains \(1/4\) there, exactly the known thin-limit constant. Equation (4) immediately shows \(\Phi_t=0\) for \(t\ge1\).

For the radius-\(1/2\) profile disk (1) equals the primitive-strip limit in the separate \(t=1/41\) counterexample, hence \(M>1/4\) with the stated rational lower bound. Now (5) gives the upper bound in (3) and also its matching lower bound by dilating in the horizontal direction any maximizing profile at a fixed optimizing \(t\). By compactness, there is a uniform deficit from \(M\) for \(t\) near \(0\) or near or above \(1\); (5) excludes those widths for every near-maximizing shape with sufficiently large area and sufficiently small scaled deficit. In particular, for each sufficiently large fixed \(A\), a maximizing sequence can be normalized with \(t\) in a compact subinterval of \((0,1)\), and \(L=A/(t|C|)\) then stays bounded. A subsequence converges in Hausdorff distance to a body of area \(A\). For almost every \((R,T)\), no lattice point lies on the boundary of the limiting copy, since a convex boundary has zero area. Only finitely many lattice points can be relevant in the common bounded window. Each such point's indicator then eventually agrees for converging convex copies: exterior points have positive distance, and interior points have a positive support margin in all directions. Dominated convergence gives continuity of \(p\) along the sequence and proves existence. The same uniform approximation and compactness imply the asserted subsequential limit of every near-maximizing sequence (where \(A p(K)\to M\)).

## 3. Corners and the strictly suboptimal ellipse family

Replacing \(C\) by \((C-C)/2\) preserves the vertical chord, the profile conditions and \(W_C\). It increases area unless \(C\) is centrally symmetric up to translation, by the equality case of Brunn–Minkowski for full-dimensional convex bodies (the original and reflected body have equal area). At a maximizing profile the sum in (1) is positive, so equality and central symmetry are necessary. We may center at the origin: the center already has vertical component zero; the original vertical chord and its reflection imply the chord above the horizontal coordinate of the center. Horizontal recentering preserves membership in \(\mathcal C\).

Thus \(C=-C\), \(W_C(s)=2h(s)\) with \(h(s)=h_C((s,1))\). At \(0<t<1\) the active slope set \(I=\{s:2t h(s)<1\}\) is a bounded open interval \((s_-,s_+)\) containing zero, by convexity, (4) and \(h(0)=1/2\). At both endpoints \(h(s_\pm)=H:=1/(2t)\). Form the larger, bounded closed convex body
\[
 D=\bigcap_{s\in[s_-,s_+]}\{(x,y): |sx+y|\le h(s)\}.
\]
It contains \(C\), preserves its upper and lower vertical endpoints by the \(s=0\) condition, and has exactly the same \(W\) for slopes in the interval: the defining inequality and \(C\subset D\) give opposite bounds. Outside the interval the original sum kernel was zero for every \(m\) since \(|m|\ge1\); enlargement cannot activate any term. Therefore if \(D\ne C\), the strict increase of area multiplies (1) by a factor greater than one. If necessary restore horizontal width one by a horizontal scaling by some factor \(b>0\); it changes area by \(b\) and replaces \(W(s)\) by \(W(bs)\), so (1) is unchanged. The scaled body belongs to \(\mathcal C\), since its width-one centered horizontal projection and the original vertical chord are retained. Maximality forces \(D=C\).

Let \(x_+=2H/(s_+-s_-)\) and choose \(y_+\) by \(s_+x_++y_+=H\), so \(s_-x_++y_+=-H\) as well. The two endpoint strips already imply \(|x|\le x_+\) on \(C\), hence \(h\) is \(x_+\)-Lipschitz. For \(s\in[s_-,s_+]\), the Lipschitz comparisons from \(s_+\) and from \(s_-\) give respectively \(s x_++y_+\le h(s)\) and \(-s x_+-y_+\le h(s)\). Thus \((x_+,y_+)\in D=C\). There it has two nonparallel supporting lines, from the opposite inequalities at \(s_+\) and \(s_-\); it is a genuine corner. Symmetry gives the opposite corner.

Finally, the ellipse family has a single normalized profile, the radius-\(1/2\) disk. The continuous function of its \(t\) attains its maximum on \([0,1]\). If it equalled \(M\), its maximizing width would be interior and its disk profile would have the two corners just proved, a contradiction. Equation (5) gives the strict asymptotic gap for all ellipses, not only vanishing-width ones; for all sufficiently large finite areas no ellipse is a maximizer.
