# Kiselman's analytic Minkowski-sum question in dimension three

**Theorem.** If \(A,B\subset\mathbb R^3\) are compact convex bodies with nonempty interiors and real-analytic boundaries, then \(\partial(A+B)\) is of class \(C^2\). This is for the given pair, with no change of relative rotation or assumption of positive curvature.

The question appears explicitly in Christer Kiselman, [*Regularity classes for operations in convexity theory*](https://doi.org/10.2996/kmj/1138039654), Kodai Math. J. 15 (1992), 354–374, [p. 355 of the primary paper](https://citeseerx.ist.psu.edu/document?doi=db7d9c96bd360ec928d053b0b85e4fe63a1d8706&repid=rep1&type=pdf#page=2), and in Krantz–Parks, [*On the vector sum of two convex sets in space*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F7D9670FBDD8393D0869338A26331330/S0008414X00006349a.pdf/div-class-title-on-the-vector-sum-of-two-convex-sets-in-space-div.pdf#page=9), Canad. J. Math. 43 (1991), 347–355, p. 355. The two-dimensional analytic theorem was already stronger than \(C^2\); [Boman, Math. Scand. 66 (1990), 225–230](https://doi.org/10.7146/math.scand.a-12306), gives counterexamples in every ambient dimension at least four. In dimension three Kiselman's \(C^\infty\) counterexamples require allowing nonanalytic boundaries; the present proof does not cover general \(C^\infty\) bodies. This is separate from the result about *generic rotations*: here the unchanged sum is controlled even at normals where both summands have the same degenerate curvature direction.

## 1. Local convex analytic envelopes

A compact convex body with real-analytic boundary is strictly convex. Indeed, if a line contains a nontrivial boundary segment, a supporting plane at its relative midpoint contains the entire line. The intersection of the body with that line is a compact interval lying in the boundary. At an endpoint, a local real-analytic defining function restricted to the line vanishes on an interval and therefore continues to vanish beyond the endpoint, a contradiction.

At an arbitrary \(c\in\partial(A+B)\), choose a supporting normal. Any decomposition of \(c\) has summands supporting that normal. Strict convexity makes both support points unique. Translate the two support points to their respective origins and take the common support plane horizontal, bodies above it. Near the origins the bodies are epigraphs of convex real-analytic, strictly convex lower functions \(f_1,f_2\) of two variables, with zero value and gradient at zero. For horizontal positions \(w\) near zero the bottom of the sum is \(h(w)\), with \(0\le h(w)\le f_1(w)\); existence of bottom points follows from compactness. Adding the local epigraph of the first body to the fixed support point of the second also gives a vertical interior collar above the bottom near zero, so this is the actual boundary graph. Every decomposition of a bottom point approaching zero lies in the local graph charts: otherwise compactness gives a decomposition at zero different from the unique one. Neither summand can be above its local lower graph, since it could then be lowered. Thus locally
\[
 h(w)=\min_{w_1+w_2=w}\{f_1(w_1)+f_2(w_2)\}.
\]
All minimizers are in the chart interiors and are unique by strict convexity. They vary continuously, by the same compactness/uniqueness argument, and satisfy \(\nabla f_1(w_1)=\nabla f_2(w_2)\).

The convex function \(h\) is locally \(C^{1,1}\). In fact, holding one summand in the minimizing pair fixed gives
\[
 h(w+s)+h(w-s)-2h(w)
 \le f_i(w_i+s)+f_i(w_i-s)-2f_i(w_i)\le M|s|^2
\]
on a smaller ball for either \(i\), with \(M\) a local uniform Hessian bound. Mollification gives \(0\le D^2 h_\epsilon\le MI\) on smaller balls, so the gradients of the mollifications converge locally to the Lipschitz gradient of \(h\). At almost every \(w\), their limiting weak Hessian, or equivalently the derivative of this Lipschitz gradient, satisfies
\[
 0\le D^2h(w)\le D^2 f_i(w_i), \qquad i=1,2. \tag{1}
\]
For the sharper right inequality use the same second-difference comparison at a point of differentiability of \(\nabla h\), then the second-order Taylor expansions.

If either summand Hessian at a matching pair is zero, (1) and continuity of the summand Hessians give convergence of the weak Hessian to zero in essential supremum as \(w\) approaches that point. If the sum of the two Hessians is positive definite, the stationarity equation for the local minimizer has an invertible Jacobian, so \(h\) is analytic nearby. In two tangential dimensions this includes a positive definite summand and the case of two rank-one summand Hessians with distinct kernels. The only other case is two nonzero rank-one Hessians with the same kernel. We treat that case at the origin below; the argument applies after recentering at any boundary pair.

## 2. The rank-one matching estimate

Use coordinates \((x,y)\) with \(x\) the common nondegenerate direction. On sufficiently small rectangles \(f_{i,xx}>0\). For small \((p,y)\), let \(X_i(p,y)\) solve \(f_{i,x}(X_i,y)=p\) by the analytic implicit function theorem, and set
\[
 U_i(p,y)=f_i(X_i(p,y),y)-pX_i(p,y),\quad
 q_i=U_{i,y},\quad b_i=U_{i,py},\quad d_i=U_{i,yy},\quad a_i=-U_{i,pp}.
\]
The elementary partial Legendre identities give \(a_i=1/f_{i,xx}>0\), \(b_i=f_{i,xy}/f_{i,xx}\), and \(d_i=f_{i,yy}-f_{i,xy}^2/f_{i,xx}\ge0\). At \((0,0)\) both \(b_i,d_i\) vanish. Here \(y\) and \(z\) denote the vertical planar coordinates of summands \(1\) and \(2\), so the matching equations are \(q_1(p,y)=q_2(p,z)\) with common horizontal gradient component \(p\).

**Claim.** Along all matched triples tending to the origin with \(D=d_1(p,y)+d_2(p,z)>0\),
\[
 \frac{(b_1(p,y)-b_2(p,z))^2}{D}\longrightarrow0. \tag{2}
\]
To prove this, first note that \(U_i(0,\cdot)\) is strictly convex. Its optimizing \(x\) remains in a fixed interior interval, and the chord between any two distinct optimizing pairs lies in the strict convexity region of \(f_i\); evaluating at that chord's midpoint gives strict convexity of the minimized function. Therefore the analytic function \(d_i(0,y)\) is not identically zero. It has a finite even vanishing order at the origin, with positive leading coefficient.

For any nonnegative smooth \(d_i\) on the rectangle, Taylor in the \(p\) direction on a smaller rectangle gives \(|\partial_p d_i|\le C\sqrt{d_i}\). To see this, use a uniform upper bound \(M>0\) on \(|\partial_{pp}d_i|\) and step in the direction opposite to \(\partial_p d_i\) a distance \(|\partial_p d_i|/M\); the step stays in the rectangle after shrinking about this zero of \(d_i\). The value at the new point is nonnegative, which gives the bound. In particular \(\sqrt{d_i}\) is locally uniformly Lipschitz in \(p\), by applying the derivative bound first to \(\sqrt{d_i+\eta}\) and letting \(\eta\downarrow0\). Since \(\partial_y b_i=\partial_p d_i\), the finite-order estimate on \(d_i(0,\cdot)\) also gives
\[
 |b_i(0,y)-b_i(0,0)|\le C|y|\sqrt{d_i(0,y)}. \tag{3}
\]
Indeed \(\sqrt{d_i(0,s)}\le C\sqrt{d_i(0,y)}\) for \(|s|\le|y|\) small.

If (2) fails, for some \(\varepsilon>0\) there are arbitrarily small triples satisfying the matching equality, \(D>0\), and \((b_1-b_2)^2>\varepsilon D\). This set is semianalytic, so the real-analytic curve-selection lemma supplies a real-analytic arc \((p(t),y(t),z(t))\), zero at \(t=0\), in this set for \(t>0\) small. (For the semianalytic version see [Łojasiewicz, *Basic Properties of Real Analytic and Semianalytic Germs*, §7.2](https://www.numdam.org/article/PSMIR_1986___4_29_0.pdf#page=13).) Let \(k\) be the vanishing order of \(D(t)\) and \(l\) that of \(b_1-b_2\). Then \(2l\le k\). Since the \(d_i\) are nonnegative on the arc, each has order at least \(k\), allowing order \(+\infty\). Differentiating the matching equality yields
\[
 (b_1-b_2)p'+d_1 y'-d_2 z'=0.
\]
If \(p\) is not identically zero, its order \(m\) consequently satisfies \(l+m-1\ge k\), because \(y',z'\) are analytic at zero. Thus \(m>k/2\); if \(p\equiv0\) the same next conclusion holds directly. We have \(p=o(\sqrt D)\). The Lipschitz bound for \(\sqrt{d_i}\) now gives \(\sqrt{d_1(0,y)},\sqrt{d_2(0,z)}=O(\sqrt D)\) along this arc. Finally, analyticity bounds the \(p\)-derivatives of \(b_i\), and (3) with \(b_1(0,0)=b_2(0,0)=0\) implies
\[
 |b_1(p,y)-b_2(p,z)|\le C|p|+
 C|y|\sqrt{d_1(0,y)}+C|z|\sqrt{d_2(0,z)}=o(\sqrt D),
\]
contrary to the bad-arc inequality. This proves (2).

## 3. Passage to the Hessian, including the singular locus

At a matched pair with \(D>0\), let \(v=y+z\) and solve the stationarity equation for \(y=y(p,v)\) by the implicit function theorem. Put \(L(p,v)=U_1(p,y)+U_2(p,v-y)\). Differentiating the stationarity equation and then the envelope gives
\[
 -L_{pp}=a_1+a_2+\frac{(b_1-b_2)^2}{D},\qquad
 L_{pv}=\frac{b_1d_2+b_2d_1}{D},\qquad
 L_{vv}=\frac{d_1d_2}{D}. \tag{4}
\]
For example, \(y_p=(b_2-b_1)/D\) and \(y_v=d_2/D\); all coefficients on the right are evaluated at the matching triple. The horizontal coordinate of the sum is \(x=X_1+X_2=-L_p\); by \(-L_{pp}>0\) the partial Legendre change is locally invertible. Since \(h(x,v)=px+L(p,v)\), the Hessian entries of \(h\) are
\[
 h_{xx}=\frac{1}{-L_{pp}},\qquad h_{xv}=\frac{L_{pv}}{-L_{pp}},\qquad
 h_{vv}=L_{vv}+\frac{L_{pv}^2}{-L_{pp}}.
\]
As a regular pair approaches the origin, (2)–(4) give convergence of this matrix to \(\operatorname{diag}((a_1(0,0)+a_2(0,0))^{-1},0)\).

The excluded triples with \(D=0\) produce a planar set of Lebesgue measure zero, so the convergence just proved controls the **weak** Hessian in essential supremum. Here are details that do not require a Lipschitz bound on the inverse gradient of \(h\). Since \(d_i(0,\cdot)\) has finite vanishing order, after shrinking the rectangle there is some fixed derivative in the second variable of \(d_i\) that is nonzero throughout. Rolle's theorem shows that for every \(p\) there are only finitely many roots of \(d_i(p,\cdot)\) in that rectangle. Thus the analytic set of triples \(d_1(p,y)=d_2(p,z)=0\) has finite fibers over \(p\). Stratify this germ into real-analytic submanifolds, using the standard semianalytic stratification theorem [Bierstone–Milman, Publ. Math. IHÉS 67 (1988), §2](https://www.numdam.org/item/PMIHES_1988__67__5_0.pdf#page=11). No stratum can have dimension at least two: a point of rank one for projection to \(p\) would give a positive-dimensional local fiber by the submersion theorem, while rank zero everywhere makes \(p\) locally constant on the stratum. Consequently the image under the analytic map \((p,y,z)\mapsto(X_1(p,y)+X_2(p,z),y+z)\) is a countable union of images of smooth curves and points, hence planar-null. This covers the exceptional set of matched triples, which is a subset.

We have now proved in every Hessian-rank case that at each point \(w_0\) the weak Hessian approaches a matrix \(H_0\) in essential supremum as \(w\to w_0\). To conclude without overlooking singular points, fix \(\eta>0\), take a sufficiently small ball where \(\|D^2h-H_0\|\le\eta\) a.e., and mollify \(\nabla h-H_0 w\). The mollifications are \(\eta\)-Lipschitz on a smaller ball by the derivative bound, so the original continuous map is also \(\eta\)-Lipschitz there. Sending \(\eta\) to zero proves differentiability of \(\nabla h\) at \(w_0\) with derivative \(H_0\). Applying this at every center gives existence everywhere, and the same Lipschitz comparison then bounds the already-existing derivatives at all neighboring points by \(\eta\) from \(H_0\). They are therefore continuous. This proves \(h\in C^2\) and the stated result for the entire boundary.

**Scope and method.** The analytic hypotheses enter precisely in finite order of the transverse curvature and analytic selection of a hypothetical bad branch. There is no argument here for arbitrary smooth rank-one matching, or for rank-two matching in three tangential coordinates: in the latter case the single scalar \(p\) in the order comparison becomes a vector and separate components can cancel. Targeted searches for the literal three-dimensional case and under analytic infimal-convolution regularity located the sources above, but no previous proof of this fixed-pair \(C^2\) statement. The original authors' local Hessian-sum criterion already resolves all of the nondegenerate strata; (2) resolves the stratum it does not cover.