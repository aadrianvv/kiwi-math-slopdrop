# The three-dimensional Minkowski-sum theorem for tame \(C^4\) boundaries

**Theorem.** Let \(A,B\subset\mathbb R^3\) be compact strictly convex bodies with nonempty interiors and \(C^4\) boundaries. Suppose their boundaries (or, locally, each pair of bottom charts at matching supporting normals) are definable with real parameters in a common o-minimal expansion of the ordered real field. Then \(A+B\) has \(C^2\) boundary at the corresponding points, and globally if the local assumption holds at every pair. No polynomial-boundedness assumption is imposed; this includes \(\mathbb R_{\mathrm{an},\exp}\) and permits infinite-order flat curvature.

This companion strengthens the [analytic fixed-pair result](kiselman-three-dimensional-analytic-minkowski.md) answering the [Krantz–Parks 1991, p. 355](https://doi.org/10.4153/CJM-1991-020-7) and [Kiselman 1992, p. 355](https://doi.org/10.2996/kmj/1138039654) question. Strict convexity is an explicit assumption here; for analytic compact bodies it was automatic. See [van den Dries, *Tame Topology and O-minimal Structures* (1998), Chs. 3, 6, 7](https://doi.org/10.1017/CBO9780511525919) for the monotonicity, curve selection, dimension and smooth-cell facts used below. No rank or novelty claim beyond this distinct scope is intended.

## 1. The two changes to the analytic proof

Use the same local lower graphs and notation as in the analytic theorem. Compactness and strict convexity give unique continuous interior minimizers; convexity and the second-difference bound give \(h\in C^{1,1}\). If either summand Hessian vanishes at the matching point, the weak Hessian tends to zero by the upper bound from that summand. If the sum of the two Hessians is positive definite, the ordinary \(C^3\) implicit function theorem gives a \(C^2\) sum graph. Thus treat a pair of nonzero rank-one Hessians with the same kernel, using \(x\) in their common nondegenerate direction.

Writing \(X_i(p,y)\) for the solution of \(f_{i,x}(X_i,y)=p\), let \(U_i=f_i(X_i,y)-pX_i\) and \(q_i=U_{i,y}, b_i=U_{i,py}, d_i=U_{i,yy}\). The inverse \(X_i\) is initially \(C^3\); the identities \(U_{i,p}=-X_i\), \(U_{i,y}=f_{i,y}(X_i,y)\) give \(U_i\in C^4\). These functions and derivatives are definable by implicit uniqueness and the first-order characterization of derivatives. The matching equations are \(q_1(p,y)=q_2(p,z)\); \(d_i\ge0\), and \(b_i,d_i\) vanish at the centered rank-one pair.

Taylor's inequality for nonnegative \(d_i\in C^2\) gives \(|\partial_p d_i|\le C\sqrt{d_i}\) on a sufficiently small rectangle, as in the analytic proof. Hence \(\sqrt{d_i}\) is Lipschitz in \(p\), by differentiating \(\sqrt{d_i+\eta}\) and taking \(\eta\downarrow0\). To bound \(b_i(0,y)-b_i(0,0)\), finite order is unnecessary: separately on either side of \(y=0\), the continuous nonnegative definable function \(d_i(0,y)\), which tends to zero there, is monotone nondecreasing as \(|y|\) increases after shrinking the interval. This is definable monotonicity (a constant interval is harmless). Since \(\partial_y b_i=\partial_p d_i\), integrating on the *same-side* segment from \(0\) to \(y\) gives
\[
 |b_i(0,y)-b_i(0,0)|\le C|y|\sqrt{d_i(0,y)}. \tag{1}
\]

Suppose there are arbitrarily small matching triples with \(D=d_1(p,y)+d_2(p,z)>0\) and \((b_1-b_2)^2>\varepsilon D\) for some fixed \(\varepsilon>0\). By definable curve selection this occurs along a definable arc \((p(t),y(t),z(t))\to0\), \(t>0\); one-variable smooth cell decomposition gives \(C^1\) coordinates after restriction to a shorter punctured interval. The functions \(D(t),y(t),z(t)\) are each eventually monotone or constant, and \(D(t)>0\) tends to zero, so \(D\) is increasing there. Differentiating the matching relation gives
\[
 |p'(t)|\le \varepsilon^{-1/2}\sqrt{D(t)}\bigl(|y'(t)|+|z'(t)|\bigr).
\]
Integrate first from \(s>0\) to \(t>s\), bound \(\sqrt{D(u)}\le\sqrt{D(t)}\), and use the monotonicity of \(y,z\) to replace integrals of their absolute derivatives by endpoint differences. Taking \(s\downarrow0\) yields
\[
 |p(t)|\le\varepsilon^{-1/2}\sqrt{D(t)}(|y(t)|+|z(t)|)=o(\sqrt{D(t)}).
\]
The \(p\)-Lipschitz bounds for the square roots therefore yield \(\sqrt{d_1(0,y)},\sqrt{d_2(0,z)}=O(\sqrt D)\) along the arc. Using (1) and the bounded \(p\)-derivatives of \(b_i\) gives \(b_1-b_2=o(\sqrt D)\), a contradiction. Thus the matching ratio \((b_1-b_2)^2/D\) tends to zero at every centered common-rank-one pair, with no order-of-vanishing bound.

## 2. Singular locus and passage to the graph

For each small fixed \(p\), \(U_i(p,\cdot)\) is strictly convex: use the strictly convex chord between the optimizing pairs for \(f_i(x,y)-p x\) at two distinct \(y\)'s. Thus \(d_i(p,\cdot)\) cannot vanish on any interval, and definability gives finitely many zeros in the fixed chart interval. The definable locus \(d_1(p,y)=d_2(p,z)=0\) has finite fibers over \(p\) and dimension at most one by cell decomposition. Its image under \((p,y,z)\mapsto(X_1(p,y)+X_2(p,z),y+z)\) still has dimension at most one, so is planar-null (apply \(C^1\) cell decomposition). This avoids presupposing any Lipschitz regularity of the inverse gradient of the sum.

On \(D>0\), the local reduction \(L(p,v)=U_1(p,y)+U_2(p,v-y)\) with \(q_1=q_2\) gives the same exact Hessian formulas as in the analytic proof:
\[
 -L_{pp}=-U_{1,pp}-U_{2,pp}+\frac{(b_1-b_2)^2}{D},\quad
 L_{pv}=\frac{b_1d_2+b_2d_1}{D},\quad L_{vv}=\frac{d_1d_2}{D}.
\]
The sum graph is \(h=px+L\) with \(x=-L_p\), so its Hessian has entries \(1/(-L_{pp}),\,L_{pv}/(-L_{pp}),\,L_{vv}+L_{pv}^2/(-L_{pp})\). The first tends to the harmonic parallel sum of the positive horizontal curvatures and the other two to zero. Since the exceptional image is planar-null, this is convergence of the weak Hessian in essential supremum near the point. At a recentered boundary pair, smooth graph-coordinate changes induce the same second differentiability for the fixed chart via local regraphing; in particular the preceding rank arguments apply at every center of the chart. The mollification argument from the analytic proof now applies verbatim: if \(\|D^2h-H\|\le\delta\) a.e. near a center, then \(\nabla h-Hw\) is \(\delta\)-Lipschitz on a smaller ball. This gives differentiability at every center and continuity of the resulting derivatives. It proves the theorem.

**Optional regularity consequence.** For a fixed pair in a polynomially bounded structure, \(h\) is locally definable by the compact chart minimization and its now continuous second derivatives are definable via limits. On a compact subchart their modulus of continuity \(\omega(r)\) is definable and tends to zero. Either it is locally zero, or it is eventually strictly increasing and \(1/\omega^{-1}(1/t)\) is bounded by a power of \(t\) by polynomial boundedness. This implies \(\omega(r)\le C r^\alpha\) for some \(\alpha>0\). In particular the fixed analytic pair is \(C^{2,\alpha}\) for some pair-dependent \(\alpha\), by precompact analytic charts, local subanalyticity and a finite cover of the compact boundary. No uniform exponent for all pairs is asserted.