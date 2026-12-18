# The exact-distance cross-avoidance perimeter limit on closed manifolds

Research companion, 18 December 2026. This extends the [spherical first-order theorem](decorte-pikhurko-antipodal-first-order.md) to the hard cross-avoidance functional on a general closed connected smooth Riemannian manifold \(M\) of dimension \(s\ge2\). Write \(\mu=\operatorname{vol}/\operatorname{vol}(M)\), \(d\) for its geodesic distance, and \(\operatorname{Per}_M\) for its normalized distributional perimeter. A pair is admissible at \(\epsilon\) when it has measurable representatives \(A,B\) such that \(d(a,b)\ne\epsilon\) for every \(a\in A,b\in B\). The forbidden set is the one exact distance, not an interval.

**Theorem.** The functionals
\[
  \mathcal F_\epsilon(A,B)=\epsilon^{-1}(1-\mu(A)-\mu(B))
\]
on admissible pairs, with \(+\infty\) otherwise, have \(\Gamma\)-limit in \(L^1(\mu)^2\) equal to \(\operatorname{Per}_M(A)\) if \(B=A^c\) a.e., and \(+\infty\) otherwise. Sequences of bounded cost along \(\epsilon\to0\) are sequentially relatively compact in this topology. The fixed-mass infimum at \(\mu(A)=p\in(0,1)\) converges to the normalized isoperimetric profile \(I_M(p)\). Consequently asymptotic minimizers approach the compact family of isoperimetric sets of measure \(p\), alongside their complements. This statement concerns cross-avoidance only, and makes no additional assertion with the constraint \(B=-A\) or any fixed isometry replacing the antipodal map. In dimension one the compactness and fixed-mass limit fail in general.

For primary background, [Lessa–Oliveira](https://arxiv.org/abs/2003.07255) study endpoint maps and transition densities of geodesic random walks, in particular odd-power fold maps under nonpositive curvature. Below the needed quantitative two-step annular domination is proved directly, without curvature assumptions. The use of exact-distance individual shifts for the sharp coefficient is as in the spherical companion, not a conclusion from direction averaging.

## 1. A uniform two-step local lower bound

For \(\epsilon<\operatorname{inj}(M)/3\), let \(T_\epsilon f(x)\) average \(f(\exp_x(\epsilon u))\) over uniform unit tangent vectors \(u\) at \(x\). This is not in general the uniform induced area measure on the geodesic sphere. The canonical measure \(d\mu(x)d\omega_x(u)\) on the unit tangent bundle is geodesic-flow invariant by Liouville's theorem (in cotangent variables it is the polar energy-shell disintegration of Hamiltonian volume). Since it projects to \(\mu\), the Markov operator \(T_\epsilon\) preserves integrals and is an \(L^1\) contraction.

For some \(c>0\) and all sufficiently small \(\epsilon\), the two-step transition starting at every \(x\) dominates
\[
     c\epsilon^{-s}{\bf1}_{\{\epsilon/4\le d(x,y)\le3\epsilon/4\}}\,d\mu(y).
 \tag{1}
\]
To prove this, identify \(T_xM\) with \(\mathbb R^s\) by a local orthonormal frame. Given independent unit vectors \(u,v\), the second direction is the parallel transport of \(v\) along the first geodesic step. In rescaled normal coordinates at \(x\) the endpoint map is
\[
 P_{x,\epsilon}(u,v)=\epsilon^{-1}\exp_x^{-1}\!
       \left(\exp_{\exp_x(\epsilon u)}
                     \big(\epsilon\,\mathrm{PT}_{x\to\exp_x(\epsilon u)}v\big)\right).
\]
Before division by \(\epsilon\) the expression is smooth for small \(\epsilon\) of either sign, vanishes at zero, and has \(\epsilon\)-derivative \(u+v\) there. Thus \(P_{x,\epsilon}\to P_0(u,v)=u+v\) in \(C^1\), uniformly in a finite collection of orthonormal-frame charts on the compact manifold.

For any fixed \(z\) with \(1/4\le |z|\le3/4\), find nonparallel \(u,v\in S^{s-1}\) with \(u+v=z\) by taking equal and opposite perpendicular components about \(z/2\). The differential of \(P_0\) there is surjective since \(u^\perp+v^\perp=\mathbb R^s\). Select \(s\) angular chart variables with invertible Jacobian minor, retaining the other \(s-2\) variables in a small fixed box (none if \(s=2\)). On a small ball in the selected variables, the differential in those variables is uniformly close to the chosen invertible matrix and the center images close to \(z\) for all values of the other variables in the box. The uniform inverse function theorem then gives a fixed neighborhood of \(z\) lying in the image for every such value of the other variables and for every small \(\epsilon\) and all \(x\). The absolute selected-variable Jacobian is uniformly bounded above there; the product angular densities are bounded below on the chart. Changing variables in the selected variables and integrating the others gives a positive lower density on that fixed target neighborhood. Take a finite cover of the compact target annulus (partition measurable target sets among the covering neighborhoods if necessary) and use the bounded normal-coordinate volume Jacobian of the inverse rescaling. This proves (1) with the \(\epsilon^{-s}\) factor and all constants uniform in \(x\).

## 2. Compactness and sharp liminf

Pass to Borel subsets of full measure in admissible representatives and set \(f=1_A\), \(g=1_B\), \(\Delta=1-\mu(A)-\mu(B)\). Exactly as in the spherical proof, the errors \(1-g-T_\epsilon f\) and \(1-f-T_\epsilon g\) are nonnegative with common integral \(\Delta\), and \(\|T_\epsilon^2 f-f\|_1\le2\Delta\). For an indicator the latter is the integral of the absolute pointwise difference against the two-step kernel. By (1) it bounds the corresponding normalized annular difference integral.

Choose a fixed nonnegative smooth radial cutoff supported strictly inside the annular radii of (1), and use the smoothing kernel
\(k_\epsilon(x,y)=\chi(d(x,y)/\epsilon)/Z_\epsilon(x)\), where \(Z_\epsilon(x)\) normalizes the integral in \(y\). Normal coordinates give \(Z_\epsilon\asymp\epsilon^s\) uniformly; \(|\nabla_x Z_\epsilon|\lesssim\epsilon^{s-1}\) follows by differentiation of the smooth off-diagonal cutoff in the injectivity regime. Hence \(|k_\epsilon|\lesssim\epsilon^{-s}\), \(|\nabla_x k_\epsilon|\lesssim\epsilon^{-s-1}\), with both supported inside the dominated annulus. Subtract the value \(f(x)\) in the differentiated integral using the normalization. The smoothing is \(O(\Delta)\) from \(f\) in \(L^1\), and has variation \(O(\Delta/\epsilon)\). BV compactness on the compact manifold proves the claimed sequential convergence of a subsequence when \(\Delta=O(\epsilon)\). Since \(T_\epsilon\) approximates the identity strongly on each fixed \(L^1\) function (first on continuous functions, then use contraction) and the errors vanish, any such limit is \((1_{A_0},1_{A_0^c})\).

For clarity the sharp coefficient does not use (1). Fix a smooth partition of unity \(\psi_j\) in tangent charts, and smooth \(V_j\) of unit length near \(\operatorname{supp}\psi_j\), with a global cutoff extension. The maps \(x\mapsto\exp_x(\pm\epsilon V_j(x))\) are global diffeomorphisms for small \(\epsilon\): they are local diffeomorphisms near the identity, and the homotopy to the identity makes the covering have one sheet (equivalently, it induces a surjection on the fundamental group, even without orientability). On each support these two points lie at the exact forbidden distance, so, writing \(f^\pm=f\circ\exp_x(\pm\epsilon V_j(x))\),
\(2(1-g)-f^+-f^-\ge |f^+-f^-|\).
After multiplying by \(\psi_j\) and integrating, the two Jacobian corrections cancel to order \(\epsilon^2\). Indeed the pushed density of a fixed smooth \(\psi\,d\mu\) is \(\psi\mp\epsilon\,\operatorname{div}(\psi V_j)+O(\epsilon^2)\) by the inverse-Jacobian formula. Consequently every converging bounded sequence satisfies
\[
       \liminf_{\epsilon\to0}\Delta/\epsilon
          \ge \sum_j\int\psi_j\,|V_j\cdot D1_{A_0}|.
\]
Here the difference quotient \((f^+-f^-)/(2\epsilon)\) tends distributionally to \(V_j\cdot D1_{A_0}\) by the same pushed-density calculation and strong \(L^1\) convergence. Testing against smooth densities bounded by \(\psi_j\) gives the weighted variation bound. Approximate any smooth field of norm at most one on sufficiently small charts by a locally unit field times a constant in \([0,1]\); the last display then bounds its pairing with \(D1_{A_0}\) up to arbitrarily small uniform error times the perimeter. Taking the supremum gives the full \(\operatorname{Per}_M(A_0)\), with coefficient one.

## 3. Recovery and exact volume

For smooth \(A_0\), use \(A=A_0\) and \(B=\{d(x,A_0)>\epsilon\}\). The smooth one-sided tube formula gives the coefficient \(\operatorname{Per}_M(A_0)\). For arbitrary finite perimeter use strict smooth approximation and diagonal selection. For a fixed mass \(p\), approximants to any nontrivial finite-perimeter set can be chosen of exactly that mass: choose one smooth field \(X\) with \(\int_{A_0}\operatorname{div}X\ne0\) (otherwise \(D1_{A_0}=0\), impossible on a connected manifold for \(0<p<1\)). The volume derivative of its flow on the approximating sets is bounded away from zero uniformly on a small interval about zero, by their \(L^1\) convergence and smooth Jacobians. Apply times tending to zero to adjust each volume exactly; uniform surface Jacobians \(1+o(1)\) preserve convergence of perimeters. This is the usual volume-fixing argument, cf. [Ritoré, *The isoperimetric profile of compact manifolds*, §1.2](https://wpd.ugr.es/~ritore/wordpress/wp-content/uploads/2024/08/curso_sevilla.pdf#page=3). Existence of isoperimetric sets and compactness of their family at fixed \(p\) follow by the compact BV direct method. The liminf and tube recovery now give the fixed-mass and asymptotic-minimizer conclusions.

For a dimension-one obstruction, on the circle of length one take \(\epsilon=1/m\). If \(A\) is periodic under rotation by \(1/m\), then \(B=A^c\) is admissible, since the only points at distance \(1/m\) from a point of \(A\) are its two neighboring translates (take \(m\ge3\)). In each cell let \(A\) occupy its first fraction \(p\). The cost is zero while the indicators converge weakly to the constant \(p\), with no strongly convergent subsequence.