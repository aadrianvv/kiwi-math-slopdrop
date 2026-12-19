# Generic local determination from central-section boundary areas

## Statement and source scope

For \(n\ge3\), write \(P_k(\rho)(E)\) for the \((k-1)\)-dimensional boundary area of the central section with positive even radial function \(\rho|_{E\cap S^{n-1}}\), where \(E\in G(n,k)\) and \(2\le k\le n-1\). There is an **open dense subset of the smooth, origin-symmetric, positively curved convex bodies**, in the smooth topology, with the following simultaneous local uniqueness property for every k. Each base body in that subset has a \(C^s\) radial neighborhood, for a fixed sufficiently large integer \(s=s(n)\), on which equality of all these k-section boundary areas for just one fixed k implies equality of the bodies. More strongly, the data can first be averaged over the k-planes within each given hyperplane, and there is a uniform local stability inequality (6) for the averaged data.

The Euclidean ball itself has this finite-neighborhood uniqueness property among even \(C^s\) star bodies. Along the polar Minkowski segment from a ball to *any* smooth positively curved origin-symmetric convex body, the conclusion holds away from at most finitely many parameter values, simultaneously for all k. The segment may include non-spatially-analytic bodies; only its scalar parameter is taken analytically. Neither global injectivity nor uniqueness in the full class of continuous star bodies is claimed.

The case \(n=3,k=2\) concerns [Gardner, *Geometric Tomography*, 1995 Problem 7.5 / 2006 Problem 7.6](https://www.math.ualberta.ca/~vladyaskin/papers/Perimeters.pdf#page=1), and the star-body formulation is explicit in [AIM 2010 Problem 20](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=3). [Anamaria Rusu's 2008 thesis, Chapter 1](https://people.math.sc.edu/howard/Theses/rusu.pdf#page=6) rules out analytic one-parameter deformations with the ball's data; that does not imply a finite \(C^s\) neighborhood for pairs or generic local uniqueness at nonballs. Howard–Nazarov–Ryabogin–Zvavitch treated the ball-comparator case for \(C^1\) origin-symmetric star bodies of revolution, as reported by Yaskin, and [Yaskin](https://www.math.ualberta.ca/~vladyaskin/papers/Perimeters.pdf) proved the polytope case; [Ryabogin–Yaskin Theorem 2.4](https://www.math.kent.edu/~ryabogin/RYversion4.pdf) gives non-symmetric counterexamples. We found no directly equivalent generic local result in targeted searches. The analytic-Fredholm method for generic weighted Radon transforms has antecedents, e.g. [Homan–Zhou](https://arxiv.org/abs/1502.06510); their ambient generic-weight theorem does not show genericity within the constrained weights from convex bodies or prove nonlinear local uniqueness under this data.

## 1. Exact secant and reduction to a weighted projective Funk transform

Let \(\nabla_E,\operatorname{div}_E\) be the round operations on \(S^{n-1}\cap E\), whose dimension is \(k-1\). Radial graph area gives
\[
 P_k(\rho)(E)=\int_{S^{n-1}\cap E}\rho^{k-2}(\rho^2+|\nabla_E\rho|^2)^{1/2}\,dS_E .
\]
For \(f=\rho_1-\rho_0\) put \(r=\rho_0+t f\), and define the differential weight
\[
 w_k(r;E,u)
 =\partial_a L_k(r,\nabla_Er)-\operatorname{div}_E\partial_b L_k(r,\nabla_Er),
 \qquad L_k(a,b)=a^{k-2}\sqrt{a^2+|b|^2}.
\]
Thus exact differentiation along the positive segment and spherical integration by parts give
\[
 P_k(\rho_1)(E)-P_k(\rho_0)(E)=
 \int_{S^{n-1}\cap E}\left[\int_0^1 w_k(\rho_0+t f;E,u)\,dt\right] f(u)\,dS_E .
 \tag{1}
\]
The weight is an explicit smooth expression in the radial two-jet (analytic in its finite-dimensional jet arguments wherever \(r>0\)). On each smooth positively curved section it is strictly positive: writing \(H_E\) for the sum of principal curvatures of the section boundary, the first variation of area under normal velocity gives the identity
\[
 w_k(r;E,u)= r(u)^{k-1} H_E(r(u)u)>0.
 \tag{2}
\]
Indeed the radial displacement has normal component \(f r/\sqrt{r^2+|\nabla_E r|^2}\), canceling the denominator against the area element. Positively curved ambient convex bodies have positively curved central sections: for a unit tangent to the central section the curvature component in its own normal is the ambient normal curvature divided by the positive length of the ambient normal's projection to E. The projection is nonzero since the ambient normal has positive dot product with the radial vector in E. At the unit ball (2) reads \(w_k=k-1\).

Write \(\overline{P}_k(\rho)([v])\) for the Haar probability average of \(P_k(\rho)(E)\) over \(E\in G(v^\perp,k)\); if \(k=n-1\) this does nothing. Disintegrate the probability law of \(E\) and a uniform \(u\) on \(S^{n-1}\cap E\). By rotational invariance in \(v^\perp\), \(u\) is uniform there and, conditional on \(u\), \(E\) is uniform within its fiber subject to \(u\in E\subset v^\perp\). Consequently
\[
 D\overline{P}_k(r)f=T_{W_k(r)}f,\qquad
 T_W f([v])=\int_{S^{n-1}\cap v^\perp} W([v],[u]) f([u])\,dS_{v^\perp}(u).
 \tag{3}
\]
Here \(W_k(r)\) is the corresponding fiber average of \(w_k\) multiplied by \(|S^{k-1}|/|S^{n-2}|\). It is separately even on lifting either variable, smooth, and positive at a smoothly positively curved body. The fiber average is bounded on each \(C^N\) space: locally identify the fibers by smooth orthogonal frames taking the base normal and radial line to fixed coordinate lines and differentiate under the integral with a fixed Haar measure. Thus \(W_k(r)\) depends continuously on \(r\) in \(C^{N+2}\) with values in \(C^N\) of the incidence manifold. Averaging (1) gives the same formula as (3) for the data difference, with weight \(\int_0^1 W_k(\rho_0+t f)\,dt\).

## 2. Fredholm property and operator control in finite differentiability

Put \(m=n-1\), \(\alpha=(m-1)/2\), and work on \(M=\mathbb RP^m\) (even functions on the sphere). The unweighted Funk transform \(R=T_1\) is an isomorphism \(L^2(M)\to H^\alpha(M)\): for degree \(2j\) its eigenvalue is a nonzero dimension constant times \(C_{2j}^{(m-1)/2}(0)/C_{2j}^{(m-1)/2}(1)\), of magnitude \(\asymp(1+j)^{-\alpha}\) by the Gegenbauer gamma formulas. All Sobolev spaces below are on this fixed compact M.

For smooth W, \(T_W\) is a Fourier integral operator with local kernel \(W\delta(u\cdot v)\) times smooth nonvanishing chart/density factors. Its real canonical relation is
\[
 \big\{([v],a u;\,[u],-a v): u\cdot v=0,\ a\ne0\big\},
\]
using unit representatives and the corresponding cotangent identifications. It is a canonical graph on the projective space: for a nonzero source covector at \([u]\), the line \([v]\) is the line of that covector; choosing the opposite unit representative changes the target covector sign as requisite for the same projective cotangent point. The redundant sphere antipodal choices are not distinct branches on M. The phase \(a(u\cdot v)\) has one phase variable, amplitude of order zero, hence operator order \((1-m)/2=-\alpha\). For nowhere-zero W it is elliptic, so the standard elliptic canonical-graph parametrix gives Fredholmness \(L^2\to H^\alpha\), or equivalently Fredholmness of \(R^{-1}T_W\) on \(L^2\). This only uses the usual smooth Fourier integral calculus. In particular at the constant ball weight this operator is a nonzero scalar multiple of the identity.

We also need the quantitative **difference** bound at finite regularity:
\[
 \|T_{W_1}-T_{W_0}\|_{L^2\to H^\alpha}
 \le C_n\|W_1-W_0\|_{C^N(\{([v],[u]):u\perp v\})}
 \tag{4}
\]
for a fixed large \(N=N(n)\). Here is an elementary verification. Extend the weight difference from the smooth compact incidence to \(M\times M\) by a tubular projection and cutoff, boundedly in \(C^N\). Expand the extension in products of spherical harmonic eigenfunctions (even degrees on each factor). Repeated Laplace integration by parts bounds the coefficient at degrees \(j,\ell\) by \(C\|W_1-W_0\|_{C^{4b}}(1+j)^{-2b}(1+\ell)^{-2b}\) for any integer b with \(4b\le N\). For one separated term \(a(v)b(u)\) the operator is \(M_a R M_b\), with norm bounded by a constant times \(\|a\|_{C^{\lceil\alpha\rceil}}\|b\|_\infty\), by the Sobolev multiplier bound and the isomorphism of R. The multiplicities of degree j are \(O((1+j)^{m-1})\), and Sobolev embedding bounds the required norms of L²-normalized harmonics by fixed powers of \(1+j\) (e.g. power \(m+1+\lceil\alpha\rceil\) suffices for both). Taking \(b=4m+4,\ N=4b\) makes the series absolutely summable in operator norm and in sup norm of the kernel weights. This proves (4), including the continuous extension to \(C^N\) weights.

## 3. Generic invertibility in the convex-body family and true local stability

Take any smooth positively curved origin-symmetric convex body \(K\), and put \(h=1/\rho_K=h_{K^\circ}\). Its polar is also smooth and positively curved: the outward Gauss map is a smooth diffeomorphism and radial projection is transverse, so the dual normal/radial correspondence is smooth with nonsingular differential. In particular \(D_S^2h+hI\) is positive definite. The path
\[
 h_z=(1-z)+zh,\qquad \rho_z=1/h_z
 \tag{5}
\]
stays in this class for real \(z\in[0,1]\), since \(h_z\) is the support of the polar Minkowski segment and \(D_S^2h_z+h_zI\) is its positive combination. Therefore each real \(W_k(\rho_z)\) is strictly positive. Formula (1)'s weight is analytic in the positive radial jets: extend the real squared gradient as its complex bilinear square and take the branch of the square root positive on the real segment. Since \(h_z\) and each \(r^2+|\nabla_Er|^2\) stay uniformly away from zero there, this extends to a sufficiently thin connected complex neighborhood of \([0,1]\), holomorphically in \(C^N\) for every fixed N, with W smooth spatially at each z. Compactness and positivity on the real segment let us shrink the complex neighborhood so the averaged weights are nowhere zero throughout. The operators \(R^{-1}T_{W_k(\rho_z)}\) are then an operator-norm holomorphic Fredholm family by (4) and ellipticity. Their index is zero by connectedness and invertibility at \(z=0\). The analytic Fredholm theorem (equivalently, local finite-dimensional Schur complements for a holomorphic Fredholm family invertible at one point) leaves only isolated noninvertibility parameters, hence finitely many on the compact segment. Intersect over the finitely many k. Letting \(z\uparrow1\) through good values gives density in smooth topology. Openness of the good set follows from (4) and the \(C^{N+2}\) dependence in (3).

Finally fix a good base radius \(\rho_*\). By (4) there is a \(C^{N+2}\) neighborhood such that for any two radii \(\rho_0,\rho_1\) therein, the averaged secant weight in (1)–(3) gives an operator \(R^{-1}T_W\) within \(1/(2\|(R^{-1}T_{W_k(\rho_*)})^{-1}\|)\) in norm of the invertible base operator. Take a convex \(C^{N+2}\) ball of positive radii so that the entire radial segment used in (1) stays in this neighborhood. This **radial secant** need not be the same as (5), and formula (1) in any case only needs positivity of the radial profile, not convexity along it. A Neumann-series inverse gives the promised stability:
\[
 \|\rho_1-\rho_0\|_{L^2(M)}
 \le C_{\rho_*,k}\ \|\overline P_k(\rho_1)-\overline P_k(\rho_0)\|_{H^\alpha(M)} .
 \tag{6}
\]
The estimate holds for arbitrary even \(C^{N+2}\) positive radial profiles in the stated neighborhood, not just paths analytic in a parameter. Equality of full section data or of averaged data forces equality of the continuous profiles. This completes the stated local and generic claims.

## Optional consequence: actual ball neighborhoods for Rusu's general integrals

For the order-two rotationally invariant integrals in [Rusu §2.3 Theorem 29](https://people.math.sc.edu/howard/Theses/rusu.pdf), assume the jet integrand is smooth in a neighborhood of the ball jet, with nonzero derivative under dilation as required there. Use the same fiber average. The secant argument differentiates the integrand in its value, gradient and Hessian slots and integrates by parts zero, one and two times respectively. Its scalar weight now depends on a radial four-jet, continuously from \(C^{N+4}\) to \(C^N\). At the ball it is a nonzero constant: the first variation in the constant direction is nonzero by assumption, and the weight is constant on each equator by rotational invariance. Thus (4) and the same secant argument give full local uniqueness and the analog of (6) in a \(C^{N+4}\) ball neighborhood for this class, not only the analytic-path result. No generic conclusion is asserted for arbitrary invariant integrands whose weights can vanish away from the ball.