# Local recovery from every central-section intrinsic volume, at the ball and generically

Fix \(2\le k<d\), \(1\le j\le k\), and write
\[
\mathcal V_{k,j}(r)(E)=V_j(K_r\cap E),\qquad E\in G(d,k).
\]
Here \(K_r\) is the origin-symmetric convex body of even radial function \(r>0\), and \(V_j\) is normalized by Steiner's formula in dimension \(k\).

**Theorem.** There is a relatively open dense set of origin-symmetric \(C^2\) positively curved bodies, in the \(C^2\) radial topology, with the following property. For each reference radial function \(r_*\) in the set, there is a \(W^{2,\infty}\) radial neighborhood of \(r_*\) on which, for every pair of even radial functions \(r,s\),
\[
 c_*\|r-s\|_{L^2(S^{d-1})}\le
 \|\mathcal V_{k,j}(r)-\mathcal V_{k,j}(s)\|_{H^{(k-1)/2}(G(d,k))}
 \le C_*\|r-s\|_{L^2(S^{d-1})}. \tag{1}
\]
Every positively curved reference has \(r_*^{-1}\) with positive definite spherical support Hessian. We choose the neighborhood small enough that its star bodies are convex. The ball belongs to this set; for it the constants and neighborhood are dimension-dependent. For every smooth positively curved \(K\), the entire polar-support segment
\[
 h_t=(1-t)+t h_{K^\circ},\qquad r_t=h_t^{-1},\qquad 0\le t\le1
 \tag{2}
\]
belongs to this set apart from finitely many \(t\) (possibly including \(t=1\)). All assertions can hold simultaneously for the finitely many \(k,j\) in a fixed dimension. This is local recovery for arbitrary pairs at these reference bodies; not global recovery, including for the reference bodies themselves against arbitrary distant competitors. For \(j=k\) global recovery is already classical and not new.

## 1. The exact intrinsic-volume derivative and the \(C^{1,1}\) estimate

Let \(q=k-1\), \(v\) be a unit vector in \(E\), \(p=\nabla_{S(E)}r(v)\), \(H=\nabla^2_{S(E)}r(v)\), and \(\beta=(r^2+p\cdot p)^{1/2}\). On the tangent \(q\)-plane the radial graph \(X(v)=rv\) has metric \(G_r=r^2I+pp^{\mathsf T}\), positive-sign second form \(b_r=(r^2I+2pp^{\mathsf T}-rH)/\beta\), outward normal \((rv-p)/\beta\), area density \(r^{q-1}\beta\), and Weingarten matrix \(S_r=G_r^{-1}b_r\). These formulas follow by differentiating \(rv\) in a geodesic frame at \(v\) and taking its first inner products and its negative second inner products with the outward normal. The eigenvalues of \(S_r\) are the principal curvatures. In particular \(r^2I+2pp^{\mathsf T}-rH=r^3(\nabla^2(1/r)+(1/r)I)\) on the tangent plane, explaining the positive-curvature criterion and its stability in the specified norm.

For a smooth radial variation \(f\), the normal speed is \(fr/\beta\). Let \(\kappa_\ell\) be the volume of the Euclidean unit \(\ell\)-ball, \(\kappa_0=1\). Taking the volume derivative after a parallel offset \(\varepsilon B_E\) multiplies the base area density by \(\det(I+\varepsilon S_r)\), while retaining the same normal speed. Indeed the support functions of the offset and base body differ by the constant \(\varepsilon\), so their time derivatives at a fixed normal agree and each equals the normal speed. The offset parametrization \(X+\varepsilon N\) gives the Jacobian. Thus comparing the coefficient of \(\varepsilon^{k-j}\) in Steiner's formula gives
\[
 D\mathcal V_{k,j}(r)f(E)
 =\int_{\mathbb{RP}(E)} B_r(E,v) f(v)\,d\sigma_E(v),\quad
 B_r=\frac{|S^q|}{\kappa_{k-j}}\,r^q\,\sigma_{k-j}(S_r), \tag{3}
\]
where \(d\sigma_E\) is normalized probability measure and \(\sigma_\ell\) is the elementary symmetric polynomial, \(\sigma_0=1\). The expressions are even in \(v\), so the sphere or projective probability integral is the same. At \(r=1\), the weight is the positive constant \(b_0=|S^q|\binom q{k-j}/\kappa_{k-j}\).

To extend (3) off \(v\in E\), set \(P=(I-vv^{\mathsf T})\Pi_E(I-vv^{\mathsf T})\), \(p=P\nabla r(v)\), \(H=P(\nabla^2r(v))P\) (ambient matrix extension by zero radially). On incidence \(P\) is projection onto \(E\cap v^\perp\); restrictions have the stated jet by total geodesicity. Use the formula
\[
 S_r=r^{-2}\left(P-\frac{pp^{\mathsf T}}{\beta^2}\right)
       \frac{r^2P+2pp^{\mathsf T}-rH}{\beta}
\]
and take \(\sigma_\ell\) as the coefficient of degree \(\ell\) in \(\det(I+zS_r)\) in the ambient matrix. On incidence the extra eigenvalues are zero. Off incidence the real denominator is still \(\beta\ge r\). As a result, for every fixed finite \(N\), near any positive reference two-jet field,
\[
 \sup_v\|B_r(\cdot,v)-B_s(\cdot,v)\|_{C^N(G)}
 \le C_N\|r-s\|_{W^{2,\infty}}. \tag{4}
\]
Indeed \(E\)-regularity differentiates only the smooth projection map on a fixed compact Grassmannian, whereas the jet at \(v\) acts as a parameter in a smooth finite formula on a compact set with \(r\) bounded away from zero. In particular, even without the generic argument below, the elementary weighted Funk estimate in the companion applies to hyperplanes and gives (1) for (3) near the ball, using the global extension \(B_r-B_1\) of the incidence weight \(B_r-b_0\); restriction to \((k+1)\)-planes then gives uniqueness for arbitrary \(k\). No unproved regularity upgrade or existence of a Banach inverse of the nonlinear map is needed.

## 2. Explicit weighted cross-normal operator

Put \(M=\mathbb{RP}^{d-1}\), \(m=d-1\), \(G=G(d,k)\). For a weight \(B\) on incidence, write \(T_B f(E)=\int_{\mathbb{RP}(E)}B(E,y)f(y)\) and \(R=T_1\), all measures normalized. The adjoint \(R^*\) fixes \(x\in M\) and averages over all \(E\ni x\). For smooth \(B\), the kernel of \(N_B=R^*T_B\) at \(x\ne y\), relative to invariant volume, is
\[
 c_{d,k}\sin(\operatorname{dist}(x,y))^{\,q-m}\,
 \mathbb E_{E\supset\operatorname{span}(x,y)} B(E,y). \tag{5}
\]
Here \(\operatorname{dist}\in[0,\pi/2]\) is projective spherical distance. To check (5), independently choose the uniformly random tangent \(q\)-plane \(F=E\cap x^\perp\), a unit direction \(\theta\in F\), and the angular radius \(t\in[0,\pi/2]\) with density proportional to \(\sin^{q-1}t\). Then \(y=[x\cos t+\theta\sin t]\) is uniform in \(\mathbb{RP}(E)\). The direction \(\theta\) is uniform in the ambient tangent sphere, and conditionally \(F\) is uniform among \(q\)-planes containing \(\theta\), all by rotational invariance. The ambient angular density is proportional to \(\sin^{m-1}t\). This proves (5) away from a measure-zero cut locus; the same kernel is smooth off the diagonal, since \(\sin^2t=1-(x\cdot y)^2>0\) there and the span is a smooth function of the two lines (including at perpendicular lines).

The order of \(N_B\) is \(-q\), and its principal symbol, in orthonormal coordinates at \(x\), is
\[
 c'_{d,k}|\xi|^{-q}\,\mathbb E_{F\subset\xi^\perp} B(x\oplus F,x), \tag{6}
\]
with \(F\) a \(q\)-plane in \(T_xM\). For clarity, the leading kernel in (5) in tangent variables is the measure \(c\int B(x\oplus F,x)\,d\mathrm{Leb}_{F}(z)\,dF\): in polar coordinates it has exponent \(q-m\) and the angular average over \(F\ni z\). Fourier transforming each plane Lebesgue measure gives a constant times \(\mathrm{Leb}_{F^\perp}\). Disintegrate this second measure in polar coordinates in \(\xi\), with radial exponent \(m-q-1\) and Haar \(F\subset\xi^\perp\), to obtain (6). To see that the remainder is lower order, (5) in geodesic coordinates \(y=\exp_x(r\theta)\) is \(r^{q-m}\) times a smooth function of \(x,r,\theta\) down to \(r=0\), including the measure factor. Subtract its \(r=0\) term. On a dyadic annulus \(r\asymp 2^{-h}\), every base derivative and \(\gamma\) Fourier-variable derivatives of the resulting local symbol are bounded by
\[
 C_{A,\gamma}\,2^{-h(q+1+|\gamma|)}(1+2^{-h}|\xi|)^{-A}
\]
by rescaling and arbitrary integration by parts. Sum in \(h\) with \(A>q+1+|\gamma|\) to get order \(-q-1\). Cutting off the leading homogeneous kernel near the origin retains its high-frequency homogeneous symbol; the difference away from the origin is rapidly decreasing there after integration by parts of sufficiently high order. This is also valid in fixed local charts, since the change from \(z\) to the tangent displacement has its invertible linear part plus \(O(|z|^2)\). Standard elliptic pseudodifferential calculus now gives a Fredholm map \(N_B:L^2(M)\to H^q(M)\) whenever \(B\) is smooth and strictly positive, by (6).

The unweighted \(N_1\) is a bounded isomorphism \(H^\alpha(M)\to H^{\alpha+q}(M)\) for all \(\alpha\). Its kernel is smooth by elliptic regularity; then \(\langle N_1f,f\rangle=\|Rf\|_2^2\) and \(Rf=0\) on every \(E\). Restriction to any \((k+1)\)-plane and injectivity of the ordinary even Funk transform there show \(f=0\). Self-adjointness and the same elliptic regularity for distributions give a trivial annihilator of its closed range in the dual Sobolev space. This proves surjectivity.

## 3. One-sided regularity of the weights suffices

Let \(\mathcal L_M,\mathcal L_G\) be the nonnegative rotation Casimirs (minus the sum of squares of the infinitesimal coordinate-plane rotations). The vector fields span each tangent space, so both elliptic operators define the ordinary Sobolev scale. Equivariance of \(R\) implies that it intertwines these operators and their spectral powers, first on eigenspaces, then by density. Using \(N_1\) of order \(-q\) gives
\[
 R:H^\alpha(M)\longrightarrow H^{\alpha+q/2}(G),\qquad
 R^*:H^{q/2}(G)\longrightarrow H^q(M)
 \tag{7}
\]
boundedly. For example \(\|Rf\|_{H^{\alpha+q/2}}^2=\langle (1+\mathcal L_M)^{\alpha+q/2}N_1f,f\rangle\) on smooth \(f\); the second bound is the dual of the first at \(\alpha=-q\).

Expand an extension \(B(E,v)\) in the output variable on the compact Grassmannian in a real orthonormal eigenbasis \(\varphi_\nu\) of \(\mathcal L_G\), as in the companion's spherical harmonic argument. The coefficients \(a_\nu(v)\) have \(L^\infty\) norms bounded by \((1+\lambda_\nu)^{-L}\sup_v\|(1+\mathcal L_G)^L B(\cdot,v)\|_\infty\); multiplication by \(\varphi_\nu\) on \(H^{q/2}\) costs at most a fixed power of \(1+\lambda_\nu\) by Sobolev embedding and the product rule. The compact elliptic eigenvalue count is polynomial, so sufficiently large fixed \(L\) makes \(\sum_\nu\varphi_\nu R(a_\nu f)\) absolutely summable in operator norm by (7), and the kernel expansion uniformly convergent as well. Consequently
\[
 \|T_B\|_{L^2(M)\to H^{q/2}(G)}+\|N_B\|_{L^2(M)\to H^q(M)}
 \le C_{d,k,L}\sup_v\|(1+\mathcal L_G)^L B(\cdot,v)\|_\infty. \tag{8}
\]
This needs no controlled input derivative of \(B\), which is what lets (4) close in \(W^{2,\infty}\).

## 4. Finite bad parameters and nonlinear pairwise recovery

At a smooth positively curved reference (2), \(B_{r_t}\) is smooth strictly positive on incidence for real \(t\in[0,1]\); positivity follows from (3) and \(h_t>0,\nabla^2 h_t+h_tI>0\). The map \(t\mapsto N_{B_{r_t}}\) is holomorphic into \(\mathcal L(L^2,H^q)\) on a complex neighborhood of this interval. The two-jets of \(1/h_t\) are holomorphic; in the formula for \(\beta^2\) use the bilinear product \(p\cdot p\), and choose the square root near its uniformly positive real-axis values on the compact parameter sets. These formulas are holomorphic in the fixed finite output-derivative norm of (8) by uniform local power series or Cauchy estimates. Each real operator is Fredholm, and its index is zero because it is joined through the real interval to \(b_0 N_1\). Shrink to a connected union of overlapping complex neighborhoods of the interval in which all operators remain Fredholm. Invertible at \(t=0\), the family is noninvertible at a discrete set by the analytic Fredholm alternative. In detail, near each point, splitting off the finite-dimensional kernel and cokernel leaves one invertible block and a holomorphic finite square Schur complement; its determinant is either identically zero locally or has isolated zeros. The closure of the invertible set is thus both open and closed in the connected domain, and is the whole domain. The bad set is finite on the compact real interval.

For a reference with \(N_{B_{r_*}}\) invertible, (7) gives the lower bound
\[
 \|T_{B_{r_*}}f\|_{H^{q/2}(G)}\ \ge\
 \frac{\|f\|_2}{\|R^*:H^{q/2}\to H^q\|\cdot\|N_{B_{r_*}}^{-1}:H^q\to L^2\|}.
\]
For smooth \(r,s\) sufficiently close in \(W^{2,\infty}\) to this reference, the linear radial interpolation \(s+t(r-s)\) stays within the same neighborhood, where the reciprocal support Hessian has a uniform positive margin. Integrate (3) and estimate its difference from the reference operator by (4) and (8). Choosing the neighborhood small enough proves (1). For \(W^{2,\infty}\) radii, approximate by positive rotation smoothing. Evenness persists, the \(C^1\) convergence gives uniform Hausdorff convergence of all sections, and the intrinsic-volume data converge by continuity. Approximants remain in a slightly larger admissible radial ball: the smoothing contracts distances to the smoothed reference and a \(C^2\) reference converges to itself in \(C^2\). The upper bound makes the data differences Cauchy in \(H^{q/2}\), so (1) passes to the limit. For \(C^2\) references (4),(8) define the same bounded operator by its continuous weight; invertibility is open under \(C^2\) variation. It is dense because smooth positive-curvature radii approximate any \(C^2\) one in \(C^2\), and (2) approaches each smooth reference through good \(t\). The same proof gives density in the \(C^\infty\) topology among smooth references. Finitely many \(k,j\) only unite finitely many bad times on each path.

## 5. Exact prior

The geometric question is [Ryabogin--Yaskin--Zvavitch, §3 Question 1](https://www.math.kent.edu/~ryabogin/RYZ.pdf#page=6), generalizing Gardner's Problem 7.6. [Rusu 2008, Chapters 1--2](https://people.math.sc.edu/howard/Theses/rusu.pdf) already applies radial Weingarten formulas and the Funk linearization to analytic one-parameter deformations of the ball, including more general order-two curvature integral invariants; it does not prove neighborhood pairwise injectivity or the generic theorem above. Weighted Radon normal operators and generic linear injectivity are classical methodology; e.g. [Homan--Zhou 2017](https://pmc.ncbi.nlm.nih.gov/articles/PMC6313362/) study generic transforms satisfying the Bolker condition. Genericity in an unrestricted space of weights does not imply genericity along the geometrically constrained curvature weights in (3). The explicit projective cross-normal kernel, two-jet stability, and holomorphic path through those weights address that separate nonlinear question. Targeted searches did not locate this nonlinear local/generic conclusion. No assertion is made for a \(C^1\) or Hausdorff neighborhood, for nonsymmetric bodies, or for arbitrary operators with positive smooth weights.