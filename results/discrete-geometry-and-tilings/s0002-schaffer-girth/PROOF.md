# A counterexample to Schäffer's \(2\pi\) girth conjecture

Research manuscript, 17 December 2026. Computer-assisted proof independently audited, with exact integer interval replay. Final priority checking remains separate.

**Theorem.** There are origin-symmetric, real-analytic, strongly convex unit balls in \(\mathbb R^3\), arbitrarily \(C^\infty\)-close to the Euclidean unit ball, whose unrestricted Minkowski girth exceeds \(2\pi\). For the polynomial \(f\) below and the radial unit ball \(\rho_\epsilon(u)=e^{\epsilon f(u)}\), there exists \(\epsilon_0>0\) such that
\[
  \operatorname{girth}(B_\epsilon)\ \ge\ 2\pi+\frac{\pi}{32}\epsilon^2
  \qquad(0<|\epsilon|<\epsilon_0).
\]
Here girth means twice the least intrinsic distance between antipodes on the norm sphere, with lengths measured by the ambient Minkowski norm itself. Curves are **not** restricted to planar sections. Equivalently it is the shortest rectifiable closed centrally symmetric curve length: any such curve contains an antipodal pair and its two complementary traversals, and any antipodal path together with its antipodal image gives a symmetric closed curve. In projective terms, it is twice the noncontractible systole of the induced Finsler metric on \(\mathbb RP^2\).

This disproves the unrestricted bound conjectured by J. J. Schäffer, *Geometry of Spheres in Normed Spaces*, Marcel Dekker (1976), p. 97; see [Álvarez Paiva, *Dual spheres have the same girth*, p. 361](https://arxiv.org/pdf/math/0408414#page=1) for the conjecture and the systolic definition, and [Álvarez Paiva, *Symplectic geometry and Hilbert's fourth problem*, Problem 6](https://www.nzdr.ru/data/media/biblio/M/MD/MDdg/Dillen%20F.%2C%20Verstraelen%20L.%20%28eds.%29%20Handbook%20of%20differential%20geometry.%20Vol.2%20%28Elsevier%2C%202006%29%28ISBN%20044452052X%29%28575s%29_MDdg_.pdf#page=29) for the 3D wording. It is not the central-section version in Álvarez Paiva–Thompson (2004), nor the duality theorem proved by Álvarez Paiva. [Faifman, JDG 92 (2012), Remark 2.8](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/946-JDG-92-2-a2-fai.pdf#page=8) records Bernig's \(2\pi\) bound for the distinct quotient metric, whose tangent norm is \(\inf_t\|v+tx\|\) at point \(x\), not the induced tangent norm \(\|v\|\) used here. That bound is unaffected.

## 1. The perturbation and its unrestricted second variation

For any smooth even \(f\) on \(S^2\), the radial gauge is \(\phi_\epsilon(x)=|x|e^{-\epsilon f(x/|x|)}\) away from zero, extended by zero. Its Hessian is positive definite on \(x^\perp\) for small \(|\epsilon|\) by uniform \(C^2\) perturbation of \(|x|\) on the unit sphere; homogeneity forces the radial vector into the Hessian kernel. The gauge is convex on every nonradial line and on radial lines by evenness. Its squared half-energy has positive-definite Hessian away from zero for all sufficiently small \(\epsilon\), again by uniform perturbation on the unit sphere and homogeneity. Thus the induced norm is strongly convex, and when \(f\) is real-analytic so is the radial unit sphere away from the zero vector.

Let \((e_1,e_2,n)\) be an orthonormal frame, let \(e(\theta)=e_1\cos\theta+e_2\sin\theta\), and set
\[
 F(\theta)=f(e(\theta)),\qquad A(\theta)=Df(e(\theta))[n],\qquad
 Rh(\theta)=h(\theta+\pi/2).
\]
Take a smooth \(\pi\)-antiperiodic scalar \(\eta\). The radial image \(\gamma=e^{\epsilon f(u)}u\) of
\(u=(e+\epsilon\eta n)/\sqrt{1+\epsilon^2\eta^2}\)
is an antipodal closed curve. Write
\[
 w=\frac{u'+\epsilon\,df(u)[u']u}{|u'+\epsilon\,df(u)[u']u|}.
\]
The exact norm speed is
\[
 \|\gamma'\|_\epsilon
 =e^{\epsilon(f(u)-f(w))}|u'|
 \sqrt{1+\epsilon^2\{df(u)[u']/|u'|\}^2}.
\]
Here \(|u'|=1+\epsilon^2(\eta'^2-\eta^2)/2+O(|\epsilon|^3)\) and \(w=e'+\epsilon(\eta'n+F'e)+O(\epsilon^2)\). Since \(Df(e')[e]=-(RF)'\), expanding and integrating gives
\[
 \ell_\epsilon(\gamma)=2\pi+\epsilon^2\Bigl[
 Q(F)+\int_0^{2\pi}\big\{\tfrac12(\eta'^2-\eta^2)+g\eta\big\}d\theta
 \Bigr]+O(|\epsilon|^3),                                                \tag{1}
\]
where
\[
 Q(F)=\int_0^{2\pi}\{\tfrac12(F-RF)^2+\tfrac12 (F')^2+F'(RF)'\}d\theta,
 \qquad g=A+(RA)'.
\]
The first-order integral is \(\int(F-RF)=0\), and the linear terms in the normal profile are integrated by parts. The remainder is uniform in frames and in normal profiles with bounded \(C^1\) norm: the exact speed is smooth in \(\epsilon\), the frame, \(\eta(\theta)\), and \(\eta'(\theta)\) on these compact bounded sets.

Write \(L=-\partial_\theta^2-1\) on \(\pi\)-antiperiodic functions. Its kernel is the first harmonics and it is strictly positive on their orthogonal complement. Since \(A\) is antiperiodic, \(g\) has Fourier multiplier \(1+im i^m\) on the odd complex frequency \(m\), and the multiplier vanishes at \(m=\pm1\). Complete the quadratic in (1). Its optimum over \(\eta\) is
\[
 Q_*(n)= Q(F)-\tfrac12\langle g,L^{-1}g\rangle,                          \tag{2}
\]
where the inverse is on the complement of the kernel and the optimum is realized by \(-L^{-1}g\). This family of normal profiles is uniformly \(C^1\)-bounded over the compact frame space by smoothness and Fourier series. Thus \(\operatorname{girth}(B_\epsilon)\le2\pi+\epsilon^2\min_n Q_*(n)+O(|\epsilon|^3)\).

The reverse estimate uses **actual unrestricted shortest paths**, not a restriction imposed on those paths. Pull the norm lengths radially back to \(S^2\) and quotient by \(u\mapsto -u\). This gives a smooth reversible strongly convex Finsler metric on \(\mathbb RP^2\), varying smoothly with \(\epsilon\). A length-minimizing noncontractible loop exists: constant-speed minimizing sequences are uniformly round-Lipschitz by compactness and uniform norm comparison, length is lower semicontinuous, and homotopy class is preserved under uniform closeness by interpolation along short round geodesics. The minimizer is a smooth periodic geodesic, since in each contractible neighborhood replacing a subarc by a shorter one would shorten the loop in the same class. Use the usual arc-length-to-energy parametrization and positive-definite tangent energy Hessian (the smooth Finsler geodesic equation applies including across the periodic seam).

Lift and double this loop to \(S^2\), and parametrize it on time \([0,2\pi]\) at constant pulled-back Finsler speed. Its antipodal lift satisfies \(u(t+\pi)=-u(t)\). Uniform metric comparison with round shows this constant speed is \(1+O(|\epsilon|)\), and its round speed is \(1+O(|\epsilon|)\) at every time. On the compact round velocity annulus bounded away from zero the geodesic sprays for the perturbed and round energies differ uniformly by \(O(|\epsilon|)\), by smoothness and inversion of the positive-definite tangent Hessian. Equivalently, on the embedded sphere,
\(u''(t)+u(t)=O(|\epsilon|)\),
using \(u''=-|u'|^2u+\nabla_tu'\) and the round covariant acceleration estimate. Take the unit-speed round circle with the same initial point and initial tangent direction; the initial velocities differ by \(O(|\epsilon|)\). The elementary variation-of-constants formula for \(\partial_t^2+1\) gives uniform \(C^1\) closeness \(O(|\epsilon|)\) over the full interval to that round circle.

Therefore the longitude of the projected curve on the reference great-circle plane has positive derivative \(1+O(|\epsilon|)\) and goes once around. Reparametrize by this longitude. The curve has exactly the normal-graph form \(u\) of (1) with a uniformly \(C^1\)-bounded \(\eta\); explicitly its normal coefficient \(h=u\cdot n\) is \(O_{C^1}(|\epsilon|)\) and \(\eta=h/(\epsilon\sqrt{1-h^2})\). Longitude shifts by \(\pi\) under the antipodal identity, so \(\eta\) remains antiperiodic. Apply (1) and drop the nonnegative Jacobi square to obtain the reverse estimate. In particular,
\[
 \operatorname{girth}(B_\epsilon)=
 2\pi+\epsilon^2\min_{n\in S^2}Q_*(n)+O(|\epsilon|^3).                  \tag{3}
\]

## 2. The exact polynomial and Fourier coefficients

Use \(r=(3\sum x_i^4-1)/2\) and \(t=27x_1^2x_2^2x_3^2\). The polynomial is
\(f=\sum_{(i,j)}(c_{ij}/1000)r^i t^j\), with nonzero integer numerators:

| \(i\) | \(j\) | \(c_{ij}\) |
|---:|---:|---:|
|0|1|−6249|
|0|2|631|
|0|3|9594|
|0|4|−6558|
|1|0|−33318|
|1|1|73021|
|1|2|−20151|
|1|3|−25018|
|2|0|169303|
|2|1|−268088|
|2|2|69638|
|3|0|−418243|
|3|1|398904|
|3|2|−67179|
|4|0|551241|
|4|1|−215909|
|5|0|−372659|
|6|0|101677|

The degree is at most 24, and \(f\) is invariant under every signed coordinate permutation. If \(H_m^c,H_m^s\) denote the real cosine/sine coefficients of the periodic function \(H\) at positive frequency \(m\), formula (2), divided by \(\pi\), becomes
\[
 q_*(n)=Q_*(n)/\pi=\sum_{m=3}^{24} w_m\big((H_m^c)^2+(H_m^s)^2\big),     \tag{4}
\]
where \(H=F\) for even \(m\), \(H=A\) for odd \(m\), and
\[
  w_m=\begin{cases}
  3m^2/2,&m\equiv0\pmod4,\\
  2-m^2/2,&m\equiv2\pmod4,\\
  -(m-1)/(2(m+1)),&m\equiv1\pmod4,\\
  -(m+1)/(2(m-1)),&m\equiv3\pmod4 .
  \end{cases}
\]
Indeed \(R\) on even frequency is \((-1)^{m/2}\), and at odd frequency the Jacobi correction contributes
\(-|1+im i^m|^2/(2(m^2-1))\).
The missing frequencies 0, 1, and 2 have zero coefficient; \(A\) has degree at most 23 in circle parameter. The formula is independent of basis choice in \(n^\perp\), of reflection of the circle parameter, and of the sign of \(n\), since each sine/cosine coefficient pair contributes its squared Euclidean norm. Coordinate symmetries of \(f\) therefore preserve \(q_*\).

## 3. Exact interval check and the continuous global margin

Use \(N=72\) and the \(2701\) normals
\[
 n_{ij}=\frac{(N,i,j)}{\sqrt{N^2+i^2+j^2}},\qquad 0\le j\le i\le N.
\]
The [standalone interval verifier](schaffer-girth-interval-verifier.js) checks
\[
                       \frac14<q_*(n_{ij})<\frac32                       \tag{5}
\]
for every one of them with outward-rounded exact dyadic interval arithmetic (the code uses only integer operations, including integer square root).

Details for reproducing the certificate: write \(d=N^2+i^2\), \(e=d+j^2\), and use frame
\(e_1=(i,-N,0)/\sqrt d\), \(e_2=(jN,ji,-d)/\sqrt{de}=n_{ij}\times e_1\).
The integrals for the Fourier coefficients in (4) are exactly evaluated by the 64-point equal-angle sum \(\theta_k=k\pi/32\), since their integrands have trigonometric degree at most 48. Products \(H(\theta)\cos m\theta\), \(H(\theta)\sin m\theta\) here have period \(\pi\); thus the real amplitudes are \(1/16\) times the sum over the first 32 samples. This is exact alias-free discrete orthogonality, not a quadrature approximation. The code constructs certified sine and cosine intervals by four half-angle operations starting from \(\cos(\pi/2)=0\), then angle addition, and evaluates \(F=f(e)\) and \(A=\nabla f(e)\cdot n\) by the displayed polynomial and its termwise derivative. The clamps \(0\le r,t\le1\) follow directly on \(S^2\) by Cauchy–Schwarz and AM–GM; all frame and circle coordinates have magnitude at most 1. Multiplication and square enclose the endpoint extrema, division uses signed outward floor/ceiling, and all comparison assertions are exact integer inequalities. The exact replay yields:

\[
\begin{array}{c|c|c}
\text{endpoint}&\text{numerator in denominator }2^{80}&(i,j)\\\hline
\min\text{ lower}&309443338677791705961545&(29,15)\\
\max\text{ upper}&1748343925195130983768200&(0,0)
\end{array}
\]

It remains crucial to pass from (5) to **all** normals. When \(n\) moves on any unit-speed great circle, transport the frame by the corresponding spatial rotation. Its entries are trigonometric polynomials of degree at most one in arclength, so both the \(F\) and the \(A\) Fourier amplitudes are trigonometric polynomials of degree at most 24 in arclength; for \(A\) use polynomial degree at most 23 for \(\nabla f\) and one further linear factor \(n\). Thus (4) has degree at most 48 along each great circle. If \(U=\|q_*\|_{\infty,S^2}\), Bernstein's trigonometric inequality applied twice bounds the second derivative on every unit-speed great circle by \(48^2U\).

For completeness, the first-derivative inequality for real trigonometric polynomials of degree \(D>0\) follows by interpolating at \(\theta_k=(2k-1)\pi/(2D)\), \(1\le k\le2D\). The cardinal basis is \(\sin(D(\theta-\theta_k))\cot((\theta-\theta_k)/2)/(2D)\) in the space with no top-frequency cosine; the omitted \(\cos(D\theta)\) has derivative zero at 0. The differentiated weights at 0 alternate, in sign agreement with \(\sin(D\theta_k)=(-1)^{k-1}\), so their absolute sum is exactly \(D\) by applying the interpolation derivative to \(\sin D\theta\). Translation gives the inequality at any angle.

By signed coordinate permutation, any normal can be represented as \((1,a,b)/\sqrt{1+a^2+b^2}\), \(0\le b\le a\le1\). Rounding \(Na,Nb\) to nearest integers with common monotone tie handling preserves order and gives spherical distance at most \(\sqrt2/(2N)\) to the sampled normal: the normalized chart has differential of operator norm at most one, so integrate along the straight segment of the parameters. At a global extremum the first derivative vanishes along every circle. Consequently its value differs from the nearest sampled value by at most
\(\frac12\,48^2U(\sqrt2/(2N))^2=U/9\).
Apply this first at a point attaining absolute value \(U\), obtaining \(U\le 3/2+U/9\), hence \(U\le27/16\). Then apply the same bound at a global minimum:
\[
                  \min_{n\in S^2} q_*(n)\ge\frac14-\frac{U}{9}
                       \ge\frac1{16}.                                  \tag{6}
\]
Thus (3) has a genuinely positive second-order coefficient. Shrink \(\epsilon_0\) to absorb the uniform \(O(|\epsilon|^3)\) remainder by \(\pi\epsilon^2/32\), proving the theorem.

## Scope and reproducibility

This is a computer-assisted disproof of the unrestricted *upper bound* in dimension three, with exact finite interval checks and an analytic bridge to all normals and to all minimizing curves. It does not purport to determine the supremum of girth or characterize all maximizers. It does not assert any extension of duality. Adjacent works use different metrics, restricted planar curves, or duality of length spectra; a targeted search did not identify a prior counterexample to this unrestricted bound, pending final independent priority audit. The certificate requires no optimization software and need not repeat the search that suggested the polynomial, only the stated integer scan.

## 4. Non-Euclidean equality at 2π

Let \(f_*\) be the certified positive-girth direction, let \(r=(3\sum x_i^4-1)/2\), and set \(f_s=(1-s)r+s f_*\) for \(0\le s\le1\). All radial bodies \(B_{\epsilon,s}\) given by \(e^{\epsilon f_s}\) are real-analytic and strongly convex for \(|\epsilon|\) below one common positive threshold by a uniform bound of the \(C^2\) norms.

At \(s=0\) the plane \(x+y+z=0\) has \(r=1/4\) on its unit circle: its coordinates satisfy \(xy+yz+zx=-1/2\), so \(\sum x^2y^2=1/4\) and \(\sum x^4=1/2\). In the frame with \(n=(1,1,1)/\sqrt3\), \(e_1=(1,-1,0)/\sqrt2\), \(e_2=(1,1,-2)/\sqrt6\), the normal derivative is \(6(x^3+y^3+z^3)/\sqrt3=\sqrt2\sin3\theta\). Thus the formula in the main manuscript gives \(Q_*(n)=0-\pi(\sqrt2)^2=-2\pi\), making the girth strictly below \(2\pi\) for every small nonzero \(\epsilon\). At \(s=1\) the exact certificate gives girth strictly above \(2\pi\). For any fixed such \(\epsilon\), the induced norms on the tangent bundle of the *one* radial parameter sphere vary uniformly continuously in \(s\) on the compact round unit tangent bundle and are uniformly positive there. Their ratios tend uniformly to one as \(s\) tends to a point, so all curve lengths and their antipodal minimum compare multiplicatively, proving continuity of girth. Some \(s\in(0,1)\) therefore has girth exactly \(2\pi\).

Every body has all signed-coordinate-permutation symmetries; an origin-centered ellipsoid with those symmetries is a Euclidean ball, by first diagonalizing its quadratic form under coordinate sign changes and then equating the diagonal entries by permutations. However \(f_s\) is nonconstant even on a coordinate-plane circle, where \(t=0\) in the main manuscript and \(r\) ranges over \([1/4,1]\). For \(s>0\), its coefficient of \(r^6\) is \(s(101677/1000)\ne0\); for \(s=0\) it is just \(r\). Thus no body along the path is an ellipsoid for nonzero \(\epsilon\). Letting \(\epsilon\to0\) gives arbitrarily near-Euclidean non-Euclidean norms of exact unrestricted girth \(2\pi\). This separately refutes the equality characterization as well as the bound.


## Independent exact replay of the finite grid

The [Laurent-polynomial verifier](schaffer-girth-laurent-verifier.js) gives a second replay of all 2,701 grid inequalities using only integer arithmetic. It reproduces both extremal grid locations, `(29,15)` and `(0,0)`. This is a separate check of the finite certificate, not an alternative to the analytic argument for all plane normals and all minimizing loops.

On the draft's grid set d=N²+i², e=d+j², a=(i,−N,0), b=(jN,ji,−d), c=(N,i,j). In Laurent polynomials use z=exp(iθ) and work in Z[J]/(J²+e), with J=i√e (the imaginary unit here, distinct from grid index i). Let X_l = e a_l(z+z⁻¹)−J b_l(z−z⁻¹), D=4e²d. Then the lth circle coordinate is X_l/√D, exactly. Set R=3ΣX_l⁴−D² and T=27ΠX_l². The perturbation invariants have denominators DR=2D² and DT=D³. Thus F=f(circle point) has Laurent coefficients of the form (x+yJ)/M, with common M=1000 DR⁶ DT⁴. For A=∇f·n, differentiate symbolically with X'_l=2c_l. Multiply the resulting series by √(de), since actual differentiation at the circle in direction n changes X_l by 2√(de)c_l. For positive frequency m, amplitude squared is four times Laurent coefficient squared modulus; use 4(x²+ey²)/M² for F and de times this for A. Combine with the paper's Fourier weights from equation (4), clearing the weight denominators with W=4·12·20·28·36·44. Only integers and exact integer divisions occur. This is a simpler future Lean boundary: prove the Laurent-polynomial-to-Fourier reduction once, then use an integer computation for the grid.
