# Minimum-area cone apices: two counterexamples and the full height criterion

Research draft, 18 December 2026.

For a planar convex body \(K\) and height \(t>0\), let \(x_t(K)\in K\) minimize the lateral area of the cone over \(K\) with apex \((x,t)\). We prove:

1. The centers of largest inscribed disks can form a nondegenerate segment while \(x_t(K)\) is outside that segment for **every** \(t>0\). Four vertices suffice.
2. There are real-analytic positively curved bodies arbitrarily close to a disk, such that the small- and large-height apex limits coincide, but \(x_t(K)\) is not constant. More generally, without requiring matching endpoint limits, for any finite list of distinct nonzero real exponents \(q_1,\dots,q_m\), and one more distinct nonzero exponent \(q_*\), analytic near-disks can be chosen to have the vector support moments \(M_{q_i}(0)=0\) for every \(i\) and \(M_{q_*}(0)\ne0\). All moments and their exact relationship to height invariance are defined below.

These answer Belloni–Horstmann–Kawohl [*Forum Math.* 19 (2007), 933–953, §4.3, Conjectures 1 and 2](https://www.mi.uni-koeln.de/mi/Forschung/Kawohl/kawohl/Pleijel.pdf#page=16) in the negative. The first conjecture precisely requires a nonsingleton set of inball centers; the second asks whether their Fourier condition (3), [PDF p. 4](https://www.mi.uni-koeln.de/mi/Forschung/Kawohl/kawohl/Pleijel.pdf#page=4), suffices for height invariance. The example in item 2 satisfies even the two separate zero-moment conditions from which their displayed condition is derived. The underlying problem is [Pleijel 1955, Problem 16, and CFG A31](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html). [Cheng (1992), *Geom. Dedicata* 44, 139–145](https://doi.org/10.1007/BF00182945) already studies the two endpoint locations and extends their characterizations to higher dimensions; we credit that antecedent and do not claim the endpoint principle itself as new. The two named conjectures, the full height-invariance test, and the failure of every finite moment test are the results here.

## 1. Area, the limiting centers and an exact invariance test

Write \(s_x(u)=h_K(u)-\langle x,u\rangle\), where \(h_K\) is the support function and \(S_K\) the surface-area measure (the pushforward of boundary length by the outer unit normal, defined almost everywhere). For \(x\in K\), \(s_x\ge0\). Twice the lateral area is
\[
 L_t(x)=\int_{\mathbb S^1}\sqrt{t^2+s_x(u)^2}\,dS_K(u).
 \tag{1}
\]
Indeed the surface from apex to an arclength element of the base has area element proportional to the norm of its tangent crossed with the apex-to-base vector, giving \(\sqrt{t^2+s_x^2}\); integration along the generator supplies the factor \(1/2\). For a rectifiable convex boundary, the same formula follows from its Lipschitz arclength parametrization and the area formula (rays from an apex off the base plane meet the base in at most one point). It also follows first for polygons and then by continuity of surface-area measure and support functions. The base area, if included, is independent of \(x\).

The surface-area measure spans directions: for \(v\ne0\), the divergence theorem with vector field \((v\cdot y)v\) gives \(\int_{\partial K}(v\cdot y)(v\cdot u_y)\,d\ell(y)=|K||v|^2\). The integrand in (1) is strictly convex in its scalar argument, so \(L_t\) is strictly convex in \(x\) and has a unique minimizer on the compact body. An interior \(x\) is that minimizer precisely when
\[
 \int u\frac{s_x(u)}{\sqrt{t^2+s_x(u)^2}}\,dS_K(u)=0.
 \tag{2}
\]
Define \(M_q(x)=\int u\,s_x(u)^q\,dS_K(u)\) for interior \(x\) and real \(q\).

For clarity, the two endpoint facts used below have simple variational proofs. Because \(\int u\,dS_K=0\), the integral \(L_0(x)=\int s_x\,dS_K\) is constant on \(K\). Thus
\[
 \frac{L_t(x)-L_0(x)}{t^2}
 =\int\frac{1}{\sqrt{t^2+s_x^2}+s_x}\,dS_K
 \longrightarrow \frac12\int s_x^{-1}\,dS_K
 \quad(t\downarrow0),
 \tag{3}
\]
with infinite values permitted on the boundary. This is variational convergence on \(K\): Fatou gives the lower limit along \(x_t\to x\), and holding a finite-objective point \(x\) fixed gives convergence by monotone convergence. The limit objective has a unique minimizer: it is lower semicontinuous and finite at interior points, and strictly convex on its finite domain because the normals span. In particular an interior zero of \(M_{-2}\) is its unique minimizer, by differentiation there and convexity. Compactness gives convergence of \(x_t\) to that minimizer. As \(t\to\infty\) one instead has uniform convergence \(2t(L_t-tS_K(\mathbb S^1))\to\int s_x^2\,dS_K\), a strictly convex quadratic. Its interior minimizer is a zero of \(M_1\). This recovers the endpoint center conditions credited to Cheng.

For an interior specified \(x\) the following are equivalent:
\[
 \begin{array}{ll}
 \text{(i)}&x=x_t(K)\ \text{for every }t>0;\\
 \text{(ii)}&M_{2j+1}(x)=0\ \text{for every integer }j\ge0;\\
 \text{(iii)}&(s_x)_*(u\,dS_K(u))=0\ \text{as a vector measure on }(0,\infty).
 \end{array}
 \tag{4}
\]
For (i) to (ii), expand \(s_x/\sqrt{t^2+s_x^2}\) for large \(t\) in (2); all coefficients are nonzero multiples of the indicated moments, and the series converges uniformly for sufficiently large \(t\). For (ii) to (iii), the support of the pushed measure lies in some \([a,b]\) with \(a>0\). Functions \(rP(r^2)\), for polynomials \(P\), are dense in \(C([a,b])\) by division by \(r\) and ordinary polynomial approximation after the change of coordinate \(r^2\). Finally (iii) implies (2) at every height. For a polygon, (iii) says that **at each distinct distance from \(x\) to the supporting lines of its sides**, the side lengths times outer normals sum to zero within that distance group. Tangential polygons and centrally symmetric bodies, already noted in the source, are special cases.

## 2. The inball segment misses all finite-height apices

Take the trapezoid with vertices \((0,-1),(4,-1),(5,1),(0,1)\). Its largest inscribed disks have radius one, because it is contained in a strip of width two and the disks centered at \((x,0)\) for \(1\le x\le2\) fit. All such centers lie on \(y=0\) and are interior to the trapezoid. The four side lengths times their outer normals, ordered left, right, top, bottom, are
\[
 (-2,0),\quad (2,-1),\quad (0,5),\quad (0,-4).
\]
At a point \((x,0)\) the corresponding support distances are \(x,(9-2x)/\sqrt5,1,1\). For any \(t>0\) set \(\phi_t(r)=r/\sqrt{t^2+r^2}\), strictly increasing. If an inball center is stationary, the first coordinate of (2) forces \(x=(9-2x)/\sqrt5\), or \(x=9/(2+\sqrt5)>1\). But then the second coordinate of (2) is \(\phi_t(1)-\phi_t(x)\ne0\). Every inball center is interior, so no such center can minimize at any positive height. This refutes Conjecture 1.

## 3. Arbitrary finite support moments miss height dependence

We construct even support functions \(h(\theta)>0\) with \(h+h''>0\), so they give positively curved convex bodies containing the origin. In this parametrization \(dS_K=(h+h'')\,d\theta\), and the evenness makes every \(M_q(0)\) horizontal, with first component
\[
 \int_0^{2\pi} h(\theta)^q(h+h'')(\theta)\cos\theta\,d\theta.
 \tag{5}
\]

First use smooth bumps. Prepare \(m+1\) groups of angular centers. For group \(i\) take an equilateral triple at angles \(a_i+2\pi k/3,\ k=0,1,2\), together with its three reflected angles. Choose the rotations generically so that all of these centers are distinct, none is \(0\) or \(\pi\), and choose a common even, nonnegative smooth bump \(\psi\not\equiv0\) with sufficiently small angular support about \(0\) so all translates are disjoint. Its support is contained in \((-\pi/2,\pi/2)\). In group \(i\), move only the pair \(\pm a_i\) to \(\pm(a_i+s_i)\), with small \(s_i\). The sum of unit normals of this group is \(w_i e_1\), where
\[
 w_i=2\big(\cos(a_i+s_i)-\cos a_i\big).
\]
Each \(w_i\) independently takes all values in a neighborhood of \(0\), since \(\sin a_i\ne0\). Disjointness persists for small moves.

On every center of group \(i\) use the same bump height \(c_i>0\), and put \(h=1+\sum c_i\psi(\theta-\text{center})\). Small \(c_i\) give positive support and curvature and arbitrary proximity to the circle in any prescribed \(C^r\) norm. The contribution of group \(i\) to (5), after subtracting the constant background whose total moment is zero, is \(w_i R_q(c_i)\), where
\[
 R_q(c)=\int \left[(1+c\psi)^q(1+c(\psi+\psi''))-1\right]\cos\theta\,d\theta .
 \tag{6}
\]
Indeed, by evenness the shifted contribution is the unit normal of its center times the one horizontal amplitude (6). Because the bumps are disjoint, there are no cross terms.

For distinct nonzero \(q\)'s these analytic functions of \(c\) are linearly independent. To see this, put \(A_k=\int\psi^k\cos\theta>0\) and, for \(k\ge2\), \(D_k=\int\psi^{k-2}(\psi')^2\cos\theta\), with \(D_1=0\). Integration by parts using
\((\psi^k)''=k\psi^{k-1}\psi''+k(k-1)\psi^{k-2}(\psi')^2\)
shows that the coefficient at \(c^k\) in \(R_q(c)\) is
\[
 \binom q{k-1}\left(\frac{q}{k}A_k-(k-1)D_k\right),\qquad k\ge1 .
 \tag{7}
\]
Indeed the two raw contributions are \(\binom{q+1}{k} A_k\) and \(\binom q{k-1}\int\psi^{k-1}\psi''\cos\theta\), the latter integral being \(-A_k/k-(k-1)D_k\). Dividing (7) by \(q\ne0\) gives a polynomial of degree \(k-1\) with positive leading coefficient \(A_k/k!\). The first \(m+1\) such rows evaluated at the \(m+1\) distinct exponents have nonzero determinant by the Vandermonde formula. This proves the independence. Therefore one can choose arbitrarily small positive \(c_1,\ldots,c_{m+1}\) with \((R_q(c_i))_{q,i}\) invertible: otherwise the values of the vector \((R_q(c))_q\) on a small positive interval would lie in a proper linear subspace, contradicting independence.

Choose \(w_i\) so that \(\sum_i w_i R_{q_j}(c_i)=0\) for \(j=1,\dots,m\), and \(\sum_i w_i R_{q_*}(c_i)\ne0\). Scale all \(w_i\) together to realize them by the small shifts \(s_i\). This gives the required \(C^\infty\) support. Moreover the map from the shifts to the prescribed \(m\) moments has rank \(m\), because the \(m\) corresponding rows of the matrix are independent and each \(dw_i/ds_i\) is nonzero. To obtain a real-analytic support, take \(m\) even smooth variation directions by differentiating in independent shift coordinates at this solution. The differential of the finite moment map on their span is invertible. Approximate the support and these directions by even trigonometric polynomials in \(C^2\) (and in any prescribed finite higher norm). The implicit-function theorem, with the nearby support and directions as parameters, permits small real coefficient adjustments in the new \(m\) directions to make the moments **exactly** zero. All strict properties \(h>0,h+h''>0,M_{q_*}(0)\ne0\) survive by continuity. This proves the asserted analytic construction.

Finally take \(q_1=-2,q_2=1,q_*=3\). By (3) and the large-height expansion both endpoint limits are the origin. Also
\[
 \int u\frac{h(u)}{\sqrt{t^2+h(u)^2}}\,dS_K(u)
 =t^{-1}M_1(0)-\tfrac12t^{-3}M_3(0)+O(t^{-5}) ,
\]
so the origin is not stationary at all sufficiently large finite heights. No other height-independent minimizer can exist, because it would have to be the common endpoint limit. The function \(F=(h+h'')(h^{-2}-h)\) has no first sine or cosine harmonic, in fact both moment terms vanish separately. This gives exactly the hypothesis of the source's condition (3) and disproves its Conjecture 2 even under the stronger matching-endpoints interpretation. The general moment construction shows why no finite selection of the support moments at a proposed apex can replace the vanishing of the full pushed vector measure in (4).

**Priority calibration.** The area formulas, tangential polygon and symmetry examples, and the old smooth endpoint characterizations are credited above. A targeted search on the authors' two exact conjectures, their center-set terminology, and the full-height apex condition did not locate a later resolution or this moment separation. No endpoint-only theorem of Cheng or of Belloni–Horstmann–Kawohl is being restated as a discovery.
