# Polynomial-order bounds for Meyer's best projection/central-section ratio

Research draft, 18 December 2026. Proof checked independently internally; literature priority outside the cited inputs remains provisional. This does not close the logarithmic gap.

For an origin-symmetric body \(K\subset\mathbb R^n\), set
\[
 R(K)=\min_{\substack{u,v\in S^{n-1}\\u\cdot v\ne0}}
 \frac{|P_{v,u^\perp}K|_{n-1}}{|K\cap u^\perp|_{n-1}},\qquad
 M_n=\sup_{K=-K}R(K).
\]
Here \(P_{v,u^\perp}\) projects onto \(u^\perp\) parallel to \(v\). This is [Mathieu Meyer's 2013 AIM Problem 2](https://aimath.org/pastworkshops/sectionsconvexproblems.pdf#page=2); the printed list gives an exponential upper bound. For universal constants \(c,C>0\),
\[
 M_n\le C\sqrt n\quad\text{for every }n\ge2,\qquad
 M_{2^m}\ge c\sqrt{\frac{2^m}{\log(2^{m+1})}}\quad(m\ge1).
\]
In particular there is no dimension-free bound and the sharp limsup polynomial exponent is \(1/2\). The lower bodies are deterministic centrally symmetric polytopes. No matching order up to constants, exact asymptotic, or all-dimensional lower construction is claimed. The upper bound uses the slicing theorem; the main independent construction is the lower bound.

## 1. Exact support-function formulation and upper bound

Let \(IK\) have radial function \(\rho_{IK}(u)=|K\cap u^\perp|_{n-1}\); it is convex by Busemann. Let the projection body satisfy \(h_{\Pi K}(v)=|P_{v,v^\perp}K|_{n-1}\). Projecting \(u^\perp\) orthogonally to \(v^\perp\) has \((n-1)\)-Jacobian \(|u\cdot v|\), so the numerator is \(h_{\Pi K}(v)/|u\cdot v|\). For fixed \(v\), maximizing \(|u\cdot v|\rho_{IK}(u)\) gives \(h_{IK}(v)\). Therefore
\[
 R(K)=\min_v\frac{h_{\Pi K}(v)}{h_{IK}(v)}
 =\max\{t:tIK\subseteq\Pi K\}. \tag{1}
\]
The ratio is invariant under invertible linear maps: the two \((n-1)\)-sets in each ratio lie in the same hyperplane and acquire the same Jacobian, while the linear image bijects all eligible hyperplane/direction pairs.

Put \(K\) in volume-one isotropic position, with covariance \(L_K^2 I\). Central section volumes are the values at zero of its one-dimensional marginal densities. These densities are symmetric log-concave by Brunn–Minkowski, and the value at zero of a symmetric log-concave density of variance \(\sigma^2\) is between \(c/\sigma\) and \(C/\sigma\). Indeed, the lower follows by bounding the mass in the Chebyshev interval by its length times the density maximum. For the upper, writing \(a=f(0)\), normalization forces \(f(1/a)\le a/2\); log-concavity bounds \(f(t)\le a2^{-at}\) for \(t\ge1/a\). Integrating the second moment inside and outside this point yields \(\sigma^2\le C/a^2\). By [Klartag–Lehec's 2024/25 resolution of the slicing problem](https://arxiv.org/abs/2412.15044), \(L_K\le C\), so \(IK\supset c B_2^n\).

Write \(\kappa_n=|B_2^n|\). The Blaschke–Santaló inequality and Zhang's reverse polar projection inequality give
\[
 |\Pi K|\le \frac{\kappa_n^2}{|(\Pi K)^\circ|}
 \le\frac{\kappa_n^2 n^n}{\binom{2n}{n}}.
\]
For completeness, the Zhang inequality follows by setting \(g(x)=|K\cap(K+x)|\). \(g^{1/n}\) is concave on \(K-K\) by Brunn–Minkowski, \(g(0)=1\), and \(g'(0+;v)=-h_{\Pi K}(v)\) by line fibers (the lost length on a fiber of length \(\ell\) is \(\min(t,\ell)\)). The tangent bound gives \(g(x)\le(1-h_{\Pi K}(x)/n)_+^n\) on its support. Integrating by homogeneity yields \(1=\int g\le n^n|(\Pi K)^\circ|/\binom{2n}{n}\). Compare the upper bound for \(|\Pi K|\) to the volume of the ball of radius \(cR(K)\) contained therein by (1), and use Stirling.

## 2. A four-wise independent tangential polytope

Take \(n=2^m\), with coordinates indexed by \(x\in\mathbb F_{2^m}\). Let \(\mathcal S\subset\{\pm1\}^n\) be the multiplicative sign group of vectors
\[
 s_x=(-1)^{c+\mathrm{Tr}(a x+b x^3)},\qquad
 a,b\in\mathbb F_{2^m},\quad c\in\mathbb F_2.
\]
Uniform parameters give uniform signs in the image, since all fibers of this homomorphism have the same size. The signs at any four distinct coordinates are independent and uniform. To verify this, an \(\mathbb F_2\)-linear dependence of those evaluation forms is exactly a nonempty subset whose size, sum of coordinates and sum of coordinate cubes vanish, by nondegeneracy of the finite-field trace pairing. Odd cardinalities fail the first condition and distinct pairs fail the second. For four distinct points \(x_1,x_2,x_3,x_4\) of sum zero the cubic sum is \((x_1+x_2)(x_1+x_3)(x_2+x_3)\ne0\), by expansion in characteristic two. This is the elementary binary BCH-type sign construction. For a Euclidean unit vector \(v\), the second and fourth moments of \(Z=\sum_x v_x s_x\) are \(1\) and \(3-2\sum_x v_x^4\le3\). Hölder then gives \(\mathbb E|Z|\ge1/\sqrt3\).

Define the tangential polytope
\[
 K=\{y:\langle y,s/\sqrt n\rangle\le1\ \text{for all }s\in\mathcal S\}.
\]
It is symmetric, bounded (pairwise independence makes the normals span), and has a distinct facet at every \(s/\sqrt n\), since the point \(s/\sqrt n\) satisfies its own constraint with equality and all others strictly. Coordinatewise multiplication by the code signs acts transitively on the facets, so surface area measure assigns them equal weights. All facets are distance one from zero, so their total area is \(n|K|\) by the pyramid volume formula. Cauchy's projection formula gives, uniformly in \(v\),
\[
 h_{\Pi K}(v)=\frac{\sqrt n\,|K|}{2}\,\mathbb E|Z|
 \ \ge\frac{\sqrt n\,|K|}{2\sqrt3}. \tag{2}
\]
The uniform body's covariance is diagonal: for different coordinates there is a sign group element whose sign product there is negative. It is scalar because the code is invariant under translation of the coordinate index in the finite field, and these translations act transitively: expand \((x+y)^3\) and transfer the \(x^2\) term in the trace by \(\mathrm{Tr}(A x^2)=\mathrm{Tr}(A^{2^{m-1}}x)\).

Write that covariance as \(\sigma^2 I\). The number of normals is at most \(2n^2\). A Gaussian of covariance \(\gamma^2 I\), with \(\gamma=(6\log(2n))^{-1/2}\), meets every constraint with probability at least \(1/2\) by the ordinary union bound and one-dimensional Gaussian tails. Its maximum density gives \(|K|\ge(2\pi\gamma^2)^{n/2}/2\). On the other hand at least half the uniform volume lies in \(\sqrt{2n}\sigma B_2^n\) by Markov, whence \(\sigma\ge c|K|^{1/n}\ge c/\sqrt{\log(2n)}\). The log-concave marginal estimate in §1, now for densities normalized by \(|K|\), gives \(\max_u\rho_{IK}(u)\le C\sqrt{\log(2n)}|K|\). This bounds all \(h_{IK}(v)\) by the same number. Combining (1) and (2) proves the lower bound.

The sphere-design/trace calculation is specialized here only to ensure simultaneously well-distributed facet normals, equal facet areas and scalar covariance, with polynomially many facets. A result about ordinary projection constants or the ratio for a *specified* section would not give the minimum in (1); the lower above controls every eligible direction pair. Targeted exact-phrase and formulation searches have not identified an earlier matching bound.
