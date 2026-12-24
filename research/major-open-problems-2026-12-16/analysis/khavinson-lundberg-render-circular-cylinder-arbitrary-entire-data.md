# Arbitrary entire Dirichlet data on a circular cylinder

**Theorem.** Let \(p\ge2\), let \(B^p\) be the unit ball of \(\mathbb R^p\), and let \(F\) be any holomorphic entire function on \(\mathbb C^{p+1}\). There is a holomorphic entire \(H\) on \(\mathbb C^{p+1}\) with \(\Delta H=0\) and
\[
H(x',z)=F(x',z)\qquad (|x'|=1,\ z\in\mathbb R).
\]
In fact equality holds on the whole complex quadric \(\{x'\cdot x'=1\}\times\mathbb C\), and the construction of \(H\) is linear, continuous for the compact-open topologies, and depends only on the boundary trace. Consequently every classical Dirichlet solution in \(B^p\times I\), for any open interval \(I\) (in particular \(I=\mathbb R\)), extends harmonically to \(\mathbb R^p\times I\). If the data are real on the real slice, a real-valued harmonic solution is available. The same conclusions hold for every positive cylinder radius by dilation.

### 1. Uniform zero-free Bessel contours

For \(\nu\ge0\), put
\[
 J_\nu^\#(w)=\sum_{m=0}^\infty\frac{(-w^2/4)^m}{m!(\nu+1)_m}
            =\prod_{j=1}^\infty(1-w^2/\alpha_{\nu,j}^2),
\]
where the \(\alpha_{\nu,j}\) are the positive zeros of \(J_\nu\), in increasing order; the product is the normalized [Bessel product formula](https://dlmf.nist.gov/10.21#E15). We claim that for every \(\nu\ge0\) and \(K\ge1\) there is \(r\in[K,2K]\) for which
\[
 \min_{|w|=r}|J_\nu^\#(w)|\ge e^{-Cr},\qquad
 |J_\nu^\#(w)|\le e^{|w|}\quad(w\in\mathbb C),                     \tag{1}
\]
with absolute \(C\) independent even of the ratio \(\nu/K\).

The upper bound follows from \((\nu+1)_m\ge m!\) and \(\binom{2m}{m}\le4^m\). The alternating series gives \(J_\nu^\#(x)\ge 1-x^2/(4(\nu+1))\ge3/4\) on \(0\le x\le1\), so the first positive zero is \(>1\). On \(x\ge1\), \(\sqrt{x}J_\nu(x)\) satisfies \(y''+[1-(\nu^2-1/4)/x^2]y=0\), with bracket at most \(5/4\). Integrate between successive zeros and apply the interval Dirichlet Poincaré inequality to get a gap at least \(2\pi/\sqrt5>2\). Thus the union of open \(1/10\)-neighborhoods of the relevant zeros occupies length at most \((1/5)(1+(K+1/5)/2)<K\) in \([K,2K]\). Choose \(r\) outside that union.

Each product factor has its minimum on \(|w|=r\) at \(w=r\). Those with \(\alpha\le r/2\) have absolute value at least one. For \(\alpha>2r\) their negative log is at most \(2r^2/\alpha^2\), with total \(O(r)\) by the uniform gap (at most one zero per interval of length one). For \(r/2<\alpha\le2r\) the factor is at least \(|\alpha-r|/(2r)\). In order of increasing distance from \(r\), the \(j\)-th of these distances is at least \(\max(1/10,j-1)\), because a radius-\(s\) interval has at most \(1+s\) zeros. Their total positive log loss is at most \(\sum_{j\ge1}\log^+(20r/j)\le\int_0^{20r}\log(20r/s)\,ds=20r\). Passing from finite products gives (1); if any of the three ranges has no zeros, its contribution is zero.

### 2. Entire harmonic interpolation of each joint mode

Let \(Y_{n,j}\) be a real orthonormal basis of spherical harmonics of degree \(n\), with sphere probability measure, and denote their homogeneous harmonic polynomial extensions by the same symbols. Put \(\nu=n+(p-2)/2\). For each \(n,k\ge0\), choose a radius \(r_{n,k}\in[k+1,2(k+1)]\) from (1), once and independently of the datum and of \(j\). Set
\[
 {\cal H}_{n,j,k}(x',z)=\frac{k!}{2\pi i}
   \int_{|\zeta|=r_{n,k}}
       \frac{Y_{n,j}(x')e^{z\zeta}
         J^\#_\nu(\zeta\sqrt{x'\cdot x'})}
        {\zeta^{k+1}J^\#_\nu(\zeta)}\,d\zeta.                         \tag{2}
\]
The square-root notation in (2) means the even power series, not a branch choice. With \(q=x'\cdot x'\) one has
\[
 \Delta_{x'}(q^mY_{n,j})=4m(n+p/2+m-1)q^{m-1}Y_{n,j}.
\]
It follows from the power series that the \(x'\)-factor in the numerator solves \((\Delta_{x'}+\zeta^2)u=0\). The factor \(e^{z\zeta}\) cancels the \(-\zeta^2\) in the full Laplacian. Integration therefore gives an entire harmonic function. If \(q=1\), the two normalized Bessel factors cancel *on the contour*; ordinary Cauchy coefficient extraction gives \({\cal H}_{n,j,k}(x',z)=Y_{n,j}(x')z^k\). No assumption is made about the poles enclosed by the contour before cancellation.

For each \(R\ge1\) there is \(A_R\) such that throughout \(\|x'\|,|z|\le R\),
\[
  |{\cal H}_{n,j,k}(x',z)|\le A_R^{n+k+1} .                          \tag{3}
\]
Indeed \(k!r_{n,k}^{-k}\le1\) and \(|\sqrt q|\le\|x'\|\), so the non-polynomial factors in (2) cost at most \(e^{(2R+C)r_{n,k}}\). The real sphere maximum of \(Y_{n,j}\) is at most \(\sqrt{d_n}\), where \(d_n\) is the degree-\(n\) spherical harmonic dimension: the sum of squares of the orthonormal basis is constant by rotations and integrates to \(d_n\). The real multilinear polarization formula bounds its associated symmetric form on real unit vectors by \((n^n/n!)\sqrt{d_n}\). Expand \(x'=u+iv\) in that form, with \(\|u\|,\|v\|\le R\), to bound the complex maximum by \((2eR)^n\sqrt{d_n}\) for \(n\ge1\), and treat \(n=0\) as constant. Since \(d_n\le \binom{n+p-1}{p-1}\), this establishes (3).

### 3. Summing arbitrary entire data

Expand \(F(x',z)=\sum_{m,k\ge0}P_{m,k}(x')z^k\), homogeneous of degree \(m\) in \(x'\). For arbitrary \(\rho>1,\sigma>0\), let \(M_{\rho,\sigma}=\sup_{\|x'\|\le\rho,\,|z|\le\sigma}|F(x',z)|\). Applying the two scalar Cauchy estimates to \(F(u\omega,z)\), \(|\omega|=1\) real, gives \(\sup_\omega|P_{m,k}(\omega)|\le M_{\rho,\sigma}\rho^{-m}\sigma^{-k}\). Let \(b_{n,j,k}\) be the coefficient of \(Y_{n,j}\) in the degree-\(k\) Taylor coefficient of \(F|_{S^{p-1}\times\mathbb C}\). A transverse homogeneous polynomial of degree \(m\) has spherical degrees at most \(m\), so
\[
  |b_{n,j,k}|\le\sum_{m\ge n}\|P_{m,k}\|_{L^2(S^{p-1})}
  \le \frac{M_{\rho,\sigma}}{1-\rho^{-1}}\rho^{-n}\sigma^{-k}.
\]
The series \(H=\sum_{n,j,k} b_{n,j,k}{\cal H}_{n,j,k}\) therefore converges normally on every compact by (3), taking \(\rho,\sigma>A_R\) and using the polynomial bound on \(d_n\). This estimate also proves compact-open continuity, and the coefficients depend only on the real trace by uniqueness of the Taylor coefficients in \(z\). On the real sphere times \(\mathbb C\), orthogonality and uniform convergence give \(H=F\). On the full complex quadric this follows also by holomorphic uniqueness from the real sphere, which is locally a maximally totally real submanifold. The quadric is connected: writing \(x'=u+iv\) gives \(u\cdot v=0\), \(\|u\|^2=1+\|v\|^2\), and \(\sqrt{1+t^2\|v\|^2}\,u/\|u\|+itv\) joins \(x'\) to the connected real sphere. In particular \((F-H)/(x'\cdot x'-1)\) extends holomorphically everywhere by local division along the smooth quadric. For real data one can symmetrize \(H(Z)\) with \(\overline{H(\bar Z)}\).

Subtract \(H\) from any classical Dirichlet solution and use the homogeneous circular continuation theorem of [Gardiner–Render, JMAA 433 (2016), Theorem 1](https://researchrepository.ucd.ie/server/api/core/bitstreams/cf264220-1c91-488f-ba02-dad4e0af2834/content#page=3). Exhaust an arbitrary interval by centered finite subintervals (translating the axial coordinate); the unique continuations on overlapping strips agree by harmonic identity. This proves the claimed all-solutions conclusion without any growth hypotheses.

### 4. Exact scope and source history

[Khavinson–Lundberg–Render, Potential Anal. 46 (2017), §4, PDF pp. 6–7](https://arxiv.org/pdf/1602.02837#page=7) explicitly ask whether every solution is entire for arbitrary entire data on an ellipsoidal cylinder. Their Theorem 1.1 constructs one entire solution for data of order less than one, and §4 cites spherical cylinders in \(\mathbb R^4\) as evidence using the reduction in [Khavinson (1991)](https://doi.org/10.1080/17476939108814489). The 1991 reflection result is about selected axial points in dimension four according to its author abstract; we credit the dimension-four indication in §4 and do not claim first priority for any precise consequence of that method there. The strip arbitrary-order case is [Khavinson–Lundberg–Render, Canad. Math. Bull. 60 (2017), Theorem 1](https://doi.org/10.4153/CMB-2016-018-x). [Render–Aldaz, Fischer decompositions for entire functions and the Dirichlet problem for parabolas, §1, p. 6](https://repositorio.uam.es/bitstreams/365d3834-6b19-49ad-915e-17a4e14a9b4a/download#page=7) repeat the unrestricted cylinder existence question, and [Aldaz–Render, Results Math. 81 (2026), discussion following Theorem 2](https://arxiv.org/pdf/2404.16735#page=2) reiterate the broader unrestricted quadratic version. A targeted search did not locate an arbitrary-order existence theorem for every circular dimension. The present result covers precisely the round subfamily, including all angular modes; the general noncircular ellipsoidal arbitrary-data problem is not asserted here.