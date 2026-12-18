# The sharp inverse-norm exponent for a bounded analytic semigroup

Let \(0<\theta\le\pi/2\) and let \(T\) be a complex Banach-space \(C_0\)-semigroup with a holomorphic extension to \(|\arg z|<\theta\), uniformly bounded there by \(C\ge1\). Suppose \(T(a)\), at some \(a>0\), is bounded below by \(c>0\). Then its generator \(A\) is bounded, \(T(a)\) is invertible, and, writing \(M=\|T(a)^{-1}\|\),
\[
 \boxed{\quad a\|A\|\ \lesssim_\theta\
 C\,\bigl(1+\log(CM)\bigr)^{\,2-2\theta/\pi}.\quad}
\tag{1}
\]
Here \(CM\ge1\). For every fixed \(\theta\), the power \(2-2\theta/\pi\) is optimal already among sector-contractive semigroups on a complex Hilbert space (\(C=1\)). More precisely the supremum of \(a\|A\|\) in that class under \(\|T(a)^{-1}\|\le M\) is comparable, up to constants depending on \(\theta\), to \((\log M)^{2-2\theta/\pi}\) as \(M\to\infty\). Uniformity as \(\theta\downarrow0\) is not asserted. This is an analytic companion to the Kingman cubic-log bound, not a claim to improve the cubic logarithm in the full nonanalytic \(\ell^1\) Markov class.

## 1. A polynomial derivative at a sector tip

Put \(K_\theta=\{re^{i\phi}:0\le r\le1,\ |\phi|\le\theta\}\) and \(\lambda=\pi/(2\pi-2\theta)\). For a polynomial \(p\) of degree at most \(n\), \(n\ge1\),
\[
 |p'(0)|\le b_\theta n^{1/\lambda}\|p\|_{K_\theta}.
\tag{2}
\]
For completeness, take a fixed closed disk of positive radius in \(K_\theta\). The Cauchy coefficient bounds about its center give \(|p(z)|\le b_\theta^{\,n}\|p\|_{K_\theta}\) for \(|z|\le1/2\), after increasing \(b_\theta\) to absorb the sum of \(n+1\) coefficient bounds. Thus the subharmonic function \(u=\log(|p|/\|p\|_{K_\theta})\) is nonpositive on the sides of the complementary wedge and bounded by \(O_\theta(n)\) on the whole disk of radius \(1/2\). We may assume \(p\ne0\).

In that wedge truncated at radius \(r_0=1/2\), write \(\psi=\arg z-\theta\in(0,2\pi-2\theta)\). Its harmonic measure of the outer arc is
\[
 h(r,\psi)=\frac4\pi\sum_{\substack{j\ge1\\ j\ {\rm odd}}}
      \frac{(r/r_0)^{j\lambda}\sin(j\lambda\psi)}j .
\]
This is the sine solution with boundary values zero on the radial sides and one in the interior of the arc; this standard Dirichlet solution follows by separation of variables or conformally mapping the wedge to a half-disk. Only its bound \(|h|\le O_\theta(r^\lambda)\) for \(r\le r_0/2\) is needed. The maximum principle gives \(u\le O_\theta(n)h\); one can first cut out a small inner circle of radius \(\eta\) and add the harmonic barrier \(O_\theta(n)\log(r_0/r)/\log(r_0/\eta)\), then let \(\eta\downarrow0\). At the endpoints of the outer arc \(u\) is upper semicontinuous and nonpositive because they belong to \(K_\theta\), so the jumps in the Dirichlet data have no effect. Inside \(K_\theta\), \(u\le0\) directly. Taking a circle of radius \((r_0/2)n^{-1/\lambda}\) and applying Cauchy's derivative formula proves (2).

## 2. Inverse growth forced by analyticity

The Cauchy bound gives \(\|T'(a)\|\le C/(a\sin\theta)\). For \(x\in D(A)\), \(T'(a)x=T(a)Ax\) and hence \(c\|Ax\|\le C\|x\|/(a\sin\theta)\). Closedness and density imply that \(A\) has domain the whole space and is bounded. Consequently \(T(z)=\mathrm e^{zA}\) on the sector and \(M\) is well defined. Since \(A\) is bounded, continuity makes the same forward bound valid at the boundary of the sector. More generally Cauchy at \(a\) on the inscribed disk gives
\[
 \|A^k\mathrm e^{aA}\|\le C k! (a\sin\theta)^{-k}.
\tag{3}
\]

Put \(\nu=1/\lambda=2-2\theta/\pi\). Choose unit \(x\) and a unit functional \(\varphi\) with \(|\varphi(Ax)|=\alpha>0\) arbitrarily close to \(\|A\|\). The Taylor polynomial \(p\) of degree \(k-1\) of \(\varphi(\mathrm e^{zA}x)\) has \(p'(0)=\varphi(Ax)\). Taylor's remainder integrated along the straight segment from \(0\) to any \(z\in L K_\theta\) gives
\[
 \|p\|_{L K_\theta}\le C+C\|A^k\|L^k/k!.
\]
For \(k\ge2\), inserting this in (2) with \(L=2 b_\theta C(k-1)^\nu/\alpha\) and letting \(\alpha\uparrow\|A\|\) yields
\[
 \|A^k\|\ge k!\left(\frac{\|A\|}{2b_\theta C(k-1)^\nu}\right)^k.
\]
Combine with \(\|A^k\|\le M\|A^k\mathrm e^{aA}\|\) and (3):
\[
 a\|A\|\le \frac{2b_\theta C}{\sin\theta}\,(k-1)^\nu(CM)^{1/k}.
\]
As \(CM\ge1\), choose \(k=\max(2,1+\lceil\log(CM)\rceil)\) to obtain (1).

## 3. Sharpness from fractional integration

For \(0<\theta<\pi/2\), put \(\beta=1-2\theta/\pi\in(0,1)\). On \(L^2(0,1)\) take the bounded nonzero fractional Volterra operator
\[
 (V_\beta f)(x)=\frac1{\Gamma(\beta)}
                  \int_0^x(x-y)^{\beta-1}f(y)\,dy,\qquad A=-V_\beta.
\]
Its numerical range is contained in the closed sector of half-angle \(\beta\pi/2\). Indeed, extend \(f\) by zero to the line and first insert \(e^{-\epsilon(x-y)}\) in the kernel, \(\epsilon>0\). The full-line convolution multiplier \((\epsilon+i\xi)^{-\beta}\) has argument in that sector, and Plancherel gives the corresponding numerical range property when tested against the zero extension. Under restriction to \((0,1)\) the damped kernels tend in operator norm to \(V_\beta\) by the \(L^1(0,1)\) kernel bound and Young's inequality. This proves the closed numerical-sector claim. Thus \(zV_\beta\) is accretive for \(|\arg z|\le\theta\), and differentiation of \(\|\mathrm e^{-r zV_\beta}f\|_2^2\) in \(r\ge0\) gives \(\|\mathrm e^{-zV_\beta}\|\le1\) on the entire closed sector.

The beta-integral identity gives \(V_\beta^k=V_{k\beta}\) and \(\|V_{k\beta}\|\le1/\Gamma(1+k\beta)\) by Young on the interval. Hence for \(a\ge1\)
\[
 \|\mathrm e^{aV_\beta}\|\le
 \sum_{k\ge0}\frac{a^k}{k!\Gamma(1+k\beta)}
 \le \exp\!\left(d_\beta a^{1/(1+\beta)}\right).
\tag{4}
\]
For the last inequality, Stirling bounds the \(k\)-th term, \(k\ge1\), by \(D_\beta^k a^k/k^{(1+\beta)k}\), with a fixed \(D_\beta\). Put \(R=(D_\beta a)^{1/(1+\beta)}\). For \(k\le2R+1\), each term is at most \(\exp((1+\beta)R/\mathrm e)\), by maximizing \(s\log(R/s)\); the remaining tail is geometric. Absorb the prefactor for \(a\ge1\). As \(1+\beta=\nu\), taking \(a\) a sufficiently small constant times \((\log M)^\nu\) proves sharpness of the exponent since \(\|V_\beta\|>0\) is fixed. For \(\theta=\pi/2\) take \(A=-I\), with \(M=e^a\).

The angle of fractional integration and the polynomial derivative mechanism are classical ingredients, proved here for exact normalization. The claimed new connection is the sharp fixed-sector exponent for the **inverse of the time map**, \(T(a)^{-1}=\mathrm e^{-aA}\). For example [Gomilko–Zwart–Besseling (2011)](https://doi.org/10.4064/sm206-3-3) and [Batty–Gomilko–Tomilov (2024)](https://doi.org/10.1007/s00028-024-00979-2) concern the semigroup generated by the inverse of the generator, not this time-map inverse. A targeted search did not find this exact sector exponent. It is not a separate claimed solution of the already resolved Kendall conjecture.
