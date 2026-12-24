# The finite square-torus earthworm exponent has negative sign

Research draft, 17 December 2026. Independent proof check passed; external review pending. This is the analytic input for the separate synchronization argument, not by itself a claim about finite-separation trajectories.

**Theorem.** Let \(D_R=(\mathbb C/R(\mathbb Z+i\mathbb Z))\setminus\overline{\mathbb D}\), with square side \(R>2\), and let \(H^R_x\) be the Brownian excursion endpoint measure at \(x\in\partial \mathbb D\) normalized by
\[
 H^R_x(F)=\lim_{s\downarrow0}s^{-1}\mathbb E_{x+s n(x)}F(B_{\tau_{\partial D_R}})
\]
for continuous \(F\) vanishing in a neighborhood of \(x\), where \(n(x)=x\) is the inward normal of \(D_R\). This is the regulator-local-time convention of \(dX_t=dB_t+n(X_t)dL_t\). Define the growth exponent per unit regulator local time by
\[
 \kappa_R=1+\frac1{2\pi}\int_0^{2\pi}
        \int_{\partial\mathbb D}\log|\cos(\phi-\theta)|
            H^R_{e^{i\theta}}(d e^{i\phi})\,d\theta .
\]
Then, as \(R\to\infty\),
\[
 \kappa_R=-36G_4^2R^{-8}+O(R^{-16})<0,\qquad
 G_4=\sum_{\omega\in(\mathbb Z+i\mathbb Z)\setminus\{0\}}\omega^{-4}>0 .
\]
The leading \(1\) is the unit circle's expansion contribution under external reflection; the orthogonal projection losses give the logarithmic term. The theorem determines the finite-torus analogue of the zero exponent for the exterior of a disc in the plane. It does not assert that the unbounded planar exterior has a nonzero exponent.

The square side in Burdzy–Chen–Pal is \(2\) and their deleted disc has radius \(r\). Brownian scaling \(r^{-1}X_{r^2t}\) gives our geometry with \(R=2/r\). Thus the sign pertains to the actual punctured-square-torus geometry used in their 2010/2013 Problem 1.3. See [Brownian earthworm, §1 and §2.3](https://arxiv.org/pdf/1011.5442#page=3) and [Burdzy–Chen–Jones, Proposition 2.3](https://arxiv.org/pdf/math/0501486#page=5) for the exact plane-exterior zero. The latter is not a finite square torus computation.

## 1. Even periodic principal parts and boundary scattering

Use indices \(m,n\in\{2,4,\ldots\}\) throughout. Let \(P_2(z)=\wp(z;R(\mathbb Z+i\mathbb Z))\), defined by the usual absolutely convergent corrected lattice sum
\[
 z^{-2}+\sum_{\omega\in R(\mathbb Z+i\mathbb Z)\setminus0}
    [(z-\omega)^{-2}-\omega^{-2}],
\]
and \(P_m(z)=\sum_{\omega\in R(\mathbb Z+i\mathbb Z)}(z-\omega)^{-m}\) for \(m\ge4\). These are holomorphic off the projected pole and periodic. For \(m=2\), periodicity also follows by differentiating the absolutely convergent corrected series to get a periodic derivative, and using evenness about zero (evaluate the constant translation difference at the opposite half-periods). For \(|z|<R\) away from zero, subtract the constant Laurent coefficient \(p_m\) to get
\[
 P_m(z)-p_m=z^{-m}+\sum_{n\ge2,\ n\ {\rm even}} C_{nm}z^n,
 \qquad
 C_{nm}=\binom{m+n-1}{n}R^{-m-n}G_{m+n},
 \quad G_j=\sum_{\omega\in(\mathbb Z+i\mathbb Z)\setminus0}\omega^{-j}.
\]
For \(m=2\), \(p_m=0\); for \(m\ge4\), it is \(R^{-m}G_m\). This is termwise binomial expansion, since \(m+n\ge4\); odd \(n\) vanish by inversion of the lattice. Reflection makes \(C\) real, and rotation by \(i\) gives \(C_{nm}=0\) unless \(m+n\) is divisible by four. The uniform bound \(|C_{nm}|\le M(2/R)^{m+n}\), \(M=\sum_{\omega\ne0}|\omega|^{-4}<\infty\), yields operator norm \(O(R^{-4})\) both on \(\ell^\infty\) and \(\ell^2\), and the same bound for its Hilbert–Schmidt norm.

Let \(N\) be diagonal multiplication by \(m\) in mode \(m\), and \(\mathcal D_R\) the outward Dirichlet-to-Neumann map of \(D_R\), thus \(-\partial_{|z|}\) on the circle. Suppose first that the real cosine and sine coefficients \(d=(d_m)\) are rapidly decaying, as for trigonometric polynomials or the Abel-regularized data below. For cosine data use the real part of \(\sum_m b_m(P_m-p_m)\) with \(b=(I+C)^{-1}d\); for sine data use the real part of \(i\sum_m b_m(P_m-p_m)\) with \(b=(I-C)^{-1}d\). These harmonic series converge normally inside \(D_R\): on a compact set at distance \(1+\epsilon\) from the nearest lattice point, \(\sum_{m\ge4}|P_m-p_m|\) converges locally uniformly by summing \(|z-\omega|^{-4}(1+\epsilon)^{4-m}\) and the constants. Near the unit circle \(b-d\) decays geometrically and the positive Laurent expansions converge absolutely with derivatives on a fixed smaller annulus (for instance \(1/2<|z|<2\), for \(R\) sufficiently large). The coefficient choices give exactly the stated boundary values because the real part of \(z^{-m}\) matches that of \(z^m\), whereas the real parts of \(i z^{-m}\) and \(i z^m\) are opposite. Uniqueness of the Dirichlet solution identifies these with the harmonic extensions. Constants have zero Neumann image.

Taking the indicated normal derivative gives the cosine and sine matrices
\[
 D_{\cos}=N(I-C)(I+C)^{-1},\qquad
 D_{\sin}=N(I+C)(I-C)^{-1}.
\]
In the planar exterior problem both matrices are \(N\). Their average on \(D_R\), minus \(N\), is
\[
 2N C^2(I-C^2)^{-1}.
\]
The torus–plane differences in each individual matrix are smoothing: their entries are bounded by a constant times \(n (2/R)^{n+m}\). This follows directly by inserting the entrywise geometric bounds into the Neumann series for \(C(I\pm C)^{-1}\).

## 2. Averaging the moving logarithm and determining the sign

For \(0<a<1\), take \(f_{\theta,a}(\phi)=\log|1+a^2e^{-2i(\phi-\theta)}|-\log2\). Its \(m\)-mode amplitude multiplying \(\cos m(\phi-\theta)\) is
\[
 c_{m,a}=\frac{(-1)^{m/2-1}a^m}{m/2}.
\]
In the planar exterior, its Neumann value at \(\phi=\theta\) is \(2a^2/(1+a^2)\), by differentiating the exterior harmonic logarithm along the radius. Evaluate at \(\phi=\theta\) and average over \(\theta\) on the torus exterior too. Orthogonality in \(\theta\) makes the two matrices contribute half their \(m\)-diagonal each, so
\[
 \frac1{2\pi}\int_0^{2\pi}
  (\mathcal D_R-\mathcal D_{\rm plane}) f_{\theta,a}(e^{i\theta})\,d\theta
 =4\sum_{m\ge2,\ m\ {\rm even}}(-1)^{m/2-1}a^m
          [C^2(I-C^2)^{-1}]_{mm}.
\]
There is no first-order \(C\) term; it cancels between sine and cosine. All sums for the difference are dominated by the geometric entrywise estimate from §1.

For the data used here, the ordinary excursion integral of \(f(y)-f(x)\) is \(-\mathcal D_R f(x)\), by the Poisson representation and the defining inward normal limit: the difference vanishes quadratically at \(x\). To justify passing the defining off-diagonal limit to this ordinary integral, stop the interior Brownian motion started at \((1+s)e^{i\theta}\) when it hits the unit circle or the radius \(r_0\in(1,R/2)\). Its inner-hit distribution before \(r_0\) is bounded by the unrestricted planar exterior Poisson density, at relative angle \(u\) bounded by \(Cs/(s^2+u^2)\) by disc inversion. Its chance of reaching \(r_0\) first is \(\log(1+s)/\log r_0=O(s)\). Thus after division by \(s\), the cutoff \(|u|\le\delta\) costs \(O(\delta)+O(\delta^2)\) for any uniformly \(O(u^2)\) integrand there. This also bounds the limiting endpoint density by \(C/u^2+C\) locally (the outer-hit part has a smooth bounded reentry density by compactness and the Poisson kernel off the boundary). The endpoint density is smooth off the diagonal, by the standard smooth-boundary harmonic kernel estimate. Near \(\phi=\theta\) the boundary difference \(f_{\theta,a}(\phi)-f_{\theta,a}(\theta)\) is \(O(|\phi-\theta|^2)\) uniformly for \(a\ge1/2\). Off the diagonal \(|f_{\theta,a}(\phi)|\le C+|\log|\cos(\phi-\theta)||\), since \(|1+a^2e^{-2iu}|^2=(1-a^2)^2+4a^2\cos^2u\). Dominated convergence therefore gives the excursion integral for \(f_\theta=\log|\cos(\phi-\theta)|\) as \(a\uparrow1\). In particular the \(1\) in \(\kappa_R\) cancels the plane value, leaving
\[
 \kappa_R=-4\sum_{m\ge2,\ m\ {\rm even}}(-1)^{m/2-1}
            [C^2(I-C^2)^{-1}]_{mm}.
\]

The sum with \(C^2\) alone has leading entry \(C_{22}^2=9G_4^2R^{-8}\). All other pairs \((m,n)\) in its diagonal expansion either vanish by square symmetry or have \(m+n\ge8\); their total absolute contribution is \(O(R^{-16})\) by the geometric bound. Also \(C^2(I-C^2)^{-1}-C^2=C^4(I-C^2)^{-1}\) has trace norm \(O(R^{-16})\), from the Hilbert–Schmidt bound, the operator-norm bound, and the resolvent estimate. Finally the four axes contribute \(4\zeta(4)\) to \(G_4\), while the absolute sum off the axes is at most \(4\sum_{j,k\ge1}(j^2+k^2)^{-2}\le\zeta(2)^2<4\). The strict positivity and claimed coefficient follow.

**Priority scope.** Searches on Brownian earthworm, the 2013 Problem 1.3, the punctured square torus and reflected-flow Lyapunov exponents (including recent preprint indexes) did not locate the finite-square-torus sign. BCJ compute exactly zero for the unbounded Euclidean exterior, which is the limiting value of this computation. Ordinary exterior synchronization and original higher-dimensional claims are outside this note.
