# Both ends of the Brownian-sheet strip persistence exponent
Research draft for independent mathematical and priority review. This addresses the wide-strip interpretation of Khoshnevisan's Open Problem 2 and gives a separate sharp narrow-strip expansion. It neither evaluates the two-dimensional pressure numerically nor addresses Brownian-sheet local-time problems.

## 1. Statement and exact historical scope
Let \(B\) be standard two-parameter Brownian sheet and \(M_{a,b}=\sup_{(s,t)\in[a,b]\times[0,1]} B_{s,t}\), \(0<a<b\). Define the already known exponent by
\[
 \theta(a,b)=\lim_{\epsilon\downarrow0}
 \frac{-\log\Pr(M_{a,b}<\epsilon)}{\log(1/\epsilon)}.
\]
Write \(\ell=\log(b/a)\), \(\delta=\sqrt{b/a-1}\), and let \(\Theta>0\) be the per-area zero-level persistence pressure of the stationary centered unit-variance Gaussian field \(X\) with covariance \(e^{-(|x-x'|+|t-t'|)/2}\). Then
\[
 \begin{split}
 \theta(a,b)&=1+\frac{2}{\pi}\delta+O(\delta^2)
      &&(\delta\downarrow0),\\
 \theta(a,b)&=2\Theta\ell+O(\log(2+\ell))
      &&(\ell\to\infty),
 \end{split} \tag{1}
\]
and the remainder in the second line is nonnegative. By Molchan, \(2\Theta\) is the older limiting coefficient of \(-\log\Pr(\sup_{[0,1]^2}B\le\epsilon)\) divided by \(\log^2(1/\epsilon)\).

**Sources.** [Csáki–Khoshnevisan–Shi, SPA 90 (2000), Theorem 1.1 and Remarks 1.2–1.4](https://www.renyi.hu/~csaki/pdf/bsheet.pdf#page=3) prove the existence of \(\theta\), give the two-endpoint wedge lower bound \(\theta\ge\pi/(\pi-\arctan\delta)=1+\delta/\pi+O(\delta^2)\), and explicitly note \(\theta(a,b)=\theta(1,b/a)\). Their [§3](https://www.renyi.hu/~csaki/pdf/bsheet.pdf#page=9) already uses the stationary OU-strip mechanism. We do not count these as new. [Khoshnevisan's Swiss Probability Seminar (June 30, 2001), Open Problem 2, PDF p.7](https://www.math.utah.edu/~davar/transparencies/SPS.pdf#page=7) asks whether \(\theta(a,b)\to\infty\) “as \(a\to\infty\)” and how fast. Taken without a relation between \(b\) and \(a\) it cannot be true, e.g. \(b=2a\); with \(b\) fixed it is not an allowed limit. The wide aspect ratio \(b/a\to\infty\) is the nontrivial width formulation. The second line of (1) gives its exact leading growth, and the first line gives the opposite endpoint, in particular doubling the lower coefficient furnished by the old wedge bound. [Molchan's Theorems 1 and 5](https://arxiv.org/pdf/2107.14017#page=3) give \(\Theta\) and the supremum normalization, not these strip-width asymptotics. The bare wide-strip pressure limit follows from Molchan and the elementary tiling sandwich in §2. The new quantitative wide claim is the one-sided logarithmic error, while near coincident endpoints the first-order coefficient is identified. Targeted searches did not locate either quantitative expansion.

## 2. Strip-to-sheet correspondence and the wide end
Put \(P_h(\ell,T)=\Pr(X\le h\text{ on }[0,\ell]\times[0,T])\) and
\[
 \eta_\ell(h)=\lim_{T\to\infty}-T^{-1}\log P_h(\ell,T),\qquad \eta_\ell=\eta_\ell(0).
\]
The limit is the infimum in \(T>0\) by stationarity and Slepian association. Finite box probabilities are positive: condition on \(X(0,0)\), whose covariance with every point of the box is bounded below, and take this scalar sufficiently negative after conditioning on the continuous independent remainder. One has \(\eta_\ell(h)\to\eta_\ell\) as \(h\downarrow0\). For completeness, on the box a Cameron–Martin profile \(\psi(x)=E[X(x)Z]\ge h\) is supplied by \(Z=h c^{-1}\int_{[-1,\ell+1]\times[-1,T+1]}X\), with \(c=\int_{[-1,1]^2}\operatorname{Cov}(X(0),X(u))\,du>0\). Its variance is at most \(C h^2(\ell+2)(T+2)\). The tilt by \(e^{-Z-EZ^2/2}\) and Hölder with \(q=1+1/h\) give \(P_h\le P_0^{1-1/q}e^{(q-1)E Z^2/2}\). Take the pressure and then \(h\downarrow0\).

The Lamperti transform \(X(x,u)=a^{-1/2}e^{-x/2+u/2}B(ae^x,e^{-u})\) has the stated covariance. The sheet threshold \(e^{-r}\) becomes \(a^{-1/2} e^{-x/2+u/2-r}\). On \(u\le(2-\kappa)r\) it is at most any fixed \(h>0\) for large \(r\); this gives a lower bound \((2-\kappa)\eta_\ell(h)\) on the logarithmic probability rate. For the other direction require \(X\le0\) through \(T=(2+\kappa)r\). On the unit time block starting at \(T+j\), the later threshold is at least \(b^{-1/2}e^{\kappa r/2+j/2}\). Borell's inequality for the stationary strip of fixed width gives a total probability \(O_{\ell,a,b}(\exp[-c_b e^{\kappa r}])\) that any such block exceeds half its minimum threshold. This error can be subtracted from \(P_0(\ell,T)\), which is at least \(e^{-C_\ell(1+T)}\). Let \(h,\kappa\downarrow0\) to obtain the old correspondence \(\theta(a,b)=2\eta_\ell\), for strict or weak small thresholds.

Write \(a_L=-L^{-2}\log P_0(L,L)\). Tiling a large square by width-\(\ell\) strips gives \(\Theta\le\eta_\ell/\ell\), while tiling the strip by side-\(\ell\) squares gives \(\eta_\ell\le a_\ell\ell\); both follow from association, covering any overhang by an extra tile. We recall the short quantitative finite-box bound used also for the positive-sojourn problem:
\[
 a_L\le \Theta(1+g/L)^2\left(1+\frac{2}{e^{g/2}-1}\right)^2. \tag{2}
\]
Indeed pack side-\(L\) boxes on a grid with step \(L+g\). In one dimension the OU covariance between two disjoint intervals factors through their two closest endpoints, so the cross operator between their Gaussian linear spans has norm at most \(e^{-\text{gap}/2}\) by Cauchy–Schwarz. The product field tensorizes this bound, with norm at most \(e^{-(g/2)\|i-j\|_1}\) for the boxes indexed \(i,j\). Whiten each finite grid in its own box; the Schur bound on the whitened off-diagonal covariance blocks gives full covariance at most \(K_g I\), \(K_g=(1+2/(e^{g/2}-1))^2\). The [Gaussian Hölder inequality of Chen–Dafnis–Paouris, Theorem 1(i)](https://arxiv.org/pdf/1306.2410#page=2) bounds the probability for \(N\) boxes by \(P_0(L,L)^{N/K_g}\), first for finite meshes and then for nested dense meshes by continuity. There are asymptotically \((L+g)^{-2}\) boxes per unit area. This is (2). Take \(g=2\log(2+L)\) to obtain the wide result.

## 3. Narrow strips are small random downward walls for one OU process
The stationary strip process has, in law, the exact independent decomposition
\[
 X(x,t)=e^{-x/2}\big(Z_t+\delta\, W((e^x-1)/(e^\ell-1),t)\big),\quad 0\le x\le\ell.
 \tag{3}
\]
Here \(Z\) is a standard stationary OU with covariance \(e^{-|t-u|/2}\); \(W\) has covariance \((s\wedge s')e^{-|t-u|/2}\) and is independent of \(Z\). This follows by covariance multiplication; in particular each \(W(\cdot,t)\) is standard Brownian motion on \([0,1]\).

For nested finite \(s\)-grids becoming dense and containing zero, write \(W(s_i,t)=v_i\cdot Y_t\), where \(Y\) is standard isotropic OU in the span of the \(v_i\), with independent coordinates, \(\|v_i\|\le1\), and \(v_0=0\). Set \(M_N(y)=\max_i v_i\cdot y\), a nonnegative function with Lipschitz constant at most one. Under a simultaneous Brownian coupling \(M_N\uparrow M=\sup_{s\in[0,1]}W(s,0)\), so \(E M_N\to E M=\sqrt{2/\pi}\) by the reflection principle, and the moments and tails of \(M_N\) are uniformly bounded by those of \(M\).

The finite-grid zero-persistence event is survival in the open cone
\(D_{\delta,N}=\{(z,y):z<-\delta M_N(y)\}\)
for an isotropic OU with generator \(\tfrac12\Delta-\tfrac12 x\cdot\nabla\). Indeed, each active wall is a nonzero linear functional of this diffusion; after hitting it before the endpoint its one-dimensional OU projection crosses immediately a.s. by strong Markov and the Brownian short-time oscillation. The starting and terminal laws put no mass on the finitely many walls. Thus the closed persistence convention agrees in probability. Let \(L_D\) be the nonnegative Dirichlet generator and \(E_D(f)=\tfrac12\int|\nabla f|^2\,d\gamma\) on the Gaussian Sobolev space with zero trace on this Lipschitz domain. The survival probability is \(\langle\mathbf 1_D,e^{-TL_D}\mathbf 1_D\rangle\). It is bounded above by \(\exp[-T\inf E_D(f)/\|f\|_2^2]\), and every test \(0\le f\le K\mathbf 1_D\) gives the lower bound \(K^{-2}\|f\|_2^2 \exp[-TE_D(f)/\|f\|_2^2]\) by positivity and spectral Jensen. We use only finite-dimensional killed OU forms, and both inequalities below are uniform in grid size.

Let \(c_0=1/\sqrt{2\pi}\). The untruncated test \(f=(-z-\delta M_N(y))_+\) has
\[
 \|f\|_2^2=\tfrac12-2c_0\delta E M_N+O(\delta^2),\qquad
 E_D(f)\le\tfrac14-\tfrac12c_0\delta E M_N+O(\delta^2).
\]
For the norm, \(A(a)=E[(-Z-a)_+^2]\) has \(A(0)=1/2,A'(0)=-2c_0\) and bounded second derivative for \(a\ge0\). The gradient bound follows from \(E_D(f)\le(1+\delta^2)E[\Phi(-\delta M_N)]/2\) and Taylor's formula. All moment errors are uniform in \(N\). Truncate the test from above at \(K_\delta=\sqrt{8\log(1/\delta)}\), changing its squared norm by \(o(\delta^2)\) because \(M_N\ge0\), and only decreasing energy. The resulting Rayleigh quotient is at most \(\tfrac12+c_0\delta E M_N+C\delta^2\), with squared norm at least \(1/4\) for small \(\delta\).

For the matching lower bound, first let \(\lambda(a)\) be the one-dimensional ground Dirichlet value on \(z<-a\). Translate \(u=z+a<0\), and absorb the Gaussian density change by multiplication by \(e^{a u/2-a^2/4}\). Integration by parts with zero boundary trace gives the transformed quadratic form
\[
 E_{(-\infty,0)}(v)+\frac{a}{4}\int_{u<0}(-u)|v(u)|^2\,d\gamma(u)+\frac{a^2}{8}\|v\|_2^2 .
\]
The half-line ground state is \(v_0(u)=\sqrt2(-u)\), eigenvalue \(1/2\); the gap to the second state is one by the odd Hermite eigenfunctions. The first expectation of \((-u)/4\) in \(v_0\) is \(c_0\). Write a normalized \(v=bv_0+w\), \(w\perp v_0\); the base energy is at least \(1/2+\|w\|_2^2\), and the positive potential is at least \(c_0|b|^2-C\|w\|_2\) before multiplication by \(a\), since \((-u)v_0\) lies in \(L^2(\gamma)\). Completing the square gives \(\lambda(a)\ge1/2+c_0 a-Ca^2\) for small \(a\), and the ground-state test gives the opposite up to \(O(a^2)\). By increasing \(C\) the lower bound holds for every \(a\ge0\), using \(\lambda(a)\ge1/2\) by domain monotonicity.

Extend a normalized cone test \(f\) by zero. Its \(z\)-sections for almost every \(y\) have zero trace at the moving wall, by one-dimensional Sobolev slicing. Put \(V_\delta(M)=(c_0 M-C\delta M^2)_+\), so the slice contributes at least \(\tfrac12+\delta V_\delta(M)\) per unit norm. Let \(f_* = E_y f\), \(w=f-f_*\), \(s=\|w\|_2\). The \(y\)-energy is at least \(s^2/2\) by Gaussian Poincaré, and \(\|f_*\|_2^2=1-s^2\). Nonnegativity of \(V_\delta\) bounds the weighted norm from below by
\[
 \int V_\delta(M_N)|f|^2\,d\gamma
 \ \ge\ (E V_\delta(M_N))(1-s^2)-2\|V_\delta(M_N)\|_2 s .
\]
Indeed the cross term is bounded by the \(L^2\) norm of \(V_\delta(M_N) f_*(z)\) times \(s\). The \(L^2\) norm of \(V_\delta(M_N)\) is uniformly bounded, and its mean is at least \(c_0 E M_N-C\delta E M_N^2\). Combining \(s^2/2\) with the linear loss in \(\delta s\) gives \(E_D(f)\ge\tfrac12+c_0\delta E M_N-C'\delta^2\) for all tests. No uniform smoothness of the cone walls is needed.

Apply the two semigroup estimates, then let the mesh become dense at each fixed \(T\). The finite-grid events decrease to \(P_0(\ell,T)\) by continuity, and the prefactor \(1/(4K_\delta^2)\) in the survival lower estimate does not depend on the grid. Now let \(T\to\infty\). We obtain
\(\eta_\ell=\tfrac12+c_0 \delta \sqrt{2/\pi}+O(\delta^2)=\tfrac12+\delta/\pi+O(\delta^2)\).
This proves the narrow expansion after the factor two from §2.