# Spectrum of the weighted Berezin transform on Euclidean $L^p$ of the disk

**Proven scope and source.** In [Kehe Zhu, Theory of Bergman Spaces, §6, p.5](https://math.albany.edu/topics/zhu/bergmankz.pdf#page=5), the question is the spectrum and eigenvalues of the Berezin transform of **functions** on $L^p(\Omega,dv)$, not the Berezin symbol of a single Toeplitz operator. The theorem below answers that question on the disk, its smooth simply connected conformal images, and independent standard power weights on the disk. It does not answer arbitrary-domain scope.

**Prior distinctions.** Lee's [1999 Theorem 2.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/44FC5FB21F1392CE2AF7294D75FDF6D5/S0004972700032561a.pdf/div-class-title-properties-of-the-berezin-transform-of-bounded-functions-div.pdf#page=3) gives the spectrum on $L^\infty$ or invariant Haar $L^1$ of the ball and uses the invariant radial convolution algebra; that argument is the antecedent to the weighted algebra below. The spherical multiplier itself is classical (e.g. [Peetre, *The Berezin transform and Ha-plitz operators*, JOT 24 (1990), pp.165–186, §7](https://mathjournals.org/jot/1990-024-001/1990-024-001-013.html), and [Das–Lal, 2013, invariant $L^2$](https://www.academia.edu/85394797/Algebraic_and_ergodicity_properties_of_the_Berezin_transform)). For exact precedent to the eigenvalue proof, [Hedenmalm–Korenblum–Zhu, Theory of Bergman Spaces (2000), §2.2, Props. 2.7, 2.10 and Thm. 2.11](https://ebooks.karbust.me/Mathematics/Haakan%20Hedenmalm%2C%20Boris%20Korenblum%2C%20Kehe%20Zhu%20-%20Theory%20of%20Bergman%20Spaces%20%282000%29%20%5B978-1-4612-0497-8%5D.pdf#page=46) use the invariant-Laplacian product and bounded restriction to the ordinary $L^1$ **fixed-point** space to characterize harmonicity, not the Euclidean $L^p$ spectrum and every eigenvalue. Boundedness for standard power weights is classical (Zhu, *Operator Theory in Function Spaces*, 2nd ed., Theorem 3.11, also cited in [He et al., 2026](https://link.springer.com/article/10.1007/s00041-026-10292-w)); [Karapetyants–Mirotin (2023), §§3–4](https://doi.org/10.1002/mma.9318) treat weighted boundedness and approximate identities in a more general class, not the spectrum here. The norm already equals the displayed spectral radius in the classical unweighted special cases; see Dostanić (2008) in the disk and [Marković, Corollary 2.6](https://arxiv.org/abs/1312.6530) for standard ball cases. The new statement computes the spectra rather than that norm. A targeted check of those sources and references did not find the weighted Euclidean $L^p$ spectrum, point spectrum and Fredholm spectrum computed together or the full finite Euclidean $p$ strip formula.

## 1. Statement

Normalize planar area by $dA=dx\,dy/\pi$ on $\mathbb D$, and put $dA_\gamma=(\gamma+1)(1-|z|^2)^\gamma dA$ for $\gamma>-1$. For $\alpha,\beta>-1$ and $1\le p<\infty$, let $B_\kappa$ be the Berezin transform attached to $A^2_\alpha$, acting on $X=L^p(dA_\beta)$, where
\[
\kappa=\alpha+2,\qquad \sigma=1+(\beta+1)/p,\qquad
(B_\kappa f)(z)=(\kappa-1)(1-|z|^2)^\kappa
 \int_{\mathbb D}\frac{f(w)(1-|w|^2)^\alpha}{|1-z\bar w|^{2\kappa}}\,dA(w).
\]
It is bounded precisely when $\sigma<\kappa$. In that case set
\[
m_\kappa(s)=\frac{\Gamma(\kappa+s-1)\Gamma(\kappa-s)}
{\Gamma(\kappa-1)\Gamma(\kappa)} .
\]
Then
\[
\begin{aligned}
\operatorname{spec}(B_\kappa)
 &=\operatorname{spec}_{\mathrm{Fredholm\,ess}}(B_\kappa)
 =\{0\}\cup\{m_\kappa(s):1-\sigma\le\Re s\le\sigma\},\\
\operatorname{spec}_{\mathrm{pt}}(B_\kappa)
 &=\{m_\kappa(s):1-\sigma<\Re s<\sigma\}.
\end{aligned}
\]
Every eigenvalue has infinite-dimensional eigenspace. The spectral radius is $m_\kappa(\sigma)>1$. The original unweighted Euclidean disk case is $\alpha=\beta=0$, so $\sigma=1+1/p$ and $p>1$. The same unweighted answer holds on every conformal image $\Omega=\psi(\mathbb D)$ for which $\psi'$ is bounded above and away from zero; this includes bounded simply connected $C^{1,\eta}$ Jordan domains for $\eta>0$.

## 2. Spherical functions and the weighted representation

Use hyperbolic distance of curvature $-1$, write $r=d(0,z)$, and let $d\tau=dA/(1-|z|^2)^2$. In polar coordinates $d\tau=\tfrac12\sinh r\,dr\,dm(\theta)$, where $dm(\theta)=d\theta/(2\pi)$ and $\cosh r=(1+|z|^2)/(1-|z|^2)$. For normalized hyperbolic circle averaging $A_t$ at distance $t$ from the evaluation point, the expression for the transform above is the radial kernel
\[
k_\kappa(t)=(\kappa-1)\operatorname{sech}^{2\kappa}(t/2),\qquad
B_\kappa=\int_0^\infty k_\kappa(t) A_t\,\tfrac12\sinh t\,dt .
\tag{1}
\]
In particular $\int k_\kappa\,d\tau=1$. For a radial kernel $k$ write $T_k f(x)=\int k(d(x,y))f(y)\,d\tau(y)$.

Let $P_\xi(z)=(1-|z|^2)/|z-\xi|^2$ be the usual Poisson kernel at $\xi\in\mathbb T$. Set
\[
\phi_s(r)=\int_{\mathbb T}P_\xi(z)^s\,dm(\xi)
=\int_0^{2\pi}(\cosh r+\sinh r\cos\theta)^{-s}\,dm(\theta).
\]
With $\Delta$ the hyperbolic Laplacian, $\Delta P_\xi^s=s(s-1)P_\xi^s$. For example an isometry to the upper half-plane sends this Poisson kernel to a constant multiple of the height, whose $s$ power satisfies the identity. The unique smooth radial solution of $\Delta u=s(s-1)u$ normalized by $u(0)=1$ is $\phi_s$: the radial ODE is $(\sinh r\,u')'=s(s-1)\sinh r\,u$ with $u'(0)=0$. Double integration gives local uniqueness (the Volterra integral operator has norm $O(r^2)$ on a small initial interval), then ordinary ODE uniqueness continues it. Thus $\phi_s=\phi_{1-s}$. Moreover the circle mean of any smooth solution of this eigen-equation about any $x$ is $\phi_s(t)u(x)$, because translation by an isometry and rotation averaging at the origin preserve the equation and give its radial smooth solution. In particular $A_t\phi_s=\phi_s(t)\phi_s$.

For $\Re s>1/2$ there is the exact nonzero asymptotic
\[
e^{-(s-1)r}\phi_s(r)\longrightarrow
 C_s=\frac{\Gamma(s-\tfrac12)}{\sqrt\pi\,\Gamma(s)} .
\tag{2}
\]
Indeed, write the denominator about its minimum as $e^{-r}+\sinh r(1-\cos u)$ for $|u|\le\pi$, and put $u=2e^{-r}v$. After the scaling the integrand tends to $(1+v^2)^{-s}$ and is dominated in absolute value by $C(1+v^2)^{-\Re s}$ on its expanding range, by $1-\cos u\gtrsim u^2$. Its integral divided by $\pi$ gives $C_s$. For real $a$ the function $\phi_a(r)$ is log convex in $a$ by Hölder; for complex $s$, $|\phi_s|\le\phi_{\Re s}$. With (2), symmetry, and the weighted radial area behaving as $e^{-(\beta+1)r}\,dr$ at infinity, this gives
\[
|\phi_s|\le\phi_\sigma\ \ (1-\sigma\le\Re s\le\sigma),\qquad
\phi_s\in X\ \Longleftrightarrow\ 1-\sigma<\Re s<\sigma .
\tag{3}
\]
For the integrable direction, dominate by $\phi_{\sigma'}$ for some $1<\sigma'<\sigma$ whose symmetric strip contains $s$. At a boundary of the strip, and outside, (2) and reflection give the strict divergence.

The radial convolution algebra needed here is
\[
\mathcal A_\sigma=L^1_{\rm rad}(\phi_\sigma\,d\tau),\qquad
\|k\|_{\mathcal A_\sigma}=\int |k|\,\phi_\sigma\,d\tau .
\]
Initially for compactly supported smooth radial kernels the convolution kernel of $T_k T_h$ is
$\int k(d(x,u))h(d(u,y))\,d\tau(u)$, radial in $d(x,y)$ by isometries, and symmetric in $k,h$ by an isometry interchanging $x,y$. For nonnegative kernels the norm of the convolution is the product of their norms by Tonelli and $T_h\phi_\sigma=\chi_\sigma(h)\phi_\sigma$, where $\chi_\sigma(h)=\int h\phi_\sigma\,d\tau$. Equivalently integrate the kernel at $x=0$ against $\phi_\sigma(d(0,y))$. For signed kernels this proves submultiplicativity, and density of smooth compact radial kernels gives the commutative Banach algebra. In particular convolution by a compact smooth radial kernel on a locally integrable function is smooth by locally dominated differentiation of that kernel.

To see that $\mathcal A_\sigma$ acts by bounded operators on the noninvariant space $X$, write $W(z)=(1-|z|^2)^{\beta+2}$, so $dA_\beta=(\beta+1)W\,d\tau$. Normalized sphere averaging is symmetric for $d\tau$ (approximate a circle by radial probability annuli). Jensen and symmetry give
\[
\|A_t\|_{X\to X}^p\le\sup_x (A_tW)(x)/W(x)
 \le 4^{\beta+2}\phi_{\beta+2}(t).
\tag{4}
\]
For the last inequality, at a center with $R=d(0,x)$ use the hyperbolic cosine rule. The ratio of $1+\cosh d(0,y)$ for $y$ on the circle to $1+\cosh R$ is
\[
\frac{1+\cosh R\cosh t+\sinh R\sinh t\cos\theta}{1+\cosh R}
\ge \frac14(\cosh t+\sinh t\cos\theta).
\]
For $\cos\theta\ge0$ use $\cosh R/(1+\cosh R)\ge1/2$ and the right-hand bracket is at most $2\cosh t$; for $\cos\theta<0$ use $\sinh R\le\cosh R$. As $\beta+2>1$, (2) gives $\phi_{\beta+2}^{1/p}(t)\lesssim\phi_\sigma(t)$, including bounded $t$ by positivity and continuity. Thus $\|T_k\|\lesssim\|k\|_{\mathcal A_\sigma}$ by the radial integral of $A_t$ (strongly measurable first on compact continuous functions, then by density and locally uniform bounds). The composition identity on compact kernels passes by the same norm bound. Formula (2) and $\sinh t\asymp e^t$ show $k_\kappa\in\mathcal A_\sigma$ precisely when $\kappa>\sigma$. On this range the integral in the statement is indeed the represented operator: for compact tests this is literal, and $\int |f|\,dA_\alpha\lesssim\|f\|_X$ by Hölder for $p>1$, or the bounded weight ratio for $p=1$.

For completeness, if $p>1$ and $B_\kappa$ is bounded, positivity and the uniform lower bound on its Euclidean kernel on $|z|\le1/2$ imply $\int f\,dA_\alpha\lesssim\|f\|_X$ for nonnegative compact tests. Hence $(1-|w|^2)^{\alpha-\beta}\in L^{p'}(dA_\beta)$, precisely $\sigma<\kappa$. For $p=1$ this only gives $\alpha\ge\beta$. On $\alpha=\beta$ (so $\kappa=\sigma=\beta+2$), Fubini would imply $(B_\kappa W)/W$ essentially bounded. But as $R\to\infty$ the ratio inside (4) tends at each fixed $t$ to $\cosh t+\sinh t\cos\theta$, giving $(A_tW)/W\to\phi_\kappa(t)$, by continuity and a positive denominator at fixed $t$. Fatou in (1) then gives $(B_\kappa W)/W\to\infty$, since $\int k_\kappa\phi_\kappa\,d\tau=\infty$ by (2). This is radial and rules out an essential bound. This proves the asserted strict endpoint.

## 3. Full spectrum by the weighted Gelfand transform

Every continuous nonzero character $\chi$ of $\mathcal A_\sigma$ has a radial representing function $\psi$ with $|\psi|\le\phi_\sigma$ a.e., by weighted $L^1$ duality and the character norm bound $\|\chi\|\le1$ from the unitization. Choose smooth compact radial $h$ with $\chi(h)\ne0$. For each smooth compact radial test $k$, the symmetry of the kernel of $T_h$ gives
\[
\int k\,T_h\psi\,d\tau=\int(h*k)\psi\,d\tau
 =\chi(h)\int k\psi\,d\tau .
\]
These are locally finite integrals; the kernel and the test are compactly supported in distance, and both sides are radial. Thus $T_h\psi=\chi(h)\psi$, yielding a smooth radial representative. Applying the same identity for $\Delta h$ and differentiating the smoothing kernel in its center variable gives
\[
\Delta\psi = \frac{\chi(\Delta h)}{\chi(h)}\psi .
\]
At $0$, $(T_h\psi)(0)=\chi(h)$ gives $\psi(0)=1$. The radial ODE makes $\psi=\phi_s$ for a root of $s(s-1)=\chi(\Delta h)/\chi(h)$, and the bound $|\psi|\le\phi_\sigma$ extends to every radius by continuity. By (2) and symmetry no parameter outside the closed strip is possible. Conversely, each parameter in the closed strip gives a character $\chi_s(k)=\int k\phi_s\,d\tau$ by the spherical product identity and the same absolute integrability proof. The unitization has one additional character vanishing on $\mathcal A_\sigma$.

The value $\chi_s(k_\kappa)$ is $m_\kappa(s)$. To see the normalization, write $u=|z|^2$ and expand both factors of the Poisson kernel in a binomial series. The spherical integral is $(1-u)^s\,{}_2F_1(s,s;1;u)$ and
\[
\chi_s(k_\kappa)=(\kappa-1)\int_0^1 (1-u)^{\kappa-2+s}{}_2F_1(s,s;1;u)\,du .
\]
For real $0<s<1$, termwise beta integration and Gauss summation give the stated Gamma quotient: the intermediate series has bottom parameter $\kappa+s$ and prefactor $(\kappa-1)/(\kappa+s-1)$. Analytic continuation holds for $1-\kappa<\Re s<\kappa$ because on every closed smaller symmetric strip the integrable majorant is a real $\phi_b k_\kappa$ with $1<b<\kappa$.

Since the representation is unital on the unitization, the operator spectrum is contained in the displayed image of the closed strip and $0$. For each $s$ in the open strip, (3) supplies an actual nonzero eigenvector $\phi_s$, with eigenvalue $m_\kappa(s)$ by (1). By closedness of operator spectrum the boundary images also occur. On the line $\Re s=1/2$, Stirling's formula gives $m_\kappa(s)\to0$ as $|\Im s|\to\infty$, so $0$ belongs as well. The bound $|\phi_s|\le\phi_\sigma$ makes $m_\kappa(\sigma)$ the radius; at positive $r$ strict log convexity in real $s$ (the Poisson kernel is not constant on the circle), together with $\phi_0=\phi_1=1$, gives $\phi_\sigma(r)>1$ and thus $m_\kappa(\sigma)>1$.

## 4. No other eigenvalues, and infinite multiplicity

The fixed-point product of HKZ extends to each eigenspace as follows. If $B_\kappa f=\lambda f$ with $\lambda\ne0$, the integral formula and $f\in L^1(dA_\alpha)$ make $f$ smooth after choosing its representative, since the differentiated kernel on compact $z$ is bounded by a constant times the integrable weight. Radial differentiation gives
\[
\Delta k_\nu=\nu(\nu-1)(k_\nu-k_{\nu+1}) .
\tag{5}
\]
Indeed the logarithmic derivative of $\operatorname{sech}^{2\nu}(t/2)$ is $-\nu\tanh(t/2)$ and the radial Laplacian is $\partial_t^2+\coth t\,\partial_t$. The identity holds at the center by smoothness. Formula (5) passes to $\Delta B_\nu$ on $X$ for $\nu\ge\kappa$: for compact $z$ the kernel differentiations are dominated by the $L^1(dA_\alpha)$ test as above.

On the closed eigenspace $E=\ker(B_\kappa-\lambda)$ all the $B_{\kappa+j}$ preserve $E$ by the radial algebra. Thus $D=\left.\Delta\right|_E$ is the bounded operator $\kappa(\kappa-1)(I-\lambda^{-1}B_{\kappa+1})$ on $E$. Iterating (5) on $E$ gives
\[
 B_{\kappa+n}|_E=\lambda\prod_{j=0}^{n-1}(I-D/c_j),\qquad
 c_j=(\kappa+j)(\kappa+j-1).
\tag{6}
\]
Here one differentiates $B_{\kappa+j}f$, which remains in $E$. The operators on the left tend strongly to $I$ on $X$. In fact $A_t f\to f$ strongly as $t\downarrow0$ by compact continuous test functions and (4); the positive kernels $k_{\kappa+n}\,d\tau$ have mass one and their $t\ge\delta$ integral against $\phi_\sigma$ is bounded by
\[
\frac{\kappa+n-1}{\kappa-1}\operatorname{sech}^{2n}(\delta/2)
       \int k_\kappa\phi_\sigma\,d\tau\longrightarrow0.
\]
Since $\sum_j1/c_j<\infty$, the entire product $F(z)=\prod_{j\ge0}(1-z/c_j)$ converges uniformly on compact disks, and the products at $D$ converge in operator norm to $F(D)$. Hence (6) gives $F(D)=\lambda^{-1}I$ on $E$.

If $E\ne\{0\}$, $D$ has an eigenvalue: factor the nonconstant entire function $F(z)-\lambda^{-1}$ in a disk strictly containing $\|D\|$ into its finitely many linear root factors in that disk and a zero-free factor. Choose the disk radius to miss zeros. The zero-free factor and its analytic inverse have norm-convergent power series at $D$. Since the product vanishes on nonzero $E$, at least one linear factor is not injective, producing the claimed eigenvalue. For a corresponding nonzero smooth $g\in E$ with $\Delta g=s(s-1)g$, apply a disk automorphism moving a nonzero evaluation to $0$, and then rotation-average. Each fixed automorphism has bounded pullback on $X$, since the Jacobian and the ratio of the boundary weights are bounded above and away from zero for that fixed map. Both $\Delta$ and $B_\kappa$ commute with these isometries. Thus the averaged function is a nonzero scalar multiple of $\phi_s$ in $E$. By (3) the parameter is in the open strip and then $\lambda=m_\kappa(s)$. This proves the point-spectrum upper inclusion for $\lambda\ne0$.

If $B_\kappa f=0$, divide by $(1-|z|^2)^\kappa$ in the original formula and expand the two factors $(1-z\bar w)^{-\kappa}$ and $(1-\bar z w)^{-\kappa}$ on compact $z$-disks. Since $f\,dA_\alpha$ is a finite complex measure, the series can be integrated locally uniformly. Vanishing of this real-analytic function gives all its distinct $z^j\bar z^\ell$ coefficients zero, hence all mixed moments of $f\,dA_\alpha$ vanish. By polynomial density on the closed disk, the measure is zero and so is $f$. In particular $0$ is not an eigenvalue.

For any $s$ in the open strip, reflect to $\Re s\ge1/2$, which does not change $m_\kappa(s)$. All the functions
\[
g_m(z)=\int_{\mathbb T}P_\xi(z)^s\,\xi^m\,dm(\xi),\qquad m=0,1,2,\dots
\]
lie in $X$ by $|g_m|\le\phi_{\Re s}$ and (3). Each is a smooth $\Delta$ eigenfunction, so its circle means and then its $B_\kappa$ eigenvalue are the same as for $\phi_s$. Under rotation they have distinct Fourier characters. The first term at the origin of $g_m$ is $(s)_m z^m/m!$, from the two binomial factors; it is nonzero since $\Re s>0$. Thus each nonzero eigenvalue has infinite multiplicity. The non-Fredholm set is closed, contains the open-strip eigenvalue image and therefore its closure, which is the entire spectrum by §3.

Finally, for an unweighted conformal image $\psi:\mathbb D\to\Omega$, the Bergman kernel law is $K_\Omega(\psi(z),\psi(w))=K_{\mathbb D}(z,w)/(\psi'(z)\overline{\psi'(w)})$ when both use the same planar area normalization. All derivative factors cancel against the diagonal kernel and area Jacobian in the normalized Berezin transform: $(B_\Omega f)\circ\psi=B_{\mathbb D}(f\circ\psi)$. Pullback is a bounded Banach space isomorphism on Euclidean $L^p$ if $|\psi'|$ is bounded above and away from zero, implying all the asserted spectral equivalences. For $C^{1,\eta}$ Jordan boundaries the derivative condition follows from Kellogg–Warschawski (e.g. [Warschawski, On differentiability at the boundary in conformal mapping, Thms. 1–2](https://www.ams.org/journals/proc/1961-012-04/S0002-9939-1961-0130238-8/), since Hölder tangent is Dini).
