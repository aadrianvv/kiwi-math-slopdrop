# Non-Blaschke local minimizers bifurcate just above p=8

Companion to the Brezis circle-energy package, 17 December 2026. The bifurcation and uniform-topology stability have been independently checked. For the same normalized energy and notation as the sharp local-threshold manuscript, let \(p>8\) be sufficiently close to 8. There is a non-Blaschke degree-one \(C^1\) map \(F_p\) that is a local minimizer among all finite-energy maps in the **uniform** topology. It can be chosen in the form
\[
 F_p(e^{it})=e^{it}\exp\left(i\left[
 a_p\cos3t-2a_p^2\sin6t+O_{C^1}\big(a_p^3+(p-8)a_p^2\big)\right]\right),
 \quad a_p^2=\frac{14}{45}(p-8)+O((p-8)^2).
\]
Its energy is
\[
 E_p(F_p)=E_p(z)-\frac{98}{135}(p-8)^2+O((p-8)^3).                 \tag{1}
\]
It is threefold equivariant. For every fixed degree-\(d\) finite Blaschke product \(B\), the maps \(F_p\circ B\) are degree-\(d\) uniform-topology local minimizers of energy \(dE_p(F_p)\) for \(p-8>0\) sufficiently small depending on \(B\). Conjugation gives negative degrees.

The original setting is Brezis' [Favorite Open Problems §5.4](https://ems.press/content/serial-article-files/40170). Martino–Mazowiecka–Schikorra [arXiv:2606.15644](https://arxiv.org/abs/2606.15644), Theorem 1.1 and Lemma 3.1, locate the identity instability at \(p>8\) by the negative third mode; that alone does not give nearby non-Blaschke local minima. Targeted searches for an existing third-mode symmetry-breaking branch and for an \(s=1/8\) bifurcation did not locate one. No global minimum for \(p>8\) is asserted.

## 1. A Banach-space phase gradient

For \(p\) in a compact interval about 8 set
\[
 G_p(h)(t)=2\int_{-\pi}^{\pi}
 \frac{F_p^{\rm tor\,\prime}(-s+h(t)-h(t+s))}{2-2\cos s}\,\frac{ds}{2\pi},
 \qquad F_p^{\rm tor}(\alpha)=(2-2\cos\alpha)^{p/2}.
\]
Here \(F_p^{\rm tor}\) is the scalar potential, not the minimizer \(F_p\). Expanding the first variation and exchanging the two circle variables gives \(\langle G_p(h),k\rangle_{L^2}=D E_p(ze^{ih})[k]\) in real phase coordinates. \(G_p\) is jointly smooth in \(p,h\) as a map into real \(C^1(\mathbb T)\) on a sufficiently small \(C^1\) ball about 0. Indeed \(\|h'\|_\infty<1/3\) ensures the distance of \(-s+h(t)-h(t+s)\) to the multiples of \(2\pi\) is comparable to \(|s|\) for \(|s|\le\pi\). An \(\ell\)-fold Fréchet derivative in phase replaces the scalar derivative by order \(\ell+1\) and inserts the \(\ell\) phase increments, each \(O(|s|\|k_i\|_{C^1})\). Thus the kernel and its derivatives in the phase variables have a majorant \(C|s|^{p-3}\prod\|k_i\|_{C^1}\). Differentiating once in \(t\) costs at most one \(|s|\): either one increment is replaced by the corresponding derivative difference, now only bounded, or the scalar derivative gains an order and is multiplied by \(h'(t)-h'(t+s)\), also bounded. A \(p\)-derivative inserts at most a fixed power of \(1+|\log|s||\). For any finite number of derivatives all of these are uniformly integrable with \(p\) in the chosen compact interval above 3. Uniform bounds and differentiation under the integral, with Taylor remainders for the comparable angular increment on the whole small phase segment, prove the asserted smoothness in the \(C^1\) norm. The same calculation gives smoothness of the energy functional itself here.

Let \(Z=\operatorname{span}_{\mathbb R}\{\cos3t,\sin3t\}\), and let \(X\) be the real \(C^1\) functions orthogonal in \(L^2\) to \(Z\) and to \(1,\cos t,\sin t\). Use the bounded Fourier projection \(P_X\). At \(p=8,h=0\), the Hessian operator \(D_hG_8(0)\) on \(X\) is \(32 I+80P_{\{\cos2t,\sin2t\}}\). Indeed the degree-one Hessian coefficient in the local-threshold manuscript is \(2\beta_{n-1}\) on each real \(n\)th mode, and \(\sum_m\beta_mx^m=56x+16x^3/(1-x)\). This operator is invertible on \(X\) with bounded inverse in \(C^1\). The implicit function theorem therefore gives a unique small \(C^1\) correction \(R(p,a)\in X\) for \(a\in Z\) with
\[
 P_XG_p(a+R(p,a))=0,\qquad R(p,0)=0,\qquad D_aR(p,0)=0.
\tag{2}
\]
The last equality uses the Hessian at the identity being diagonal in the Fourier modes for every \(p\). The correction is smooth in the finite-dimensional parameters.

## 2. Reduced energy, constants, and actual local minimality

Rotating the domain and counterrotating the target by the same angle sends \(h(t)\) to \(h(t+\alpha)\) and preserves both the normalized phase slice and the energy. Uniqueness in (2) makes the correction equivariant. Thus the reduced energy is radial on \(Z\); evaluate it on \(a\cos3t\), with \(a\) now a real scalar. It is an even smooth function with expansion
\[
 \Phi(p,a)=E_p(z)+\mu(p)a^2+\kappa(p)a^4+O(a^6),
 \qquad \mu(p)=\gamma_1(p)\frac{8-p}{p+4},                       \tag{3}
\]
where \(\gamma_1(p)=-\widehat {F_p^{\rm tor}}(1)\). A quadratic normal correction cannot change the quadratic term; the Hessian formula in the local-threshold manuscript gives \(\beta_2/2\) on \(a\cos3t\), equal to the displayed \(\mu\) by \(\gamma_2/\gamma_1=-(p-2)/(p+4)\). In particular \(\mu'(8)=-14/3\).

For the quartic at \(p=8\), the local-threshold exact calculation is
\[
 [a^4]E_8(ze^{i(a\cos3t+b a^2\sin6t)})=8(b+2)^2+\tfrac{15}{2}.
\]
For clarity, the full degree-two term in the normal phase variation at \(a\cos3t\) is \(32a^2\) times the sine-6 coefficient of the test; all other normal modes give zero by Fourier orthogonality. The half Hessian on sine-6 is \(8b^2\). Differentiating (2) to order two hence gives \(R(8,a\cos3t)=-2a^2\sin6t+O_{C^1}(a^3)\). The quartic coefficient of (3) is therefore \(\kappa(8)=15/2\). Smoothness also gives the stated uniform \(C^1\) phase expansion for varying \(p\).

For \(a>0\), write \(y=a^2\). Then \(\partial_a\Phi/(2a)=\mu(p)+2\kappa(p)y+O(y^2)\); its \(y\)-derivative is \(2\kappa(p)+O(y)\), by evenness and smooth Taylor expansion with derivatives. Thus in a fixed sufficiently small slice disk, for \(p>8\) sufficiently close to 8 there is a unique minimum radius \(a_p>0\) with
\[
 a_p^2=-\frac{\mu(p)}{2\kappa(p)}+O(\mu(p)^2)=\frac{14}{45}(p-8)+O((p-8)^2).
\]
Substituting in (3) gives \(E_p(z)-\mu(p)^2/(4\kappa(p))+O((p-8)^3)\), yielding (1). Equivariance and the stabilizer of \(a_p\cos3t\) imply that \(h=a_p\cos3t+R(p,a_p\cos3t)\) is periodic with period \(2\pi/3\); this means \(F_p(e^{2\pi i/3}z)=e^{2\pi i/3}F_p(z)\).

This really minimizes in the uniform topology. First the identity Hessian on \(X\) has an \(L^2\) gap uniformly for \(p\) close to 8 by the \(L^1\) continuity of the scalar Hessian kernel at \(p=8\). The one-sided nonlinear estimate in the local-threshold manuscript is uniform here as well: for any uniformly small phase, the near-diagonal negative Hessian loss has integrable kernel \(O(\rho^{p-4})\) for \(\rho\le\epsilon\) and \(O(\epsilon\rho^{p-5})\) for \(\rho\ge\epsilon\). Any uniform-small phase in the slice is \(a+r\), \(a\in Z\), \(r\in X\) in the \(L^2\) Fourier sense. Comparing it to \(a+R(p,a)\) along the normal segment first for smooth competitors, (2) kills the first variation and the uniform gap gives
\[
 E_p(ze^{i(a+r)})\ge \Phi(p,|a|)+c\|r-R(p,a)\|_2^2.
\tag{4}
\]
The baseline \(R\) is \(C^1\), which suffices for the first variation formula; or approximate it in \(C^1\) when applying the phase estimate. The one-sided estimate is independent of the derivatives of the competing phase. Approximate a bounded finite-energy slice phase by circular convolution, which preserves the Fourier constraints and uniform bound, and pass in the energy and \(L^2\) norm. This proves (4) throughout the uniform neighborhood.

Finally every map uniformly near the identity can be put in the slice by a disk automorphism near the identity and a target rotation, as in §4 of the local-threshold proof: the three moments of the phase against \(1,\cos t,\sin t\) are smooth in these three parameters by changing variables in the old-phase moment, with invertible parameter derivative at identity. The normalization is continuous in the sup norm and fixes a slice map by uniqueness of the small parameters. Applied in a small uniform neighborhood of \(F_p\), it stays in the reduced disk where \(a_p\) minimizes \(\Phi\). These transformations preserve energy. This proves local minimization against all nearby finite-energy maps, not just against \(C^1\) or symmetry-restricted maps. The strict deficit relative to \(E_p(z)\), the common degree-one Blaschke value, proves the branch is non-Blaschke.

## 3. Lifting the branch to every fixed degree

Fix the finite Blaschke product \(B\). Retain the notation \(\Pi_{B'}h=d^{-1}\sum_{B'(z)=w}h(z)\) and the phase decomposition about a nearby \(B'\) from the local-threshold manuscript. That proof gives a compact-chart uniform \(L^2\) coercive endpoint Hessian on the fiber-zero space \(\ker\Pi_{B'}\) off the fiber-zero Blaschke tangent. This stays true at \(p>8\) close enough to 8: the scalar kernel \(F_p^{\rm tor\,\prime\prime}(\arg B'(z)-\arg B'(w))/|z-w|^2\) is continuous in \(p\) in uniform operator form on \(L^2\). To see this, integrate the elementary bound \(C\rho^{p_--4}(1+|\log\rho|)\) for near-diagonal \(p\)-derivatives, with \(p_->3\); away from the diagonal the derivative is continuous and bounded even at a coincident target phase. The constants are uniform on the compact nearby gauge chart. The one-sided nonlinear Hessian loss is uniform there and in the same exponent range.

The fiber-zero tangent modulation therefore works unchanged for this \(p\): every map sufficiently uniformly near \(B\) has \(u=(F\circ B')e^{ir}\), where \(F(z)=ze^{i\Pi_{B'}\arg(u/B')}\), \(r\in\ker\Pi_{B'}\), and \(r\) is weighted-orthogonal to the fiber-zero tangent. The exact harmonic-trace first-variation identity kills the first variation at \(F\circ B'\) in the \(r\) direction for any such \(F\). Integrating the now uniformly positive normal Hessian gives, just as in the local-threshold proof,
\[
 E_p(u)\ge dE_p(F)+c_B\|r\|_2^2.                              \tag{5}
\]
For smooth competitors this follows directly; pass to uniformly near finite-energy competitors by smooth bounded phase approximants. Alternatively the modulation and the \(F,r\) decomposition have the needed continuity in \(L^2\) for this passage, since \(B'\) depends continuously on finitely many smooth weighted phase moments, and the composition operators on the compact local family have uniformly bounded Jacobian factors. For a fixed continuous phase the inverse branches vary uniformly, and approximation gives the \(L^2\) statement for rough phases.

At the particular \(u_*=F_p\circ B\), the choice \(B'=B\) solves the tangent equations (the raw phase is a composition with \(B\)), and thus is the local implicit choice; \(r=0,F=F_p\). For \(u\) uniformly close to this \(u_*\), \(B'\) remains close to \(B\) and \(F\) remains uniformly close to \(F_p\). This last assertion needs no uniform regularity of \(u\): compare each phase to the fixed continuous phase of \(u_*\), with the sum over smooth boundary inverse branches of nearby \(B'\), and use uniform continuity of the fixed phase. Apply the degree-one local minimality in (5) to conclude \(E_p(u)\ge dE_p(F_p)=E_p(u_*)\). This proves the claimed lift.
