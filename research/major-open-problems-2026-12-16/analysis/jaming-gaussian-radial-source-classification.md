# The Gaussian-convolution zero test in all radial dimensions

17 December 2026. Research draft, independently proof-checked.

17 December 2026. Companion to the one-dimensional compact-source classification; the cone in the conclusion is not restricted to radial decompositions.

**Theorem.** Let \(d\ge1\), \(b>0\) and let \(f\) be a nonzero continuous radial compactly supported nonnegative positive definite function on \(\mathbb R^d\). Write \(u(z)=\widehat f(z e_1)\), an entire even function, and \(F=f*g_b\) with \(g_b(x)=e^{-b|x|^2}\). Then \(F\) generates an extreme ray of the full cone of continuous nonnegative positive definite functions on \(\mathbb R^d\) if and only if \(u\) has no nonreal zeros. Its decomposition when a nonreal zero exists can be chosen radial. For a nonradial compact source this manuscript does not assert a necessity criterion.

## 1. Sufficiency against arbitrary summands

If \(F=G+(F-G)\) is such a decomposition, all the functions are real and even, and \(G\) has Gaussian tails because \(0\le G\le F\). Its Fourier transform along each complex line \(z v\), \(v\) a real unit vector, is entire, with
\[
 0\le\widehat G(xv)\le\widehat F(xv)\quad(x\in\mathbb R),\qquad
 |\widehat G((x+iy)v)|\le\widehat F(iyv).
\]
By radiality, \(\widehat F(zv)=(\pi/b)^{d/2}e^{-\pi^2 z^2/b}u(z)\) is the same one-variable function for all \(v\). The real-zero proof of the one-dimensional companion applies literally on each line: it only uses these two bounds, the exponential type/evenness of \(u\), and evenness and reality of the transforms on the line. For clarity, the quotient is entire by the real-axis multiplicities, bounded between zero and one on the real axis; the canonical product with \(O(R)\) zeros in radius \(R\) gives the near-imaginary bound \(\exp(C x^2)\) and global growth \(\exp(C|z|^2)\). The near-imaginary angled Phragmén–Lindelöf argument then makes the quotient constant. Its constant is \(\widehat G(0)/\widehat F(0)\) on every line. Thus \(\widehat G\) is a common multiple of \(\widehat F\) on all real frequency space and so is \(G\).

## 2. Compact radial deconvolution at a complex zero

Let \(L\) be the exact outer support radius of \(f\); it is positive because \(f(0)>0\). If \(u(\zeta)=0\) and \(\zeta\notin\mathbb R\), then \(\Re\zeta\ne0\) by strict positivity of \(u(iy)=\int f(x)e^{2\pi y x_1}\,dx\). Hence \(w_0=\zeta^2\) is not real. The joint Fourier transform is \(\widehat f(z)=\psi(z\cdot z)\) on \(\mathbb C^d\), with \(\psi\) entire: the homogeneous Taylor polynomials of \(\widehat f\) are invariant under real orthogonal transformations, so on \(\mathbb R^d\) they are zero in odd degree and multiples of \((x\cdot x)^k\) in degree \(2k\). Polynomial identity extends this to \(\mathbb C^d\), and the even entire restriction \(u\) proves that the resulting series for \(\psi\) has infinite radius. Reality gives \(\psi(w_0)=\psi(\bar w_0)=0\).

Define \(P(z)=(z\cdot z-w_0)(z\cdot z-\bar w_0)\) and \(V(z)=\widehat f(z)/P(z)\). This quotient is entire by the preceding representation; remove one factor at each of the two nonreal roots, even when either is repeated. It has the same Paley–Wiener bound \( |V(z)|\le C e^{2\pi L|\Im z|}\). To see it uniformly, consider the one-variable monic quartic \(P(z+w e_1)\) and choose a circle \(|w|=\rho\in[1,2]\) at radial distance at least \(1/20\) from the moduli of its four roots (the removed intervals have total length at most \(2/5\)). On this circle the denominator has modulus at least \(20^{-4}\), while \(|\widehat f(z+w e_1)|\le\|f\|_1 e^{2\pi L(|\Im z|+2)}\). Cauchy's estimate for \(V(z+w e_1)\) at zero gives the desired bound. By the Paley–Wiener–Schwartz theorem \(h=\mathcal F^{-1}V\) is supported in the closed ball of radius \(L\). On real frequency space \(P(\xi)=\big||\xi|^2-w_0\big|^2\) is strictly positive; \(\hat f\) is nonnegative and integrable by Bochner, and \((1+|\xi|^4)/P(\xi)\) is bounded. Consequently \(h\) is a real radial \(C^4\) function, and it satisfies the classical equation
\[
(-\Delta/(4\pi^2)-w_0)(-\Delta/(4\pi^2)-\bar w_0)\,h=f .
\]
On \(L/2\le r\le L\) this is a fourth-order radial ordinary differential equation with bounded coefficients and constant nonzero leading coefficient. Its terminal data at \(r=L\) through order three are zero, by \(C^4\) regularity and vanishing beyond \(L\). The first-order system variation formula on this compact interval thus gives
\[
 |h(r)|\le C\int_r^L f(s)\,ds,\qquad L/2\le r\le L .
 \tag{1}
\]

## 3. Domination by the original Gaussian convolution

For \(R=|x|\), let \(K_R(r)=\int_{S^{d-1}} g_b(R e_1-r\omega)\,d\sigma(\omega)\), using normalized sphere measure. Thus
\[
 K_R(r)=e^{-b(R^2+r^2)} M(2bRr),\qquad
 M(t)=\int e^{t\omega_1}\,d\sigma(\omega).
\]
We have \(M'(t)/M(t)\to1\): the tilted mass of \(\omega_1\le1-\epsilon\) is bounded by a constant times \(e^{-t\epsilon/2}\) using the cap \(\omega_1\ge1-\epsilon/2\), of positive fixed measure. This includes the two-point sphere \(S^0\). Hence for all sufficiently large \(R\), \(K_R(r)\) is increasing on \([L/2,L]\), since the logarithmic derivative is \(-2br+2bR\,M'(2bRr)/M(2bRr)\ge-2bL+bR\). By (1) and \(r^{d-1}\le s^{d-1}\) for \(r\le s\), the contribution of this annulus to \((|h|*g_b)(x)\) is at most \(CL\) times the corresponding integral of \(f\) against \(s^{d-1}K_R(s)\), hence at most \(C'F(x)\). The inner ball has contribution \(O(e^{-bR^2+bRL})\). By the choice of \(L\) there is positive \(f\)-mass at radial values \(r\ge3L/4\), and restricting further to the cap \(\omega_1\ge9/10\) gives
\[
 F(x)\ge c\,e^{-bR^2+(27/20)bRL}.
\]
The constant absorbs \(e^{-bL^2}\). This controls the inner part as well. Finally \(F>0\) and continuity give full domination \(|h*g_b|\le C F\) also for bounded \(R\).

Now \((h*g_b)^\wedge=\widehat F/P\), bounded in absolute value by a constant times \(\widehat F\) on real space. Thus \(F\pm\epsilon(h*g_b)\) are again nonnegative positive definite for sufficiently small \(\epsilon>0\), and are not proportional, because \(P\) is nonconstant on every frequency neighborhood with \(\widehat F>0\). Their half-sum is \(F\). This proves necessity.

**Comparison.** Jaming–Matolcsi–Révész [Theorem 3.2](https://arxiv.org/pdf/0801.0941#page=7) gives an unsmoothed sufficient real-zero criterion in the radial cone; the Gaussian operation in their literal [Question 3](https://arxiv.org/pdf/0801.0941#page=18) is specific to a one-dimensional source. This converse and all-dimensional full-cone statement concern only the compact-source Gaussian-convolution class. Targeted primary comparisons located the unsmoothed results, not this radial smoothing criterion.
