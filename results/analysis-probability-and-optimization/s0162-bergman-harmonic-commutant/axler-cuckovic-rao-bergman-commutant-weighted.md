# The diffusion commutant for every nonnegative standard Bergman weight

Research companion, 17 December 2026. Extends the [unweighted Axler–Čučković–Rao counterexample](axler-cuckovic-rao-bergman-commutant-diffusion.md) (2000, concluding Question 2); not a separate claim about that question.

**Theorem.** For \(\alpha\ge0\), let \(T_f^{(\alpha)}\) be the Toeplitz operator on the analytic disk Bergman space with density proportional to \(w=(1-|z|^2)^\alpha\). The bounded continuous symbols \(f\) in the open disk for which \(T_f^{(\alpha)}\) commutes with \(T_{z+\bar z}^{(\alpha)}\) are exactly the functions with arbitrary \(g\in C_b((-1,1))\) on the diameter, extended by the upper half-disk diffusion in §2 and reflection. In particular the continuous bounded-symbol commutant is infinite dimensional. The operator/PDE equivalence below applies to all bounded measurable symbols, but no \(L^\infty\) boundary trace theorem or negative-\(\alpha\) conclusion is asserted.

The primary 2000 question concerns the unweighted disk. The nearby weighted classification by [Le, *The commutants of certain Toeplitz operators on weighted Bergman spaces*](https://arxiv.org/abs/0802.3921) concerns holomorphic monomials or radially structured symbols, not the mixed harmonic \(z+\bar z\). Focused searches did not locate this mixed-symbol weighted classification.

## 1. Weighted monomial criterion

Write \(R=x^2+y^2\), \(\delta=1-R\), and \(a=\alpha+1\). The reverse shift is \(T_{\bar z}^{(\alpha)}z^n=\frac{n}{n+a}z^{n-1}\), with the obvious omission at \(n=0\), by the beta-integral for the monomial squared norms. Set
\[
D_\alpha^*\phi
=y\delta\Delta\phi-4a y(x\phi_x+y\phi_y)+2a\phi_y-4a^2y\phi .
\]
For \(A=z-\bar z\) its complex form is
\[
\frac i2 D_\alpha^*\phi
=A(1-R)\partial_z\partial_{\bar z}\phi
 -aA(z\partial_z+\bar z\partial_{\bar z})\phi
 +a(\partial_{\bar z}-\partial_z)\phi-a^2 A\phi .
\]
At \(\phi=z^n\bar z^m\), dividing by \((n+a)(m+a)\) gives
\[
z^n \bar z^{m+1}+\frac{m}{m+a}z^n\bar z^{m-1}
-z^{n+1}\bar z^m-\frac{n}{n+a}z^{n-1}\bar z^m.
\]
These are exactly the tests for weighted Toeplitz commutation. The compactly supported distribution \(D_\alpha(wf)^0\), meaning \(D_\alpha[(wf)^0]\) where \(D_\alpha\) is the formal adjoint and \((wf)^0\) is the zero extension, vanishes if and only if it annihilates all these polynomial tests: a compactly supported distribution is determined by the derivatives of its entire Fourier transform at zero. Thus commutation is equivalent to \(D_\alpha[(wf)^0]=0\) on the plane. In the open disk direct differentiation gives
\[
w^{-1}D_\alpha(wf)=y\delta\Delta f-2(\alpha+R)f_y .
\]
The cyclic real-symmetric Jacobi argument and symbol injectivity from the unweighted article apply unchanged: \(1,J1,J^21,\dots\) span the analytic polynomials, \(J=T_{z+\bar z}^{(\alpha)}\), and weighted mixed moments recover \(f\) almost everywhere since \(w>0\) in the disk. Consequently every commuting bounded symbol is even in \(y\).

## 2. Stopped diffusion and the trace

In the upper half use the generator \(\Delta-2(\alpha+R)/(y\delta)\,\partial_y\) and solve up to its interior lifetime \(\tau\) with coordinate Brownian noise \(\sqrt{2}\,dW^1,\sqrt{2}\,dW^2\). The scalar radial squared coordinate satisfies
\[
dR_t=2\sqrt{2R_t}\,dB_t+4\,\frac{1-\alpha-2R_t}{1-R_t}\,dt.
\]
The Brownian driver is the unit radial projection before \(\tau\), extended after \(\tau\) with an arbitrary unit direction. A scale derivative is \(R^{\alpha-1}(1-R)^{-\alpha-1}\); the infinite scale at 1 makes the circle unattainable. At 0 use absorption if reached (\(\alpha>0\)); for \(\alpha=0\) its scale is infinite too. This is a continuous scalar path for all positive times prior to absorption and continuously absorbed at 0, with pathwise identification of the planar radius prior to its lifetime by local uniqueness. Nonnegative \(\alpha\) makes the vertical drift nonpositive, so \(\tau\le\inf\{t:y+\sqrt2W^2_t=0\}<\infty\) almost surely. Continuity of \(X\) and the scalar radius gives a limit \(Y=\sqrt{R-X^2}\); it is zero since otherwise the planar solution remains interior and extends. Reaching \(R=0\) at \(\tau\) is an admissible exit at \((0,0)\), not an exceptional event to discard. The upper endpoint \(R=1\) never occurs, so \(X_\tau\in(-1,1)\).

For \(g\in C_b((-1,1))\), take \(f_g(x,y)=\mathbb E_{x,y}g(X_\tau)\) in the upper half. Strong Markov and smooth uniformly elliptic local exit-harmonic measure on balls show it is smooth and solves the interior PDE. The vertical Brownian comparison gives \(\tau\to0\) in probability as the starting height tends to zero, uniformly in starting horizontal position. Restricting first to \(\tau\le t_0\) bounds horizontal motion by its Brownian modulus on \([0,t_0]\); boundedness and continuity of \(g\) at an open-diameter point give its trace there. Reflect to define a bounded continuous \(f_g\) on the open disk.

## 3. No weighted distributional defect

Across the diameter use evenness as in the unweighted proof: \(D_\alpha^*\) switches parity. For an odd test use an even cutoff vanishing on an \(\epsilon\)-strip; every commutation error is \(O(1)\) on the strip because \(y\delta\) and the test are \(O(y)\) while the cutoff first/second derivatives are \(O(\epsilon^{-1})\) and \(O(\epsilon^{-2})\). The interior weight is bounded, so the errors vanish in integral. Thus \(D_\alpha(wf_g)=0\) throughout the open disk.

For the rim use the smooth cutoff \(\chi_\epsilon(\delta)=\chi(\log(\delta/\epsilon^2)/\log(1/\epsilon))\) in the unweighted article, where \(\chi\) transitions smoothly from 0 to 1 on \([0,1]\). If \(b=(-4axy,2a-4ay^2)\), the additional term in \(D_\alpha^*(\phi\chi_\epsilon)-\chi_\epsilon D_\alpha^*\phi\) multiplying \(\phi\) is
\[
 y\delta\Delta\chi_\epsilon+b\cdot\nabla\chi_\epsilon
 =4y\{R(\delta\chi_\epsilon')'+\alpha\chi_\epsilon'-2a\delta\chi_\epsilon'\}.
\]
Primes are in \(\delta\). The first and last terms have integrals tending to zero by the unweighted logarithmic cutoff estimates, since \(w\le1\); and when \(\alpha>0\),
\[
 \int_{\epsilon^2}^{\epsilon}\delta^\alpha|\chi_\epsilon'|\,d\delta
 \le \frac{C\epsilon^\alpha}{\alpha\log(1/\epsilon)}\longrightarrow0 .
\]
At \(\alpha=0\) this additional term is identically zero. The cross term \(2y\delta\nabla\phi\cdot\nabla\chi_\epsilon\) tends to zero in weighted \(L^1\) as well, since \(\delta|\chi_\epsilon'|\) is uniformly \(O(1/\log(1/\epsilon))\). This proves the required equation for the zero extension of \(wf_g\).

Conversely, if a bounded continuous \(f\) commutes, its interior elliptic regularity, evenness and stopped martingale up to \(\tau\) imply \(f=f_g\) by bounded convergence with \(g\) its continuous open-diameter trace. The trace identifies the symbols and the Toeplitz operators are distinct by mixed moment injectivity. As before \(g(x)=x^2\) is not affine in \(z+\bar z\).

The sign restriction is substantive for this construction: at negative \(\alpha\) the circle does not have infinite scale and the vertical drift can be positive near the center. Neither the boundary argument nor an interpretation with reflection is asserted there.