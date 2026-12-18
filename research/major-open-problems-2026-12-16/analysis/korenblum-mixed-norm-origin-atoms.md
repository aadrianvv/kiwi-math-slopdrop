# Korenblum mixed-norm classification with an atom at the center

Research addendum, 18 December 2026. Independently checked in draft; external novelty review pending. The notation is as in the [mixed-norm phase diagram](korenblum-mixed-norm-complete-exponent-diagram.md). Let \(\nu\ne0\) be any finite positive radial measure on \([0,1)\) and let \(\nu_+=\nu|_{(0,1)}\). The norm (or a seminorm if \(\nu_+=0\)) is \(\|f\|_{p,q;\nu}^q=\int M_p(r,f)^q\,d\nu(r)\), for \(0<p,q<\infty\).

**Exact statement.** If \(\nu_+=0\) then domination fails at every positive radius for all exponents. Otherwise:
- If \(q<1\), domination holds for some radius exactly when the *whole measure* has a hole: \(\nu([0,r))=0\) for some \(r>0\).
- If \(q\ge1\) and \(p\ge1\), domination holds for some radius, uniformly in these exponents.
- If \(q\ge1\) and \(p<1\), domination holds for some radius exactly when the *positive-radius part* has a hole: \(\nu((0,r))=0\) for some \(r>0\). An atom at the origin itself then does not obstruct domination.

The case supported only at the origin fails with \(f(z)=c,\ g(z)=z\) for every \(c>0\). The \(q<1\) calculation of §2 of the mixed-norm theorem already allows the atom, and a hole makes the converse trivial. The shifted-zero proof in its §3 remains valid with the atom whenever \(\nu((0,r))>0\) for every \(r>0\): choose a positive radius in the support as there, and the phase-averaged Jensen gain is nonnegative also at \(r=0\). We prove the two new positive assertions together.

Choose \(I=[a,b]\subset(0,1)\) with \(\nu(I)>0\), and let \(c\) be sufficiently small compared with \(a\). If \(|f|\le|g|\) on the exterior annulus, \(\omega=f/g\) is holomorphic into the closed disk there after removing the zeros of \(g\); constant quotients are immediate. Fix \(\rho\in I\), \(\zeta\) on its circle, \(v=\omega(\zeta)\), \(\delta=1-|v|>0\), and \(\eta=v/|v|\) when \(v\ne0\) (any unit \(\eta\) otherwise). The uniform hyperbolic-diameter argument of §1 of the mixed-norm theorem gives, on \(|z|=\rho\),
\[
 |\omega-v|\le C\delta,\qquad |\omega|\le 1-c_1\delta
\]
for fixed constants independent of \(f,g,c,\rho\). Hence \(P=(1-\bar\eta\omega)/\delta\) satisfies \(\operatorname{Re}P\ge0\) on the annulus and \(|P|\le C'\) on that circle.

Expand \(P(z)=\sum_{j\in\mathbb Z}P_j z^j\) on \(c<|z|<1\). The average of \(\operatorname{Re}P\) on each circle is the constant \(\operatorname{Re}P_0\le C'\). Since the real part is nonnegative, each Fourier coefficient has absolute value at most \(C'\). On the circle of radius \(r_0=2c<\rho/2\), its coefficient of index \(-n\), \(n\ge1\), therefore gives
\[
 |P_{-n}r_0^{-n}+\overline{P_n}r_0^{n}|\le 2C'.
\]
On \(|z|=\rho\), the coefficient estimate also gives \(|P_n|\le C'\rho^{-n}\). Summing the resulting geometric bounds yields
\[
 \sup_{|z|=\rho}\left|\sum_{n\ge1}P_{-n}z^{-n}\right|
 \le C_2 c
\]
uniformly in \(\rho\in I\). Define \(\omega_+(z)=\eta(1-\delta\sum_{n\ge0}P_n z^n)\), holomorphic on the disk. Then \(|\omega-\omega_+|\le C_2c\delta\) on the circle. By the maximum modulus principle, for sufficiently small \(c\),
\[
 |\omega_+(z)|\le1-(c_1/2)\delta\qquad(|z|\le\rho).
\]

Put \(A=M_p(\rho,g)\) and \(h=f-\omega_+g\). The circle error above implies \(M_p(\rho,h)\le C_2 c\delta A\). If \(p\ge1\) and \(r<c\), triangle and radial monotonicity of circular means give
\[
 x=M_p(r,f)\le (1-(c_1/2)\delta)y+C_2c\delta A,\qquad
 y=M_p(r,g). \tag{1}
\]
When \(p<1\), (1) is still valid at the center \(r=0\): ordinary scalar triangle there, followed by \(|h(0)|\le M_p(\rho,h)\) from submean. If \(\nu_+\) has a hole, this is the only point of interior mass once \(c\) is smaller than its inner support.

Whenever \(x>y\) in (1), it follows that \(y\le (2C_2/c_1)c A\) and \(x\le C_3c A\) with \(C_3\ge C_2\). Thus the positive gain \(x^q-y^q\) is at most \(q(C_3c)^q\delta A^q\) for all \(q\ge1\). The loss at the exterior radius \(\rho\) is at least \(c_1\delta A^q\), because \(M_p(\rho,f)\le (1-c_1\delta)A\). If \(C_3c\le1/2\), then \(q(C_3c)^q\le 2C_3c\) uniformly in \(q\ge1\). Hence the inner gain at each relevant radius is bounded by \(C_4 c\) times the loss at every \(\rho\in I\). Integrate as in the main proof, now using \(C_4 c\,\nu([0,1))\le\nu(I)\) instead of vanishing inner mass. This proves both assertions with a radius uniform in the exponents covered by each.