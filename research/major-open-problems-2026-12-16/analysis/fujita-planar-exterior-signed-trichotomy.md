# Small signed data at planar exterior Fujita criticality

Research draft, 17 December 2026. Companion to [Exact critical Fujita lifespan outside a planar obstacle](fujita-planar-exterior-exact-lifespan.md), whose quantitative linear-kernel input and scale test we reuse. The proof passed an independent hostile review; literature screening is preliminary. These are parabolic results for the nonnegative source \(u^2\), not the different odd source \(|u|u\), nor the damped wave equation.

Let \(\Omega\), \(h\), \(S_t\), and \(\kappa=(4\pi)^{-1}\) be as in the companion (connected planar exterior of a smooth compact obstacle with interior, \(h=\log|x|+O(1)\) normalized harmonic, Dirichlet heat semigroup). Now let \(0\ne f\in C_c^\infty(\Omega;\mathbb R)\) have either sign and put \(m=\int h f\). For the bounded classical solution of \(u_t=\Delta u+u^2\), \(u(0)=\varepsilon f\), \(u|_{\partial\Omega}=0\), let \(T_\varepsilon\) denote its lifespan, \(M(t)=\int h u(t)\), and \(s(t)=\log\log(t+e)\).

**Trichotomy (for fixed \(f\), sufficiently small positive \(\varepsilon\)).**
1. If \(m>0\), \(T_\varepsilon<\infty\) and the companion's phase formula still holds:
\[
 s(T_\varepsilon)=\frac{1}{\kappa\varepsilon m}-\frac{{\cal C}_{\Omega,f}}{\kappa}+o(1),\qquad
 {\cal C}_{\Omega,f}=\int_0^\infty\left[\frac{\int h(S_t f)^2}{m^2}-\kappa s'(t)\right]dt.
\]
2. If \(m<0\), \(T_\varepsilon=\infty\) and \(M(t)<0\) for all \(t\), with \(M(t)\sim-1/(\kappa\log\log t)\) for each fixed sufficiently small \(\varepsilon\). More precisely,
\[
 \frac1{-M(t)}=\frac1{\varepsilon |m|}+\kappa s(t)+{\cal C}_{\varepsilon,f}+o_{t\to\infty}(1),\qquad
 {\cal C}_{\varepsilon,f}\longrightarrow{\cal C}_{\Omega,f}\quad(\varepsilon\downarrow0).
\]
3. If \(m=0\), \(T_\varepsilon<\infty\), with the different double-exponential scale \(\lim_{\varepsilon\downarrow0}\varepsilon^2\log\log T_\varepsilon=1/(\kappa A_f)\). In fact define
\[
 v=S_t f,\quad z_2(t)=\int_0^t S_{t-a}(v(a)^2)\,da,\quad
 z_3(t)=2\int_0^t S_{t-a}(v(a)z_2(a))\,da,
\]
\[
 A_f=\int_0^\infty\!\int h v^2,\quad B_f=2\int_0^\infty\!\int h v z_2,\quad
 D_f=\int_0^\infty\left[\int h(z_2^2+2v z_3)-\kappa A_f^2s'(t)\right]dt .
\]
Then \(A_f>0\), all displayed integrals defining the constants converge absolutely, and
\[
 \boxed{\ s(T_\varepsilon)=\kappa^{-1}
 \left(\frac1{A_f\varepsilon^2}-\frac{B_f}{A_f^2\varepsilon}
     +\frac{B_f^2}{A_f^3}-\frac{D_f}{A_f^2}\right)+o(1).\ }
\]
Replacing \(s(T_\varepsilon)\) throughout by \(\log\log T_\varepsilon\) changes an \(o(1)\) term only.

**Prior scope.** Pinsky, [Bull. LMS 37 (2005), 417–426](https://doi.org/10.1112/S0024609305004327), considers the same sign of source on **the whole space** and establishes blowup at zero ordinary mass and existence of both global and nonglobal examples at fixed negative mass. This is compatible with a classification of sufficiently small multiples of a fixed compact datum and is not the planar exterior weighted-mass result. Recent [arXiv:2609.17318](https://arxiv.org/abs/2609.17318) studies lifespan orders at zero ordinary mass for the whole-space heat equation, not the exterior harmonic-mass clock or its phase. Ikeda–Sobajima [arXiv:1711.00994](https://arxiv.org/abs/1711.00994) in particular includes signed data with *strictly positive* logarithmic moment outside the disk for the rough upper lifespan bound; its hypothesis excludes the zero and negative branches. Fino–Sobajima [arXiv:2503.20480](https://arxiv.org/abs/2503.20480), Theorems 1.1 and 4.1, prove vanishing of the harmonic-weighted mass for nonnegative solutions of the **absorption** equation at the planar critical exponent; replacing their solution by its negative gives a prior vanishing-mass result for the sign-definite nonpositive subcase of our negative branch. They do not give the logarithmic leading rate or scattering phase stated here, nor the sign-changing negative-mass basin. Initial targeted searches for sign-changing planar exterior quadratic heat flow by negative or zero logarithmic moment and exact lifespan found no match to the above package. This is a bounded search rather than a priority certification.

## 1. Signed estimates and a quantitative Gaussian moment comparison

All norms \(\|\cdot\|_{1,h}\) in this note are **absolute**, \(\int h|\cdot|\). Put \(a(t)=[(2+t)\log(2+t)]^{-1}\). The companion's kernel bounds are \(\|S_t g\|_\infty\le C a(t)\|g\|_{1,h}\) for \(t\ge1\) and the quantitative Uchiyama parabolic formula (2). Also \(S_t h=h\), and there is a fixed \(\psi=1+q\asymp1+|x|^2\) with \(\Delta(h\psi)\le Ch\) as in §2 of the companion.

The exact Duhamel identity gives \(u(t)-\varepsilon S_t f\ge0\), \(M'(t)=\int h u^2\), and
\[
 V(t):=\|u(t)\|_{1,h}\le \varepsilon\|f\|_{1,h}+[M(t)-\varepsilon m]. \tag{S1}
\]
The rightmost difference is exactly the weighted mass of the nonnegative nonlinear Duhamel term, so no assertion about the sign of \(u(t)\) is used. Kato's inequality \((\partial_t-\Delta)|u|\le u^2\) and \(\Delta(h\psi)\le Ch\) give the spatial moment bound
\[
 J(t):=\int h\psi |u(t)|,\qquad J'\le C V+\|u(t)\|_\infty J. \tag{S2}
\]
These estimates can be justified by regularizing \(|u|\) convexly and cutting off at infinity; on every compact finite time interval before blowup the comparison \(|u(t)|\le \varepsilon e^{Ut}S_t|f|\) for an \(L^\infty\) bound \(U\) follows directly from \((\partial_t-\Delta)|u|\le U|u|\), and provides Gaussian tails. All differentiations can alternatively be taken in integrated time form.

Here is the signed version of the companion's §3 calculation. Let \(\ell=\log t\), \(r=t/\ell^4\) for large \(t\), and let \(g\) be a signed orbit (not necessarily \(u\)) with weighted mass \(M_g(t)=\int h g(t)\). Suppose that for some scale \(Q=Q(t)>0\) and uniform constant,
\[
 \|g(r)\|_{1,h}+\|g(t)\|_{1,h}\le CQ,\quad
 \|g(b)\|_\infty\le C Q a(b)\ (b=r,t),\quad
 \int h\psi|g(r)|\le C Q(2+r).
\]
Write \(E_t=\|g(t)-S_{t-r}g(r)\|_{1,h}\). Then
\[
 \left|\int h g(t)^2-\frac{\kappa M_g(t)^2}{t\ell}\right|
 \le \frac{C Q}{t\ell}E_t+
       \frac{C Q^2\log\ell}{t\ell^2}. \tag{S3}
\]
To prove this, restrict \(g(r)\) to \(\{|y|\le\sqrt t/\ell,\ h(y)\ge1\}\), call the restriction \(g_0\) and its signed weighted integral \(m_0\). The discarded **absolute** mass is \(O(Q/\ell^2)\): outside the radius use the moment at \(r\), and on the fixed bounded region \(h<1\) use the old sup bound \(O(Qa(r))\). Set \(w=S_{t-r}g_0\). Then \(\|g(t)-w\|_{1,h}\le E_t+O(Q/\ell^2)\) and \(|M_g(t)-m_0|\) satisfies the same bound. Smoothing gives \(\|w\|_\infty\le C Q/(t\ell)\). To control the outer integral below, use \(|w|\le S_{t-r}|g_0|\) and \(\Delta(h\psi)\le Ch\) to obtain \(\int h\psi |w|\le CQt\). The quadratic integral changes by at most \((\|g(t)\|_\infty+\|w\|_\infty)\|g(t)-w\|_{1,h}\). Symmetry gives \(\int w^2=\iint g_0(y)K_{2(t-r)}(y,z)g_0(z)\), so (2) yields
\[
 \int w^2=\frac{m_0^2}{2\pi t\ell^2}
       + O\!\left(\frac{Q^2\log\ell}{t\ell^3}\right).
\]
Here the kernel error is charged to \((\int h|g_0|)^2\), not to \(m_0^2\); the latter can even be zero. The same three regions as in the companion, inside radius \(\sqrt t/\ell\), the annulus to \(\sqrt t\,\ell\), and its exterior, show that replacing \(h\) by \(\ell/2\) costs \(O(Q^2\log\ell/(t\ell^2))\). This uses the bound \(\int w^2\le C Q^2/(t\ell^2)\), not a positive lower bound. Now \(|m_0^2-M_g(t)^2|\le C Q(E_t+Q\ell^{-2})\) proves (S3).

For the signed linear orbit \(g=S_t f\), both time norms and moments in (S3) are bounded with a fixed \(Q\), by positivity domination by \(S_t|f|\), conservation of its weighted mass, (1) and the moment weight. Here \(E_t=0\) and \(M_g=m\). Thus for \(m\ne0\) the integral \({\cal C}_{\Omega,f}\) converges absolutely by (S3), and on fixed time intervals
\[
 \frac{M'(t)}{M(t)^2}\longrightarrow
       \frac{\int h(S_t f)^2}{m^2}
 \quad(\varepsilon\downarrow0)
 \tag{S4}
\]
by Duhamel, \(\|u-\varepsilon S_t f\|_{1,h}=O_t(\varepsilon^2)\), and bounded sup norm. Unlike for positive data there is no pointwise upper bound by \(S_t f\); the absolute bound uses \(S_t|f|\).

## 2. Positive and negative harmonic mass

If \(m>0\), (S1) gives \(V(t)\le C_f M(t)\), since \(M(t)\ge\varepsilon m\). The \(t/2\) Duhamel argument of the companion, now on the absolute sup, gives
\[
 \|u(t)\|_\infty\le C a(t)M(t),\qquad J(t)\le C(2+t)M(t)
 \tag{S5}
\]
until the first \(M(t)=\delta\sqrt{\log(2+t)}\), with a fixed small \(\delta\). Indeed, use absolute \(V(t/2)\le C M(t)\) in the old linear term, and \(\|u(s)\|_\infty^2\) in the recent term; the critical factor absorbing the latter is \(M(t)/\log(2+t)\). For \(J/M\) use (S2) and \(M'\ge0\), exactly as for a nonnegative datum. With \(Q=M(t)\), the orbit \(g=u\) in (S3) has \(E_t=M(t)-M(r)\le C M(t)^2\log\ell/\ell\). Thus the error in \(M'/M^2-\kappa s'\) is bounded by the integrable estimate \(C\log\ell/(t\ell^{3/2})\) up to the moving cap. It follows as in the companion that this first crossing \(\tau_\varepsilon\) exists and tends to infinity as \(\varepsilon\downarrow0\). Use (S4) and dominated convergence with the same truncation at \(\tau_\varepsilon\); the integrated inverse-mass identity yields the phase for its clock.

The final scale test remains valid for signed restart \(g\) provided \(\int hg\,\phi_R(0)\ge b\) for every \(R\ge R_1\), rather than merely a lower bound for its integral in the inner ball. This condition follows at the crossing by taking \(R_1=C(2+\tau_\varepsilon)\) and using
\[
 \int h g\,\phi_R(0)\ge M(\tau_\varepsilon)-\int_{\{q>R/2\}} h|g|\ge M(\tau_\varepsilon)/2,
\]
from (S5). The test identity bounds its right side by \(\int |u|\,|(\partial_t+\Delta)(h\phi)|\), so does not need \(u\ge0\). Therefore the remaining clock is \(o(1)\), as in the companion.

If \(m<0\), work initially only until a possible first \(M=0\). On this interval the exact estimate (S1) gives \(V(t)\le\varepsilon(\|f\|_{1,h}+|m|)\). The bootstrap with absolute size \(\varepsilon\) instead of \(M\), and (S2), give
\[
 \|u(t)\|_\infty\le C\varepsilon a(t),\qquad J(t)\le C\varepsilon(2+t).
 \tag{S6}
\]
For explicitness, the \(t/2\) old term is at most \(C_0\varepsilon a(t)\); the recent term at a first exit of \(C_1\varepsilon a(t)\) is at most \(C C_1^2\varepsilon^2 a(t)/\log(2+t)\), absorbed for sufficiently small \(\varepsilon\). For \(J/\varepsilon\), (S2) and this bound allow the linear-in-\(2+t\) barrier. On bounded initial times ordinary comparison gives the needed bounds. These estimates are conditional only on \(M\le0\), not on any assumed decay of \(-M\).

Apply (S3) with \(Q=\varepsilon\) and \(E_t=M(t)-M(r)\le C\varepsilon^2\log\ell/\ell\), as \(M'\le \|u\|_\infty V\). Converting to the \(s(t)\) clock gives
\[
 \left|\frac{dM}{ds}-\kappa M^2\right|
       \le C\varepsilon^2(1+s)e^{-s}\qquad(s\ge s_0), \tag{S7}
\]
with a fixed large \(s_0\) and constants independent of \(\varepsilon\). In bounded \(s\)-intervals, \(dM/ds=O(\varepsilon^2)\) as long as \(M\le0\), so no crossing can occur there for sufficiently small \(\varepsilon\). Let \(Z=-M\) and choose \(c=|m|/2\), then choose \(K>\kappa c\). Enlarge \(s_0\), if needed, so for all \(b\ge0\),
\[
 C(1+s_0+b)e^{-s_0-b}(1+K b)^2\le (K/c-\kappa)c^2.
\]
For \(0<\varepsilon\le1\) the positive function \(z(s)=c\varepsilon/[1+K\varepsilon(s-s_0)]\) then satisfies \(z'\le-\kappa z^2-C\varepsilon^2(1+s)e^{-s}\), and \(Z(s_0)>z(s_0)\) by the bounded-time estimate. Scalar comparison with (S7) gives \(Z\ge z\) until any putative first crossing; this rules out that crossing in finite time. The bound (S6) independently rules out finite-time blowup while \(M<0\). Hence the solution is global. By (S7) and the barrier,
\[
 \left|\frac{d(1/Z)}{ds}-\kappa\right|
 \le C(1+s)e^{-s}\,[1+K\varepsilon(s-s_0)]^2/c^2
\]
for \(s\ge s_0\), with a fixed integrable majorant even as \(\varepsilon\downarrow0\). This yields the stated scattering phase
\({\cal C}_{\varepsilon,f}=\int_0^\infty(M'/M^2-\kappa s')\,dt\).
Local convergence (S4), a bounded majorant on \([0,s_0]\) by \(Z\gtrsim\varepsilon\), and dominated convergence in \(s\) show \({\cal C}_{\varepsilon,f}\to{\cal C}_{\Omega,f}\). The large-time mass asymptotic follows.

## 3. Zero harmonic mass: finite integrals and early expansion

Suppose \(m=0\). The signed linear orbit \(v=S_tf\) has the improved bounds, for large \(t\),
\[
 \|v(t)\|_\infty\le C\frac{\sqrt{\log\log t}}{t(\log t)^{3/2}},
 \qquad {\cal W}(t):=\int h v(t)^2
   \le C\frac{\log\log t}{t(\log t)^2}. \tag{S8}
\]
To prove them, apply the semigroup square directly to the **compact** initial datum \(f\). The leading part of \(K_{2t}(y,z)\) on that compact set is a constant times \(h(y)h(z)/(t(\log t)^2)\): the Gaussian exponential changes from 1 by \(O(1/t)\), and (2) is valid there because the minimum of \(h\) on the support is positive. (The restriction \(h\ge1\) in (2) can be replaced by any fixed positive lower bound.) Its integral against \(f(y)f(z)\) is zero. Thus \(\|v(t)\|_2^2\le C\log\log t/[t(\log t)^3]\). Smoothing from \(t/2\) with the free kernel \(L^2\to L^\infty\) bound gives the first estimate in (S8). For the second, \(h\le C\log t\) on \(|x|\le t\), and the rest of the weighted square integral is exponentially small by the free Gaussian tail from compact data. Also \(\int h\psi |v(t)|\le C(2+t)\), by the linear orbit of \(|f|\) and the moment argument. In particular \(\|v\|_\infty\) is time-integrable, \(0<A_f<\infty\), and
\[
 \int_t^\infty {\cal W}(b)\,db\le C\,\frac{\log\ell}{\ell},\qquad
 \int_t^\infty \|v(b)\|_\infty\,db\le C\,\frac{\sqrt{\log\ell}}{\sqrt\ell},\quad \ell=\log t.
 \tag{S9}
\]

The nonnegative \(z_2\) has \(M_2(t)=\int_0^t{\cal W}\to A_f\), \(\|z_2(t)\|_\infty\le C a(t)\), and \(\int h\psi z_2(t)\le C(2+t)\). For the sup split Duhamel at \(t/2\), using \(\int_0^\infty{\cal W}<\infty\) for the early part and \(\int_{t/2}^t a^2\le C a(t)/\log(2+t)\) for the recent part. For the moment, \(\int h\psi v^2\le \|v\|_\infty\int h\psi|v|\le C\) while the diffusion cost is \(C M_2\). For \(z_3\), \(\sup_t\|z_3(t)\|_{1,h}\le 2 A_f\int_0^\infty\|v\|_\infty<\infty\). Consequently \(B_f\) and the \(2v z_3\) part of \(D_f\) converge absolutely. For the \(z_2^2\) part, apply (S3) with \(g=z_2\), \(Q=1\), \(E_t=\int_r^t\mathcal W\le C(\log\ell)^2/\ell^2\). Replacing \(M_2(t)\) by \(A_f\) costs \(O(\log\ell/(t\ell^2))\) by (S9). This proves absolute convergence of the remaining renormalized integral defining \(D_f\).

Let \(t_*=\exp(\varepsilon^{-4})\), \(s_*=s(t_*)\). On \([0,t_*]\) there is a genuine perturbative expansion in the norm
\[
 \|g\|_{X(T)}=\sup_{0\le t\le T}\bigl[a(t)^{-1}\|g(t)\|_\infty+\|g(t)\|_{1,h}\bigr].
\]
Write \(\mathcal D(F)(t)=\int_0^t S_{t-b}F(b)\,db\). Weighted mass and the divided Duhamel estimates just used imply
\[
 \|\mathcal D(gh)\|_{X(T)}\le K_T\|g\|_{X(T)}\|h\|_{X(T)},\qquad K_T=C(1+s(T)).
 \tag{S10}
\]
In (S10) the symbol \(h\) as a bilinear argument denotes an arbitrary function, not the fixed harmonic weight in \(X\). Indeed the early sup and weighted mass gain \(\int_0^T a(t)dt\le C(1+s(T))\), while the recent sup gains only a bounded constant after division by \(a(t)\); near time zero use \(L^\infty\) contractivity. The linear orbit \(v\) is uniformly bounded in \(X(T)\). Thus \(u=\varepsilon v+\mathcal D(u^2)\) is a contraction in a ball of radius \(2\varepsilon \sup_T\|v\|_{X(T)}\) since \(\varepsilon K_{t_*}\to0\). Its fourth-order approximation is
\[
 u=\varepsilon v+\varepsilon^2 z_2+\varepsilon^3 z_3+\varepsilon^4 z_4+
              O_{X(t_*)}(\varepsilon^5 K_{t_*}^4),\qquad
 z_4=\mathcal D(z_2^2+2vz_3).
\]
This follows by bounding the degree-\(j\) terms by \(C_f K_T^{j-1}\) for \(j=1,\ldots,4\), inserting the polynomial into the fixed-point equation and bounding its degree-\(\ge5\) residual using (S10); the contraction transfers that residual bound to \(u\). In particular the error above is \(o(\varepsilon^4)\). Taking the weighted signed mass at \(t_*\), use conservation and (S9). The tails from \(A_f,B_f\) respectively cost \(O(\varepsilon^6\log(1/\varepsilon))\) and \(O(\varepsilon^5\sqrt{\log(1/\varepsilon)})\), while convergence of the subtracted \(D_f\) integral costs \(o(\varepsilon^4)\). Hence
\[
 M(t_*)=\varepsilon^2 A_f+\varepsilon^3 B_f+
          \varepsilon^4(\kappa A_f^2 s_*+D_f)+o(\varepsilon^4). \tag{S11}
\]

## 4. Zero harmonic mass: uniform late propagation and restart

For every time before blowup write \(u=\varepsilon v+W\), where \(W=\mathcal D(u^2)\ge0\) and \(\int hW=M(t)\) since \(m=0\). The expansion on \([0,2]\) (or the same Picard argument at time 2) gives \(M(1)\ge c_f\varepsilon^2>0\), \(\|W\|_\infty=O(\varepsilon^2)\) there, and \(\int h\psi W(1)=O(\varepsilon^2)\) by local Gaussian domination. The following holds for \(t\ge1\) until the first \(M(t)=\delta\sqrt{\log(2+t)}\), with a sufficiently small fixed \(\delta\):
\[
  \|W(t)\|_\infty\le C a(t) M(t),\qquad
    \int h\psi W(t)\le C(2+t)M(t). \tag{S12}
\]
Indeed, at a first exit of the sup barrier \(A a(t)M(t)\), restart \(W\) at \(t/2\) for \(t\ge2\) and use as recent source \(u^2\le2 W^2+2\varepsilon^2 v^2\). The bound on the recent integral after division by \(a(t)M(t)\) is
\[
 C A^2 M(t)/\log(2+t)+ C_f\varepsilon^2/[M(t)\log(2+t)].
\]
The second term is bounded independently of \(A\) and \(\varepsilon\) since \(M(t)\ge c_f\varepsilon^2\). Choose \(A\) large first, then \(\delta\) small for the first term. For the moment, the diffusion costs \(CM\), the source \(2W^2\) costs \(\le2\|W\|_\infty\int h\psi W\), and \(2\varepsilon^2\int h\psi v^2\le C_f\varepsilon^2\le C_f' M\). Divide by \(M\) (nondecreasing) and use the linear-in-time barrier, with \(\delta\) again small. This proves (S12) without assuming that \(u\) is nonnegative.

For \(t\ge t_*\) in this regime, apply (S3) to \(g=W\), \(Q=M(t)\). From (S12), the \(r=t/(\log t)^4\) age error is
\[
 E_t=M(t)-M(r)\le
 C M(t)^2\frac{\log\ell}{\ell}
 +C\varepsilon^2\frac{(\log\ell)^2}{\ell^2},
\]
using \(u^2\le2W^2+2\varepsilon^2v^2\), (S8), and \(\log r=\ell-4\log\ell\). This estimate holds even in the initial interval where \(r<t_*\), since the same bound applies at \(r\ge1\) with \(M(b)\le M(t)\). Since \(\varepsilon^2/M(t)\le C_f\), (S3) gives the same error \(C\log\ell/(t\ell^{3/2})\) for \(\int h W^2/M(t)^2-\kappa s'(t)\) as in the positive-mass case. To pass to the actual derivative \(M'=\int h u^2\), the additional cross and square terms satisfy
\[
 \frac{|\int h[u^2-W^2]|}{M(t)^2}
 \le \frac{2\varepsilon\|v(t)\|_\infty}{M(t)}
             +\frac{\varepsilon^2{\cal W}(t)}{M(t)^2}
 \le C\left[\frac{\varepsilon^{-1}\sqrt{\log\ell}}{t\ell^{3/2}}
             +\frac{\varepsilon^{-2}\log\ell}{t\ell^2}\right]. \tag{S13}
\]
Integrating the two terms from \(t_*\) to infinity, where \(\ell\) starts at \(\varepsilon^{-4}\), gives respectively \(O(\varepsilon\sqrt{\log(1/\varepsilon)})\) and \(O(\varepsilon^2\log(1/\varepsilon))\), both \(o(1)\). The integral of the prior error from \(t_*\) is also \(o(1)\). Further, the relative error in \(M'/M^2\) versus \(\kappa s'\), pointwise in \(t\ge t_*\) under the cap, is \(o(1)\) uniformly, from the same formulas. Thus there is a first crossing \(\tau_\varepsilon>t_*\): (S12) and the linear bound rule out blowup before the crossing, and positive lower derivative in the \(s\) clock rules out forever staying below it. The early \(X(t_*)\) estimate ensures no previous crossing. Integrating gives
\[
 \kappa(s(\tau_\varepsilon)-s_*)=
  \frac1{M(t_*)}-\frac1{M(\tau_\varepsilon)}+o(1).
\]
At the crossing, \(M(\tau_\varepsilon)\to\infty\), while the signed weighted absolute second moment is
\(\int h\psi|u|\le C(2+\tau_\varepsilon)[M(\tau_\varepsilon)+\varepsilon]\le C'(2+\tau_\varepsilon)M(\tau_\varepsilon)\).
Thus the same signed final scale test as in §2 gives \(s(T_\varepsilon)-s(\tau_\varepsilon)=o(1)\). Finally invert (S11):
\[
 \frac1{M(t_*)}=\frac1{A_f\varepsilon^2}-\frac{B_f}{A_f^2\varepsilon}
           -\kappa s_*+\frac{B_f^2}{A_f^3}-\frac{D_f}{A_f^2}+o(1).
\]
The early secular term \(-\kappa s_*\) cancels the later restart clock exactly. This proves the zero-mass phase formula, including the additive constant.

## Audit priorities

- For the negative branch, (S1) is an exact absolute-variation control before a possible sign crossing, and (S7) is established independently of the lower barrier for \(|M|\). The lower barrier is proved afterwards. This ordering is essential.
- For the zero branch, the old signed cancellation is used only for the linear orbit \(v\). The actual positive Duhamel remainder is \(W\), not \(u\), and the nonlinear closure compares the signed derivative through (S13). A weighted signed mass cannot substitute for an absolute tail in the restart argument.
- Both signs of the first correction \(B_f\) are allowed. The cancellation phase is not a formal series: the early fourth-order error is \(o(\varepsilon^4)\) at the moving \(t_*\) and the late integrated errors are \(o(1)\).
