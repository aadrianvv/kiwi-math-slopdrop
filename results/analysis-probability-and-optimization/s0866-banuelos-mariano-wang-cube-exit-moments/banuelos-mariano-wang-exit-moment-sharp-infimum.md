# Sharp spectral infimum of Brownian exit moments, including fractional orders

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

For standard Brownian motion (generator \(\Delta/2\)), let \(\tau_D\) denote the exit time of a nonempty open set \(D\subset\mathbb R^d\), and let \(\lambda(D)>0\) be the bottom of the Dirichlet \(-\Delta\) spectrum. Then for all \(d\ge2\) and every real \(p>0\),
\[
 \inf_{D:\,\lambda(D)>0}\lambda(D)^p\sup_{x\in D}\mathbb E_x\tau_D^p
 =2^p\Gamma(p+1).
 \tag{1}
\]
A single sequence of bounded connected perforated cubes in each dimension works for **all** \(p>0\). In fact the supremal survival of \(\lambda(D)\tau_D/2\) on this sequence converges uniformly on \([0,\infty)\) to \(e^{-t}\), with a uniform integrable exponential tail bound. The known lower bound, the known integer sharpness, and the periodic-hole construction origin are credited below.

This answers Bañuelos–Mariano–Wang [Conjecture 4.2 and (4.6), PDF p.14](https://arxiv.org/pdf/2003.06867v4#page=14), posed already as [Conjecture 2.3 and (2.7), March 2020, PDF p.7](https://arxiv.org/pdf/2003.06867v1#page=7), and extends sharpness to \(0<p<1\), beyond their conjectured sharpness range. Their final Theorem 1.1, (1.12), already gives the lower inequality for **every** real \(p>0\) and sharpness for integer \(p\). This note concerns the infimum over arbitrary domains, not the convex-domain infimum or the separate cube-maximizer problem.

## 1. The known lower bound, and the proposed gamma upper estimate

For bounded \(D\), use a nonnegative first eigenfunction \(\phi\) of \(-\Delta_D\). It is integrable and has positive integral. The probability initial law \(\phi\,dx/\int_D\phi\) has exponential exit time of rate \(\lambda(D)/2\): by symmetry the average survival at time \(t\) is
\[
 \frac{\langle\phi,e^{t\Delta_D/2}1\rangle}{\int_D\phi}
 =e^{-t\lambda(D)/2}.
\]
A supremum over deterministic starts is at least this average, for survival at each time as well as for every positive moment. The inequality extends to arbitrary \(D\) with \(\lambda(D)>0\) by taking \(D\cap B(0,R)\): their \(\lambda\)'s decrease to \(\lambda(D)\) by the compactly supported Rayleigh test functions, and their exit times are stochastically below those in \(D\) from the same starts. The argument is valid for disconnected exhaustion sets (the first nonnegative eigenfunction can be supported on an optimal component). This is the lower bound from the source, not a new inequality.

The proposed (4.6) has an immediate integrated-tail proof. Write \(M=\sup_x\mathbb E_x\tau_D<\infty\); if \(M=\infty\) it is vacuous. For a fixed start \(x\) put \(R_x(t)=\mathbb E_x(\tau_D-t)_+\). The Markov property gives exactly the source's (4.5):
\[
 R_x(t)=\mathbb E_x[1_{\{\tau_D>t\}}\mathbb E_{B_t}\tau_D]
 \le M\Pr_x(\tau_D>t)=-M R_x'(t)\quad\text{a.e.}
\]
Hence \(R_x(t)\le R_x(0)e^{-t/M}\le Me^{-t/M}\) by absolute continuity. This is stop-loss (equivalently increasing convex) domination by an exponential of mean \(M\). Integrating against \(p(p-1)t^{p-2}\) proves the slightly sharper form of (4.6):
\[
 \mathbb E_x\tau_D^p\le \Gamma(p+1) M^{p-1}\mathbb E_x\tau_D\quad(p>1).
 \tag{2}
\]
Indeed \(p(p-1)\int_0^s t^{p-2}(s-t)\,dt=s^p\), allowing direct Tonelli. At \(p=1\) (4.6) is immediate. This argument is a direct use of the classical residual-tail hypothesis in Burkholder's inequality (also displayed in [Bañuelos 1987, Lemma 2/Corollary 1](https://link.springer.com/content/pdf/10.1007/BF01297488.pdf#page=6)), which already gives the exponential-moment consequence. We do not claim an original abstract stochastic-order principle. Equation (2), together with the known van den Berg/Henrot–Lucardesi–Philippin sequence \(\lambda(D)M\downarrow2\), is already sufficient to settle Conjecture 4.2 for \(p\ge1\). Integrating a convex order against a concave \(t^p\) does not settle smaller \(p\).

## 2. An all-orders sharp family: periodic small holes and a time-uniform survival envelope

Following the geometry of van den Berg [Spectral bounds for the torsion function, 2017, Theorem 1 and §2](https://arxiv.org/pdf/1701.02172#page=3), now estimate its survival before integration. On the unit flat torus \(\mathbb R^d/\mathbb Z^d\), kill Brownian motion on the closed ball of radius \(\epsilon<1/4\) about zero; call the killing time \(T_\epsilon\), and let \(L_\epsilon\) be the first Dirichlet \(-\Delta\) eigenvalue of its complement. Then \(L_\epsilon>0\) and \(L_\epsilon\to0\). Positivity follows from the torus Poincaré inequality, since a sequence of purported near-constant unit Dirichlet functions would vanish on the positive-measure hole. For the upper limit, use a function equal to one outside \(2\epsilon\) and vanishing on the hole for \(d\ge3\), with energy \(O(\epsilon^{d-2})\); for \(d=2\) use a logarithmic cutoff from radius \(\epsilon\) to a fixed radius below \(1/2\), with energy \(O(1/|\log\epsilon|)\) and \(L^2\) norm tending to one.

Use the probability normalized Lebesgue measure on the torus. The killed semigroup satisfies \(\langle1,P^{\rm kill}_t1\rangle\le e^{-tL_\epsilon/2}\) by its \(L^2\) operator norm, extending zero on the hole. If \(q_s\) is the *free* torus heat kernel, the Markov property and pointwise domination by the free transition density give
\[
 \sup_z\Pr_z(T_\epsilon>t+s)
 \le \big(\sup_{z,y}q_s(z,y)\big)\int\Pr_y(T_\epsilon>t)\,dy
 \le \big(\sup q_s\big)e^{-tL_\epsilon/2}.
\]
By the absolutely convergent torus heat Fourier series, \(\sup q_s\to1\) as \(s\to\infty\). Take \(s=L_\epsilon^{-1/2}\), so \(L_\epsilon s\to0\). Including the trivial bound for times below \(s\), the preceding inequality gives, simultaneously in all starts and all \(u\ge0\),
\[
 \Pr_z(T_\epsilon>u)\le (1+o(1))e^{-u L_\epsilon/2}.
 \tag{3}
\]

Let \(U_\epsilon\subset\mathbb R^d\) be the periodic complement of the balls \(\overline B(k,\epsilon)\), \(k\in\mathbb Z^d\). Let \(D_{\epsilon,R}=(-R,R)^d\cap U_\epsilon\) with \(R=N+1/2\), \(N\) a positive integer. Thus no ball straddles the outer boundary, and the domain is bounded and connected for \(d\ge2\); the cubical unit-cell faces connect the cells, and within each cell the complement of the central ball connects to the faces. Let \(\psi\) be the positive torus ground state of the punctured torus, periodically extended (with zero on the balls). Outside the holes it solves \(-\Delta\psi=L_\epsilon\psi\). The ground-state identity for a smooth compactly supported \(f\) in \(D_{\epsilon,R}\),
\[
 \int|\nabla f|^2-L_\epsilon\int f^2
 =\int\psi^2|\nabla(f/\psi)|^2\ge0,
\]
follows by testing the ground-state equation and expanding the square; hence \(\lambda(D_{\epsilon,R})\ge L_\epsilon\). For its upper bound test \(f=\psi\,\chi(\cdot/R)\), with fixed smooth \(\chi\), supported in \((-1,1)^d\), and equal to one on \((-1/2,1/2)^d\). This product is in \(H^1_0(D_{\epsilon,R})\); testing the weak ground-state equation with \(\psi\,\chi^2\) gives excess energy \(\int\psi^2|\nabla\chi(\cdot/R)|^2\), where the gradient is with respect to the physical variable. Each unit periodicity cube has the same \(\int\psi^2\). Counting all intersected cells for the numerator and all complete inner cells for the denominator proves
\[
 L_\epsilon\le \lambda(D_{\epsilon,R})\le L_\epsilon+C_d/R^2.
 \tag{4}
\]
Take \(R=R_\epsilon\) so that \(R_\epsilon^2 L_\epsilon\to\infty\), and write \(\Lambda_\epsilon=\lambda(D_{\epsilon,R_\epsilon})\). A Brownian trajectory killed in this Euclidean domain cannot survive past its torus projection's first hit of the hole; leaving the outer cube can only shorten its lifetime. Thus (3)–(4) give
\[
 e^{-t}\le\sup_{x\in D_{\epsilon,R_\epsilon}}\Pr_x(\Lambda_\epsilon\tau_{D_{\epsilon,R_\epsilon}}/2>t)
 \le (1+o(1))e^{-t L_\epsilon/\Lambda_\epsilon}\quad(t\ge0).
 \tag{5}
\]
The lower bound is the eigenfunction average from Section 1, and the \(o(1)\) in the upper bound is independent of \(t,x\). Since \(L_\epsilon/\Lambda_\epsilon\to1\), this proves the claimed uniform convergence in absolute survival error. It is not an assertion of uniform relative convergence at arbitrarily large \(t\).

The same upper envelope applies to each starting point, so for every fixed \(p>0\), tail integration gives
\[
 \sup_x\mathbb E_x(\Lambda_\epsilon\tau_{D_{\epsilon,R_\epsilon}}/2)^p
 \le (1+o(1))\Gamma(p+1)(\Lambda_\epsilon/L_\epsilon)^p.
\]
Together with the known lower inequality this proves (1), from a sequence independent of \(p\). No exchange of a supremum and the limiting integral is required.

**Priority.** van den Berg's Theorem 1 already gives the perforated cubes and sharpness at \(p=1\), with first spectrum comparison and heat-kernel integration over the periodically repeated mixed Neumann/Dirichlet cell. Henrot–Lucardesi–Philippin, ESAIM COCV 24 (2018), Theorem 3.3, independently obtain \(p=1\) sharpness. The Bañuelos–Mariano–Wang paper already transfers this sharpness to all positive integers. The additions here are the direct real-\(p\ge1\) deduction from their own residual-tail bound and the unintegrated, uniform exponential upper envelope yielding sharpness also for \(0<p<1\); the periodic-hole domains and rare-target mixing mechanism are not new themselves. Targeted exact-source and follow-up searches did not locate the all-real sharpness assertion.
