# Sharp relative and total-variation exponential approximation for stationary hitting times

Research draft, 18 December 2026. Companion to the direct residual-mean proof of the additive Kolmogorov and Wasserstein bounds for Aldous's 2010 Open Problem 1; not an additional ranked problem.

## 1. Result

Let \(X\) be any finite irreducible continuous-time Markov chain with stationary law \(\pi\) and transition semigroup \(P_t\). It need not be reversible. For a nonempty proper target \(A\), let \(T=\inf\{t\ge0:X_t\in A\}\), \(m=\mathbb E_\pi T\), \(S(t)=\mathbb P_\pi(T>t)\), and \(d(t)=\max_x\|P_t(x,\cdot)-\pi\|_{\mathrm{TV}}\). Take \(s=t_{\rm mix}(1/4)=\inf\{t:d(t)\le1/4\}\), or the larger \(s=t_{\rm mix}(1/(2e))\) used in [Aldous's Open Problem 1](https://www.stat.berkeley.edu/~aldous/Talks/MChitting.pdf#page=8), and put \(\delta=s/m\).

**Theorem.** There are absolute constants \(C,\delta_0>0\) such that, if \(\delta\le\delta_0\), there are a quasi-stationary law \(\nu\) on \(A^c\), a rate \(\lambda>0\) (the true asymptotic decay rate from stationarity), and a coefficient \(a>0\), for which
\[
\|\nu-\pi\|_{\rm TV}+|\lambda m-1|+|a-1|\le C\delta,\qquad
\left|e^{\lambda t}S(t)-a\right|
   +\left\|\mathcal L_\pi(X_t\mid T>t)-\nu\right\|_{\rm TV}
 \le C\delta(2/3)^{\lfloor t/(8s)\rfloor}\quad(t\ge0).
\tag{1}
\]
Moreover, for all \(\delta>0\) after increasing \(C\),
\[
\left\|\mathcal L_\pi(T)-\operatorname{Exp}(1/m)\right\|_{\rm TV}\le C\delta .
\tag{2}
\]
The linear orders for the rate, amplitude, quasi-stationary distance and hitting-time total variation cannot be improved in general. No optimal contraction factor is asserted. The uniformly relative assertion uses the **decay rate** \(\lambda\), not the nearby equal-mean rate \(1/m\); a nonzero error of rates cannot be absorbed in a uniformly relative bound as \(t\to\infty\).

## 2. A short-time bound and a contraction after resurrection

Use \(\|\cdot\|_{\rm TV}\) for the supremum over events for a zero-mass signed measure (half its absolute variation). The usual Dobrushin contraction gives \(d(js)\le2^{-j}\), since the worst two-start distance at \(s\) is at most \(2d(s)\le1/2\).

First we need \(\mathbb P_\pi(T\le t)\le3(t+s)/m\) when \(s\le m\). Here is a short proof so that the theorem is standalone. If \(h(x)=\mathbb E_xT\), \(H=\max h\), then \(h\le s+P_s h\) by the Markov property, so \(H\le s+m+H/4\le(8/3)m\). Thus \(P_u h(x)\ge m/3\) for any \(u\ge s\). The first-hit decomposition, by stationarity and the strong Markov property, gives
\[
u\ \ge\ m-\mathbb E_\pi(T-u)_+
   =\mathbb E_\pi[{\bf1}_{\{T\le u\}}P_{u-T} h(X_T)] .
\]
Use \(u=t+s\), discard \(T>t\) on the right, and use the lower bound \(m/3\). This also counts initial states in \(A\).

For all \(t\ge0\) let \(K_t(x,B)=\mathbb P_x(X_t\in B,T>t)\); \(K_0\) multiplies by \({\bf1}_{A^c}\), and \(K_{t+u}=K_tK_u\). Write \(b=8s\), \(K=K_b\), and \(\epsilon=1-\pi K1=\mathbb P_\pi(T\le b)\le27\delta\). Then \(d(b)\le2^{-8}\). We use the following elementary fact. For any reference probability \(\sigma\), let the Markov kernel
\[
R_\sigma(x,\cdot)=K(x,\cdot)+(1-K1(x))\sigma
\]
replace the mass lost to killing by a fresh draw from \(\sigma\). Its worst two-start TV distance is at most
\[
\frac12+2d(b)+2\|\sigma-\pi\|_{\rm TV}.
\tag{3}
\]
Indeed, clip the row \(K(x,\cdot)\) pointwise at \(\pi\), and refill the missing mass with \(\pi\). The resulting probability row differs from \(R_\sigma(x,\cdot)\) by at most \(d(b)+\|\sigma-\pi\|_{\rm TV}\): the clipped mass was at most \(\sum_y(P_b(x,y)-\pi(y))_+\). Each clipped/refilled row has density \(f_x+1-\pi f_x\) relative to \(\pi\) with \(0\le f_x\le1\). The TV distance between two of them is \(\tfrac12\pi|g-\pi g|\) for \(g=f_x-f_y\in[-1,1]\), hence at most \(1/2\) by Cauchy–Schwarz and \(\operatorname{Var}_\pi g\le1\). This proves (3).

## 3. Conditional survivor contraction and the exact decay mode

Write \(\Phi_t(\mu)=\mu K_t/(\mu K_t1)\) when the denominator is positive, and \(\Phi=\Phi_b\). For two initial laws \(\mu,\xi\) with positive survivor masses,
\[
\Phi(\mu)-\Phi(\xi)=\frac{(\mu-\xi)R_{\Phi(\xi)}}{\mu K1}.
\tag{4}
\]
This identity follows by writing \((\mu-\xi)(1-K1)=-(\mu-\xi)K1\); the analogous equality holds for every shorter time. In particular the Dobrushin contraction coefficient in (3) applies to the numerator.

Assume \(\epsilon\le10^{-3}\), by fixing a sufficiently small absolute \(\delta_0\). On the closed ball \(\mathcal B=\{\mu:\|\mu-\pi\|_{\rm TV}\le1/20\}\) we have \(\mu K1\ge1-\epsilon-1/20\). Also \(\|\Phi(\pi)-\pi\|_{\rm TV}\le\epsilon\), simply by conditioning the stationary time-\(b\) law on no hit. Applying (3)–(4) first with \(\xi=\pi\) gives
\[
\|\Phi(\mu)-\pi\|_{\rm TV}\le \epsilon+
 \frac{1/2+2\cdot2^{-8}+2\epsilon}{1-\epsilon-1/20}\|\mu-\pi\|_{\rm TV}.
\]
This maps \(\mathcal B\) into itself. Applying (3)–(4) with any \(\xi\in\mathcal B\), now using \(\Phi(\xi)\in\mathcal B\), yields contraction at rate at most \(2/3\), since
\[
\frac{1/2+2\cdot2^{-8}+2/20}{1-\epsilon-1/20}<2/3.
\]
The fixed point \(\nu\) in this ball is within \(3\epsilon\) of \(\pi\). It is supported on \(A^c\). For \(0\le r\le b\), \(\Phi_r(\nu)\) is within \(2\|\nu-\pi\|_{\rm TV}+\epsilon\le7\epsilon\) of \(\pi\): transition without conditioning contracts TV, and conditioning changes the time-\(r\) law by at most \(\mathbb P_\nu(T\le r)\le\epsilon+\|\nu-\pi\|_{\rm TV}\). By commutation of the killed semigroup, \(\Phi_r(\nu)\) is also a fixed point of \(\Phi\), so equals \(\nu\). Thus \(\nu\) is quasi-stationary for all times. Its survival is multiplicative and continuous, hence \(e^{-\lambda t}\) with \(\rho:=e^{-\lambda b}=\nu K1\in[1-4\epsilon,1)\). The strict upper bound follows from finite irreducibility, which gives a positive chance of hitting \(A\) before \(b\) from each state.

Let \(\mu_0=\pi\), \(\mu_j=\Phi^j(\pi)\) for \(j\ge1\). Their TV distance to \(\nu\) is at most \(3\epsilon(2/3)^j\). For \(t=kb+r\), \(k=\lfloor t/b\rfloor\), \(0\le r<b\), \(\mathcal L_\pi(X_t\mid T>t)=\Phi_r(\mu_k)\), including the initial conditioning at \(t=0\). The time-\(r\) version of (4) has a stochastic kernel in the numerator (contraction coefficient at most one) and denominator at least \(1-\epsilon-1/20\). This gives the second error in (1).

For the first error let \(q_j=\mu_j K1\), so \(|q_j-\rho|\le3\epsilon(2/3)^j\). Multiplication of the survival probabilities gives
\[
e^{\lambda t} S(t)=
\left(\prod_{j<k}\frac{q_j}{\rho}\right)
\frac{\mu_k K_r1}{e^{-\lambda r}}.
\tag{5}
\]
This holds also for \(k=0\), where \(K_0\) accounts for the atom at zero. The last factor differs from one by at most \(3\epsilon(2/3)^k/\rho\). The product converges to \(a>0\), with \(|a-1|\le C_1\epsilon\), because the sum of the absolute logarithms of its factors is \(O(\epsilon)\). Its multiplicative tail after \(k\) factors differs from one by at most \(O(\epsilon(2/3)^k)\). Equation (5) proves the first error in (1). It also shows \(-t^{-1}\log S(t)\to\lambda\). Integrating \(S(t)=e^{-\lambda t}(1+O(\epsilon))\) gives \(\lambda m=1+O(\epsilon)\).

## 4. TV, sharpness, and exact prior

Under \(\nu\) the time \(T\) is exactly exponential of rate \(\lambda\), and applying the same hitting-time kernel to the two starting laws gives
\(\|\mathcal L_\pi(T)-\operatorname{Exp}(\lambda)\|_{\rm TV}\le\|\pi-\nu\|_{\rm TV}\).
The TV distance between exponential laws of rates \(\lambda\) and \(1/m\) is at most \(|\lambda-1/m|/\lambda=O(\epsilon)\): compare their densities by adding and subtracting \(m^{-1}e^{-\lambda t}\) and integrating. This proves (2) for small \(\delta\); otherwise use TV \(\le1\). For sharpness take the two-state chain with rates \(0\to1\) equal to \(p\) and \(1\to0\) equal to \(1-p\), with \(A=\{1\}\). Here \(s\) tends to a positive constant as \(p\downarrow0\), \(m=(1-p)/p\), \(\lambda=p\), \(a=1-p\), and \(\nu\) is the point mass at zero state. Thus the rate and prefactor errors and quasi-stationary variation distance are each \(p\asymp\delta\); the atom of mass \(p\) at time zero gives the same lower bound for (2).

[Aldous (1982), Theorem 1.4 and Lemmas 2.7–2.9](https://www.sciencedirect.com/science/article/pii/0304414982900163), uses exactly the worst-start threshold \(1/(2e)\) and gives a stationary additive bound of order \(\delta(1+\log_+(1/\delta))\) and a one-sided arbitrary-start exponential tail bound. The quasi-stationary comparison is already central to that paper: its Lemma 2.9 gives the logarithmically larger order for the quasi-stationary distance to \(\pi\) by cutting at an enlarged mixing time. Once its rate estimate is known, centering the quasi-stationary equation for one fixed mixing block also sharpens that TV comparison. The argument here is standalone and, by clipping/refilling and contracting the *conditioned* block map, gives the dimension-free decay of the remaining relative error in (1) without requiring an enlarged cutoff or irreducibility of the killed chain. [Oliveira (2013), Theorem 3.1](https://arxiv.org/pdf/1109.5684#page=16) controls relative tails using a rare-hit bound at a stricter mixing threshold and also addresses nonstationary starts. [Barbour–Pollett](https://arxiv.org/abs/1004.2252) compare quasi-stationary and resurrected equilibria under return-to-reference-state hypotheses. Here both (1) and (2) depend only on the original fixed-threshold ratio at stationarity; no assertion for arbitrary initial states is made.
