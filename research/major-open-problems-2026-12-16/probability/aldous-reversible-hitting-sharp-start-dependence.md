# Sharp dependence of a reversible-chain hitting time on its starting state

Research draft, 18 December 2026. Proposed proof, not externally refereed.

## 1. The two dependence metrics

[Aldous, Mixing Times and Hitting Times (12 January 2010), Open Problem 2, PDF p. 9](https://www.stat.berkeley.edu/~aldous/Talks/MChitting.pdf#page=9) asks for a bound on the dependence of \(X_0\) and a stationary hitting time \(T_A\) in a reversible chain, in terms of relaxation time divided by mean hitting time. His suggested example is maximal correlation over functions of the two variables.

**Theorem.** Suppose \(X\) is a finite irreducible reversible continuous-time Markov chain with invariant law \(\pi\) and relaxation time \(\tau\) (inverse spectral gap). For a nonempty proper \(A\), let \(T=\inf\{t\ge0:X_t\in A\}\), \(m=\mathbb E_\pi T>0\), and \(\delta=\tau/m\). Set
\[
D=\bigl\|\mathcal L_\pi(X_0,T)-\pi\otimes\mathcal L_\pi(T)\bigr\|_{\mathrm{TV}} .
\]
There is an absolute \(C\) for which
\[
D\le C\delta(1+\log_+(1/\delta)).
\tag{1}
\]
The order as \(\delta\downarrow0\) is sharp, even for rate-one walks on simple regular expanders and single-vertex targets, and even for the weaker dependence coefficient that tests only rectangles. The sharp upper and lower orders also hold when conditioning the initial law on \(X_0\notin A\) and using the conditional mean in \(\delta\). In contrast, the maximal correlation at stationarity is exactly one for every such \(A\). After conditioning away the atom there are still reversible chains with \(\delta\downarrow0\) and maximal correlation tending to one.

## 2. Upper bound via a positive killed eigenfunction

Use \(L^2(\pi)\) throughout, extending functions on \(U=A^c\) by zero. Let \(B\) be the compression of \(-L\) to \(U\), where \(L\) is the generator. The killed semigroup is \(e^{-tB}\), and \(B\) is strictly positive definite: zero energy for \(-L\) would force a constant on the whole irreducible state space, but the extension vanishes on \(A\). Put \(a={\bf1}_U\) and \(S(t)=\mathbb P_\pi(T>t)=\langle a,e^{-tB}a\rangle_\pi\). In particular \(m=\langle a,B^{-1}a\rangle_\pi\). For \(t>0\) the hitting-time density starting at \(x\) is
\[
f_x(t)=(B e^{-tB}a)(x),
\tag{2}
\]
using the zero extension also for \(x\in A\).

Take \(\delta\le e^{-1}\), since otherwise (1) follows after increasing \(C\). The lowest eigenvalue \(\lambda\) of \(B\) satisfies \(\lambda\le1/m\) by \(m\le\|a\|_2^2/\lambda\le1/\lambda\). All other eigenvalues are at least \(1/\tau\): in every two-dimensional subspace of functions supported on \(U\) some nonzero function has zero \(\pi\)-mean, and its Rayleigh quotient is at least \(1/\tau\). If \(|U|=1\), there are no other eigenvalues. Thus the lowest eigenvalue is simple. Choose a nonnegative unit eigenfunction \(\phi\) by minimizing the Rayleigh quotient and replacing the minimizer by its absolute value, which cannot increase the Dirichlet form. Write \(c=\pi\phi=\langle a,\phi\rangle_\pi\in(0,1]\). Poincaré gives
\[
\|\phi-c\|_2^2=1-c^2\le\tau\lambda\le\delta .
\tag{3}
\]
The nonnegative slow contribution to the stationary survival is \(c^2e^{-\lambda t}\); all remaining contributions to \(S\) are nonnegative by the self-adjoint expansion. As a result,
\[
\mathbb P_\pi(T\le t)\le \delta+t/m\qquad(t\ge0).
\tag{4}
\]
The mass \(\pi(A)\) at zero is included.

The \(L^2\) estimate (3) would lose a square root in the dependence bound. Instead, positivity and killing give \(\phi\le e^{\lambda s}P_s\phi\) pointwise: this is equality for the killed expectation before multiplying by the exponential, and allowing hits only adds nonnegative terms. Let \(s=\tau\log(1/\delta)\). Spectral contraction of \(P_s\) on centered functions and \(\lambda s\le\delta\log(1/\delta)\) give
\[
\begin{aligned}
\tfrac12\|\phi-c\|_1
 &=\pi(\phi-c)_+\\
 &\le (e^{\lambda s}-1)c+e^{\lambda s}\|P_s(\phi-c)\|_1\\
 &\le (e^{\lambda s}-1)c+e^{\lambda s}\delta\sqrt\delta
 \le C_1\delta\log(1/\delta).
\end{aligned}
\tag{5}
\]
The semigroup inequality holds on all states, including those in \(A\), where its left side is zero.

For \(t\ge s\), decompose (2) as \(f_\cdot(t)=\lambda c e^{-\lambda t}\phi+g_t\), where \(g_t=B e^{-tB}(a-c\phi)\) is the fast part. Since \(s\ge\tau\), the maximum of \(y e^{-ty}\) over \(y\ge1/\tau\) is \(\tau^{-1}e^{-t/\tau}\). Also \(\|a-c\phi\|_2\le\sqrt{1-c^2}\le\sqrt\delta\). Thus \(\int_s^\infty\|g_t\|_2dt\le\sqrt\delta e^{-s/\tau}=\delta^{3/2}\).

The two probability measures in \(D\) both give mass \(\mathbb P_\pi(T\le s)\) to the early time region, so its contribution to half the absolute variation is at most this mass. In the late region \(D\) is bounded by integrating \(\tfrac12\|f_\cdot(t)-\pi f_\cdot(t)\|_1\). For the slow part the integral is at most \(c\|\phi-c\|_1/2\); for the fast part it is at most \(\int_s^\infty\|g_t\|_2dt\). Equations (4) and (5) prove (1).

For conditioning away \(A\), put \(p=\pi(A)\). Restrict the two joint measures to \(X_0\notin A\), under which both have mass \(1-p\), then renormalize. Their distance is at most \(D/(1-p)\). The second marginal of the resulting product is the *unconditioned* time law; its distance from the conditional law is \(p\), since the only time atom at zero corresponds exactly to \(X_0\in A\). Thus the new dependence is at most \(D/(1-p)+p\). For small \(\delta\) (4) gives \(p\le\delta\) and \(\delta_U=\tau/\mathbb E_\pi[T\mid X_0\notin A]=(1-p)\delta\asymp\delta\). To cover all cases directly in \(\delta_U\), use the lower eigenvalue bound \(\lambda\ge p/\tau\), from \((\pi f)^2\le(1-p)\|f\|_2^2\) for functions supported on \(U\). It gives \(m\le(1-p)\tau/p\) and hence \(p\le\delta_U\). Therefore small \(\delta_U\) also implies small comparable \(\delta\); for larger \(\delta_U\) the trivial TV bound suffices.

## 3. Sharpness on simple regular expanders

Fix \(d\ge3\) and a sequence of simple \(d\)-regular expanders with \(N\to\infty\), for example using [Friedman's theorem in Bordenave's formulation, Theorem 1](https://arxiv.org/pdf/1502.04482#page=2). Use rate-one continuous-time simple random walks; stationarity is uniform and \(1/2\le\tau\le C_d\). Take \(A=\{v\}\), \(p=1/N\). The stationary expected number of entrances at positive times up to \(t\) is \(t/N\), so \(F(t)=\mathbb P_\pi(T\le t)\le(1+t)/N\) and \(m\ge c_dN\). The preceding eigenvalue bound gives \(m\le\tau N\), so \(\delta\asymp_d1/N\).

Let \(Z=\int_0^t{\bf1}_{\{v\}}(X_u)du\). The \(L^2(\pi)\) spectral gap bounds \(P_u(v,v)\le p+(1-p)e^{-u/\tau}\). Consequently
\[
\mathbb E_\pi Z=pt,\qquad
\mathbb E_\pi Z^2
 =2p\int_0^t (t-u)P_u(v,v)du
 \le2pt(pt+\tau),\qquad
F(t)\ge\frac{pt}{2(pt+\tau)}.
\tag{6}
\]
The last inequality is Cauchy–Schwarz on \(Z{\bf1}_{\{Z>0\}}\), and occupation implies a hit.

Set \(R=\lfloor\tfrac14\log_{d-1}N\rfloor\) and \(t=\eta R\), for a fixed small \(\eta>0\). The ball of radius \(R\) about \(v\) has size \(O_d((d-1)^R)=o(N)\). From any start at distance greater than \(R\), hitting \(v\) by time \(t\) requires at least \(R\) jumps. The jump count is Poisson with mean \(t\), and for e.g. \(\eta=e^{-1}(d-1)^{-16}\), its upper tail at \(R\) is at most \((e\eta)^R=O_d(N^{-4})\). For the rectangle
\[
\{\operatorname{dist}(X_0,v)>R\}\times[0,t]
\]
the independent product thus gives mass at least \(c_d\log N/N\) by (6), while the true joint law gives at most \(O_d(N^{-4})\). The same test conditional on \(X_0\notin A\) removes at most the atom \(1/N\) from the time factor and scales the two factors by \(1/(1-1/N)\) as appropriate, preserving the lower order. This proves sharpness of the logarithm, including for dependence defined by the supremum only over rectangles.

## 4. Why maximal correlation cannot decay

Under stationarity, \({\bf1}_{\{T=0\}}={\bf1}_A(X_0)\) almost surely, and this nonconstant indicator has correlation one with itself. This is not merely an atom problem. On three states \(u,v,w\), give \(u,v\) stationary mass \(p\) each and \(w\) mass \(1-2p\). Independently of everything, refresh from this law at rate one and flip \(u\leftrightarrow v\) at rate \(r=p^{-2}\) while in that pair. The chain is reversible. On the centered subspace the refresh generator is \(-I\), and the flip adds one negative eigenvalue \(-2r\) and one zero, so \(\tau=1\). Take \(A=\{u\}\). Starting at \(w\), one needs to leave \(w\) first, at rate \(2p\), so \(m\ge(1-2p)/(2p)\).

Under the initial law conditioned on \(X_0\ne u\), compare \(F={\bf1}_{\{X_0=v\}}\) to \(G={\bf1}_{\{T\le p\}}\). From \(v\), the chance of a flip before the first refresh and before time \(p\) is \(r(1-e^{-(r+1)p})/(r+1)=1-o(1)\). From \(w\), a hit by time \(p\) requires a departure by that time, of probability at most \(2p^2\). Thus \(\mathbb P(F\ne G)=o(p)\) whereas \(\mathbb P(F=1)=p/(1-p)\sim p\). Their covariance and each variance are asymptotic to \(p\), so their correlation tends to one as both stationary and conditional relaxation-to-mean ratios tend to zero.

## 5. Prior and relation to Problem 1

The usual killed-semigroup expansion for the marginal stationary hitting law and sharp reversible marginal estimate are classical: see [Aldous–Fill, §3.5, especially Proposition 3.23](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch3.S5.html). The new quantity here is the joint law with the *initial state*, with its sharp loss of a logarithm compared to the known reversible marginal estimate. The pointwise domination in (5) upgrades the ground-state \(L^2\) error to the requisite \(L^1\) scale; the expander test rules out a linear bound for joint TV in the relaxation ratio. This answers the broader dependence question and refutes the suggested maximal-correlation interpretation, without asserting independence of multiple meeting times. A targeted search for a direct answer to Open Problem 2 or a sharp joint TV bound did not locate one.
