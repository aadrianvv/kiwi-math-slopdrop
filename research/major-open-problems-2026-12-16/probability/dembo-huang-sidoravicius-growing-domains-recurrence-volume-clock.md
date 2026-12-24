# The volume clock for increasing networks and the growing-domain recurrence conjecture

Research manuscript, 19 December 2026 UTC. This proves the unrestricted **recurrence direction** of [Dembo–Huang–Sidoravicius, *Walking within growing domains: recurrence versus transience*, Conjecture 1.2, EJP 2014, Assumption 1.1 and §1](https://arxiv.org/pdf/1312.4610#page=2). Their Theorem 1.4(a) had the transience direction. The new application uses exactly [Li–Park, *Recurrence and transience of random walks on monotonically changing environments*, Lemmas 2.1–2.3 and the equality in the proof of Lemma 2.3](https://arxiv.org/pdf/2609.28848#page=7) (September 2026). It retains a nonpositive term in that equality for the stopped law, then uses Cauchy–Schwarz. This is an application of their accumulated-current method, not a new electrical identity or a new proof of their initial/limiting-network theorems.

Earlier results do not give this scope. DHS Theorem 1.4(b) assumed homothetic uniform domains and separated radii. [Huang 2019, Proposition 1.13, Remarks 1.14–1.15 and Proposition 1.18](https://arxiv.org/pdf/1607.00552#page=7) obtained weak recurrence in more regular lazy or separated-plateau regimes and expressly distinguished those results from Conjecture 1.2; his separate IDLA result is [arXiv:1809.11022](https://arxiv.org/abs/1809.11022). [Kumamoto–Kijima–Shirai 2024, full version Theorem 5.2](https://arxiv.org/pdf/2405.09102#page=14) gives an expected-return criterion for their reflected boxes in \(d\ge4\). [Moumeni, November 2026, Corollary 1.7 and §1.3](https://arxiv.org/pdf/2611.15999#page=8) gives almost-sure recurrence for uniformly elliptic lazy boxes on plateaux with a diffusive burn-in. Li–Park's stated results in the increasing case compare one walk with its initial or limiting *static* network; they resolve DHS Conjecture 1.10 (their Conjecture 1.5), not the growing-domain volume criterion of DHS Conjecture 1.2. We do not claim a solution of DHS's separate two-environment monotonicity Conjecture 1.8.

## 1. Increasing-network volume estimate

Let \(c_j(x,y)=c_j(y,x)\ge0\) on a countable vertex set, nondecreasing in the integer index \(j\) for each pair. The walk uses \(P_j(x,y)=c_j(x,y)/\pi_j(x)\) for its transition from time \(j\) to \(j+1\), where \(\pi_j(x)=\sum_y c_j(x,y)\). Assume the prescribed environments are deterministic (or condition on an independent environment). Write \(V_j=\sum_x\pi_j(x)<\infty\), and start at \(o\) at time \(a\) with \(\pi_a(o)>0\). States with no incident weight cannot be reached from this start while isolated. Any self-loop weights may be included in \(\pi_j\) and \(V_j\). With \(\tau=\inf\{j>a:X_j=o\}\), put \(S_j=\mathbb P_{a,o}(\tau>j)\). Then
\[
 \boxed{\quad \sum_{j=a+1}^{\infty}\frac{S_j^2}{V_j}\le\frac{1}{\pi_a(o)}.\quad} \tag{1}
\]
In particular \(\sum_j V_j^{-1}=\infty\) implies infinitely many returns to \(o\) almost surely. For \(n>a\) the displayed bound gives \(S_n\le \min\{1,(\pi_a(o)\sum_{j=a+1}^n V_j^{-1})^{-1/2}\}\). One can restrict to the growing component of the start before evaluating \(V_j\): restricting all other edge weights to zero preserves edgewise monotonicity.

Here is the stopped-current calculation, including the terms needed for (1). Set \(\mu_j(x)=\mathbb P(X_{j\wedge\tau}=x)\), \(\nu_j(x)=\mathbb P(X_j=x,\ j<\tau)\), and \(\rho_j(x)=\nu_j(x)/\pi_j(x)\) with value zero at a zero-weight site. Then \(\mu_a=\nu_a=\delta_o\), \(\mu_j\ge\nu_j\), and, in counting pairing,
\[
 (L_j\rho_j)(x)=\sum_y c_j(x,y)(\rho_j(x)-\rho_j(y))
                      =\mu_j(x)-\mu_{j+1}(x). \tag{2}
\]
Indeed a dead path is held at its stopping vertex, and only the living law supplies steps. In particular killed arrivals are still recorded in \(\mu_{j+1}\) and no missing mass enters (2). For countably many edges these expressions are integrable: \(0\le \rho_j\le1/\pi_a(o)\) by induction since \(\nu_{j+1}(x)\le \sum_y c_j(y,x)\rho_j(y)\) and \(\pi_j(x)\le\pi_{j+1}(x)\).

Present Li–Park's parallel-edge construction as follows. Orient each distinct unordered pair \(e=(x,y)\) once and put
\[
   I_j(e,u)={\bf1}_{0<u<c_j(x,y)}\big(\rho_j(x)-\rho_j(y)\big)
\]
in the Hilbert space with the sum over oriented representatives and Lebesgue integral in \(u\). This is square integrable by the preceding bound and finite \(V_j\). If \(i\le j\), the common interval of the two layers has length \(c_i(e)\), so (2) gives
\[
 \langle I_i,I_j\rangle
   =\sum_{\{x,y\}}c_i(x,y)(\rho_i(x)-\rho_i(y))(\rho_j(x)-\rho_j(y))
   =\langle \mu_i-\mu_{i+1},\rho_j\rangle.
\]
Self-loops have zero net current and contribute neither to (2) nor to this pairing. Let \(J_T=\sum_{j=a}^{T-1}I_j\). Expanding its squared norm and telescoping the off-diagonal terms is exactly Li–Park's identity:
\[
 0\le\|J_T\|^2
  =\sum_{j=a}^{T-1}\big(2\langle\mu_a,\rho_j\rangle
                       -\langle\mu_j,\rho_j\rangle
                       -\langle\mu_{j+1},\rho_j\rangle\big). \tag{3}
\]
Before the first positive return \(\rho_j(o)=0\) for \(j>a\); the initial source contributes \(2/\pi_a(o)\), of which \(1/\pi_a(o)\) is canceled by the \(j=a\) term \(\langle\mu_a,\rho_a\rangle\). Drop the remaining nonnegative \(\mu_{j+1}\)-pairings, use \(\mu_j\ge\nu_j\), and apply Cauchy–Schwarz at each time:
\[
 \frac{(\sum_x\nu_j(x))^2}{V_j}
 \le \sum_{x:\pi_j(x)>0}\frac{\nu_j(x)^2}{\pi_j(x)}
 \le \langle\mu_j,\rho_j\rangle.
\]
Letting \(T\to\infty\) proves (1).

If the inverse-volume sum diverges, every tail of it diverges. The decreasing \(S_j\) must then tend to zero by (1), so the return occurs almost surely from each deterministic starting time at \(o\). At every successive visit the same argument applies conditionally by the time-inhomogeneous strong Markov property (condition on its integer time). Hence all successive return times are finite almost surely, not merely of infinite total expectation. If the limiting active graph is connected and \(\sup_j\pi_j(x)<\infty\) at each vertex, the walk visits every vertex infinitely often: along any fixed finite path from \(o\), after all its edges have appeared, their positive lower weights and the vertex upper weights give a uniform positive probability for following that path. Use successive returns separated by at least the path length as trials.

## 2. DHS's literal non-lazy walk

In DHS Assumption 1.1, the domains are connected, nested subsets of \(\mathbb Z^d\), \(d\ge3\), with
\[
 B_{f(t)}\cap\mathbb Z^d\subset D_t\subset B_{Cf(t)}\cap\mathbb Z^d
\]
for a finite \(C\) and strictly positive, nondecreasing and unbounded \(f\). The source uses the unmodified nearest-neighbor simple random walk, with the transition from \(j\) to \(j+1\) made among the neighbors in \(D_{j+1}\). Thus take \(c_j\) to be the indicator of the lattice edges with both endpoints in \(D_{j+1}\). Its volume is at most \(2d\,|D_{j+1}|\le C_d'(1+f(j+1))^d\), with the constant allowed to depend on \(C\). If the initial singleton convention requires a holding step until a neighbor appears, start the argument once the first edge is available; discarding finitely many times is immaterial.

For nondecreasing \(f\), divergence of \(\int_0^\infty f(t)^{-d}\,dt\) is equivalent to divergence of \(\sum_{j\ge1} f(j)^{-d}\). In this case the preceding estimate proves exact almost-sure recurrence, with neither laziness nor geometric regularity of the outer boundary, growth plateaux, isoperimetric assumptions, or separation of scales. Indeed the recurrence proof uses only the volume *upper* bound. Combined with the author's Theorem 1.4(a) under their stated two-sided geometric assumption, this gives the iff in Conjecture 1.2 for their original walk. The theorem may be applied pathwise to an independent random schedule after conditioning on it.
