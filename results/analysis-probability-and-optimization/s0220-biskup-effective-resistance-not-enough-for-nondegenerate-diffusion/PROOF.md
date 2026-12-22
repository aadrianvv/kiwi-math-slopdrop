# Finite effective resistance does not imply nondegenerate random-conductance diffusion

Research draft. This answers the specific proposed effective-resistance substitution in Marek Biskup, *Recent progress on the Random Conductance Model* (2011), Problem 4.2 (printed p. 336), in the negative. It does not classify all sufficient conditions for nondegeneracy.

[Primary text, Problem 4.2](https://www.math.ucla.edu/~biskup/PDFs/papers/CSnotes-final.pdf#page=43); [resistance convention (1.20)](https://www.math.ucla.edu/~biskup/PDFs/papers/CSnotes-final.pdf#page=9). After Proposition 4.1, the generating-set criterion (4.6) uses integrability of reciprocal bond conductances. Problem 4.2 asks in particular whether it suffices to replace this by finite mean point-to-point effective resistance. We show otherwise with positive bounded nearest-neighbor conductances and stationary ergodic law, without an irreducibility or infinite-cluster obstruction. The one-dimensional zero harmonic mean mechanism is already Exercise 4.3 of the same source; the issue here is that connected higher-dimensional bypasses can give small *point* resistances without repairing a whole macroscopically insulating plane. Targeted searches for the exact effective-resistance replacement and layered counterexamples did not identify this answer in the prior literature.

## 1. Statement

For every d≥2 there is a stationary ergodic nearest-neighbor conductance law on Z^d, with every bond in (0,1], such that E R(0,x)<∞ for every fixed x, but the constant-speed discrete-time walk has a quenched and annealed Brownian limit of rank exactly d−1. For d=3 the fixed-point resistances can even have exponential moments (with the exponent allowed to depend on x), and for d≥4 one can have a deterministic bound of sup_{x,y} R(x,y).

Write vertices as (i,y)∈Z×Z^{d−1}. The bonds inside each layer have conductance 1; each bond (i,y)↔(i+1,y) has conductance c_i, where (c_i) is iid. Throughout take E(1/c_0)=∞. For the all-dimensions example take P(c_0≤s)=s^α, 0≤s≤1, with 1/2<α<1. The group-stationarity and ergodicity follow from stationarity and ergodicity of the iid shift in the first direction; the other coordinate shifts act trivially on environments. Every edge is present, and the total rate π_ω(0)=2(d−1)+c_{−1}+c_0 lies in [2(d−1),2d]. None of these assertions needs independent bonds.

## 2. Bypasses and effective resistances

For any finite-support unit flow θ from u to v, summation by parts gives 1=Σ_e θ(e)[f(e^−)−f(e^+)] for every f with f(u)=1,f(v)=0, summing once per oriented representative. Cauchy–Schwarz bounds R(u,v)≤Σ_e θ(e)^2/ω_e directly from (1.19)–(1.20); this argument needs no condition at infinity. Horizontal adjacent points have R≤1.

If d=2, send 1/L of the unit flow from (0,0) along layer 0 to (0,j), cross to (1,j), and return inside layer 1 to (1,0), for j=0,…,L−1. Horizontal loads are at most 1 on each of at most 2L edges, and the L crossing flows have squared energy 1/(Lc_0). Thus R(0,e_1)≤2L+1/(Lc_0)≤C c_0^{−1/2} with L=⌈c_0^{−1/2}⌉. This is integrable under the chosen law.

For m=d−1≥2, consider a finite fan in the positive orthant of a layer. At level n the mass is uniform on the C_n=binom(n+m−1,m−1) vectors k≥0 with Σ_j k_j=n. From k send fraction (k_j+1)/(n+m) of this mass along k→k+e_j. At a level-(n+1) vector k′ the incoming fractions sum to (Σ_j k′_j)/(n+m), over j with k′_j>0, giving uniform mass 1/C_{n+1}. The fan of depth L has energy at most mΣ_{n<L} C_n^{-1} (there are m C_n outgoing edges per level and each load is at most 1/C_n). Use such a fan and a reverse fan in adjacent layers, with 1/C_L crossing along each terminal position. Thus
\[
 R(0,e_1)\le 2m\sum_{n<L}C_n^{-1}+\frac1{c_0 C_L}.
\]
In d=3, take L=⌈1/c_0⌉ to obtain R(0,e_1)≤C(1+\log(1/c_0)); for the chosen law the logarithm has an exponential distribution. To get finite means or small exponential moments between arbitrary fixed vertices, concatenate finitely many nearest-neighbor flows, using the pointwise Cauchy–Schwarz bound on their superposition and then Hölder for the exponential moments.

If d≥4, Σ_n C_n^{-1} is finite, and the resistance is bounded uniformly *between every pair of vertices*, for every choice of strictly positive c_i≤1. Indeed, fan out from u=(i,y) and collect at v=(i′,y′) with two depth-L fans. Transport each of the C_L terminal portions 1/C_L along its vertical coordinate from i to i′, at energy C_L^{-1}Σ_{\min(i,i′)≤k<\max(i,i′)}c_k^{-1}. Shift their horizontal positions by y′−y inside layer i′ by translates of one fixed coordinate path of length H. Each edge sees at most H translates, so this piece has maximum absolute load ≤H/C_L and total absolute load ≤H, hence energy ≤H²/C_L. Superpose the two fans and the two transport pieces, at energy at most four times the sum of their energies even where they share edges. Let L→∞ for each fixed pair; the transport costs vanish, leaving the universal upper bound 8mΣ_n C_n^{-1}, independent of the pair and the environment. The bound holds simultaneously for all pairs.

## 3. Degeneracy and the actual annealed Brownian limit

Let \(\mathbb P\) be the environment law and \(Q(d\omega)=\pi_\omega(0)\mathbb P(d\omega)/\mathbb E\pi_\omega(0)\). For the environment \(\eta_k=\tau_{X_k}\omega\) viewed from the walk and the jump labels \(E_{k+1}=X_{k+1}-X_k\), the detailed balance identity for labeled transitions is
\[
 Q(d\omega)\,p(\omega,e)=Q(d\tau_e\omega)\,p(\tau_e\omega,-e),
 \qquad p(\omega,e)=\omega_{0,e}/\pi_\omega(0).
\]
In particular a stationary finite segment reverses with every label negated. The stationary environment chain is ergodic: if a bounded transition-invariant function exists, its Markov Dirichlet energy is zero, so it is invariant under every positive-conductance shift, including the ergodic shift in e_1. Equivalently, a shift-invariant event on the stationary chain has such a bounded conditional probability given the initial state, and conditioning it on longer prefixes yields that this probability is the event indicator.

Consider a bounded local \(\varphi\), and the antisymmetric observable \(q(\omega,e)=e\cdot e_1+\varphi(\tau_e\omega)-\varphi(\omega)\). Its stationary square energy is
\[
 \mathbb E_Q q(\eta_0,E_1)^2
 =\frac{2}{\mathbb E\pi_\omega(0)}\,
 \mathbb E_\mathbb P\bigl[c_0(1+\varphi\circ\tau_{e_1}-\varphi)^2\bigr].
\]
The horizontal shifts in \(\varphi\) are identically zero. To make this energy arbitrarily small, put \(b_M=\min(c_0^{-1},M),\ B_M=\mathbb E b_M,\ h_M=-1+b_M/B_M\), and let
\[
 \varphi_{M,k}=-\frac1k\sum_{\ell=1}^k\sum_{j=0}^{\ell-1}h_M\circ\tau_{e_1}^j .
\]
Then \(\varphi_{M,k}\circ\tau_{e_1}-\varphi_{M,k}=h_M-k^{-1}\sum_{\ell=1}^k h_M\circ\tau_{e_1}^\ell\) tends to \(h_M\) in \(L^2(\mathbb P)\) for fixed M by iid centering. As \(c_0≤1\), this also holds in the weighted energy, and
\[
 \mathbb E[c_0(1+h_M)^2]\le1/B_M\longrightarrow0.
\]
Thus the usual variational covariance (formula (3.36) and proof of Proposition 4.1 in the source) vanishes in direction e_1; orthogonal to e_1, the individual \(\varphi\)-corrected terms are just horizontal unit increments.

Here is a short direct argument for a full annealed process limit that does not invoke an invariance principle requiring reciprocal moments. For a general such stationary antisymmetric observable, write \(f(\omega)=\sum_e p(\omega,e)q(\omega,e)\), \(A_k=\sum_{i=0}^{k-1}q(\eta_i,E_{i+1})\), and fix a horizon N. The forward martingale is \(M_k=A_k-\sum_{i=0}^{k-1}f(\eta_i)\); the reverse martingale is \(B_j=\sum_{i=N-j}^{N-1}[-q(\eta_i,E_{i+1})-f(\eta_{i+1})]\) in the reversed labeled filtration. Then
\[
 2A_k=M_k-(B_N-B_{N-k})+f(\eta_0)-f(\eta_k).
\]
Both martingales have \(\mathbb E_Q |M_N|^2,\mathbb E_Q |B_N|^2\le N\mathbb E_Q q^2\). The squared maximum of the boundary \(f\) terms is bounded by the sum of their squared norms, hence by a universal constant times \((N+1)\mathbb E_Q q^2\). Doob's inequality therefore gives
\[
 \mathbb E_Q\max_{k≤N}|A_k|^2\le C(N+1)\mathbb E_Q q^2.
\]
Now \(A_k=X_k\cdot e_1+\varphi(\eta_k)-\varphi(\eta_0)\), and a fixed \(\varphi\) is bounded. Divide by N, take a limsup and make \(\mathbb E_Q q^2\) arbitrarily small using the preceding local functions. This proves \(\max_{k≤N}|X_k\cdot e_1|/\sqrt N\to0\) in annealed \(L^2\), under both Q and \(\mathbb P\) (their densities are bounded both ways).

The other d−1 coordinates are an actual martingale with bounded jumps and one-step conditional covariance \(2I_{d-1}/\pi_\omega(X_k)\). The stationary ergodic theorem for \(\eta_k\) makes the normalized bracket converge to \(2 I_{d-1}/\mathbb E\pi_\omega(0)\); the convergence holds on compact rescaled time intervals by monotonicity of the scalar bracket and continuity of its limit. Disintegration makes the same bracket conclusion hold quenched for \(\mathbb P\)-almost every environment, and the martingale functional CLT (bounded increments) gives the quenched and annealed horizontal Brownian limits. Combining by Slutsky with the annealed vanishing of the first coordinate proves the advertised annealed full-vector limit, with covariance \(2\operatorname{diag}(0,1,\ldots,1)/\mathbb E\pi_\omega(0)\).

## 4. A quenched maximal bound in every dimension

The first-coordinate upgrade works for any iid layer law with \(\mathbb E(1/c_0)=\infty\), in particular the power law of Section 1. Fix an integer \(m≥1\), and set
\[
 A_+(m)=\sum_{j=0}^{m-1}\frac{j+1}{c_j},\qquad
 A_-(m)=\sum_{j=0}^{m-1}\frac{j+1}{c_{-j-1}} .
\]
On the integers \([-m,m]\), define \(g_m(0)=0\), with outward increments \(g_m(j+1)-g_m(j)=(j+1)/(A_+c_j)\) and \(g_m(-j-1)-g_m(-j)=(j+1)/(A_-c_{-j-1})\) for \(0≤j<m\). Then \(g_m\) lies in \([0,1]\) and \(g_m(±m)=1\). Write \(I_k=X_k\cdot e_1\) and \(\tau_m=\inf\{k:|I_k|=m\}\). For \(0<|I_k|<m\) the conductance-weighted outward-minus-inward flux of \(g_m\) is \(1/A_+\) or \(1/A_-\); at zero it is \(1/A_++1/A_-\). Thus at every unstopped step the conditional mean increment of \(g_m(I_k)\) is at most \((A_+^{-1}+A_-^{-1})/[2(d-1)]\). Summing the drift for the process stopped at \(\tau_m\wedge N\), using nonnegativity and the value 1 at each exit, gives
\[
 P_0^\omega\!\left(\max_{k≤N}|I_k|≥m\right)
 \le \frac{N}{2(d-1)}\left(A_+(m)^{-1}+A_-(m)^{-1}\right).
\]
For each fixed K, the truncated strong law on the last half of the summation block gives \(\liminf_m A_\pm(m)/m^2 \ge \tfrac14\,\mathbb E[\min(1/c_0,K)]\) a.s. (subtract the two truncated prefix sums). Taking integer K→∞ gives \(A_\pm(m)/m^2\to\infty\). With \(m=\lceil\varepsilon\sqrt N\rceil\) this proves quenched first-coordinate negligibility, and the horizontal martingale bracket in Section 3 gives the joint quenched limit. In d=3 this holds for the very same law giving exponential point-resistance moments, and in d≥4 for the same law with bounded resistance diameter.

This conclusion concerns integrability, even deterministic boundedness, of Biskup's ordinary *point-to-point* resistances. It does not contradict alternative criteria expressed in terms of planar, cut, or box-to-box effective conductance, which probe a different quantity.