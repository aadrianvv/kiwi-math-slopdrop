# The exceptional times of the Brownian span process have dimension strictly below one

For real Brownian motion on \([0,\infty)\), let \(K_t=\{b-a:0\le a\le b\le t,\ B_a=B_b\}\), and let \(E\subset(0,\infty)\) be the times at which \(s\mapsto K_s\) is not constant on any neighborhood of \(t\). **Theorem.** There is an absolute \(\rho>0\) such that almost surely
\[
                         \frac12\le \dim_H E\le 1-\rho .
\]
This quantifies the span-set plateau mechanism used in the [span-volume solution](evans-pitman-tang-brownian-span-volume-absolute-continuity.md) of [Evans–Pitman–Tang Open Problem 3.6](https://arxiv.org/pdf/1506.02021#page=11). It is not a claimed exact dimension. The strict Brownian-wall persistence gap of [Mallein–Miłoś (2019), Theorem 1.1](https://arxiv.org/pdf/1507.08578#page=2) was used there in probability. For the directional time-cell covering here, we give a self-contained quantitative, nonoptimal gap using elementary Ornstein–Uhlenbeck spectral theory; it does not require the exact persistence exponent. Targeted searches for the span change-time set and its dimension did not locate an earlier statement.

## 1. A polynomial error in the Brownian-wall estimate

For independent standard Brownian paths \(X,W\), put \(q_\epsilon(W)={\bf P}\{\epsilon+X_u\ge W_u,\ 0\le u\le h\mid W\}\) for fixed \(h>0\). There are universal \(\kappa,\eta>0\) such that, for all sufficiently small \(\epsilon>0\),
\[
                  {\bf P}\{q_\epsilon(W)>\epsilon^{1+\kappa}\}
                           \le C_h\epsilon^\eta .                        \tag{1}
\]
To prove this, Lamperti-transform both Brownian paths on \(u\in[\epsilon^2/(2c^2),h]\), where \(c>0\) is a small fixed number. The two processes \(e^{-s/2}X(e^s), e^{-s/2}W(e^s)\) are independent stationary Ornstein–Uhlenbeck processes with standard Gaussian invariant law and covariance \(e^{-|s-r|/2}\). Rotate them to independent \(D=(\widetilde X-\widetilde W)/\sqrt2\) and \(C=(\widetilde X+\widetilde W)/\sqrt2\). The log interval has length \(T=\log(2c^2h/\epsilon^2)\); relabel it \([0,T]\). The wall event implies \(D_s\ge-c\) throughout. The environmental good event is \(\int_0^T\widetilde W_s\,ds\ge-\delta T\), for a small fixed \(\delta>0\). Its complement has probability at most \(e^{-\delta^2T/8}\) by Gaussian variance at most \(4T\).

Let \(U(x)=\min(x_+,1)\). For the OU generator \(\mathcal L=(\partial_x^2-x\partial_x)/2\) let \(\lambda_c(\theta)\) be the bottom of \(-\mathcal L+\theta U\) with Dirichlet killing at \(-c\), in standard Gaussian \(L^2\). For all sufficiently small fixed \(\theta>0\) and then all sufficiently small \(c\),
\[
                           \lambda_c(\theta)\ge \frac12+\frac{m\theta}{4},
\quad m=\int_0^\infty U(x)\,2x^2\,d\gamma(x)>0.                            \tag{2}
\]
At \(c=0\) odd reflection gives ground state \(g_0(x)=\sqrt2 x\) and a gap of one above \(1/2\), from the odd Hermite eigenvalues. For a normalized form vector, either its unperturbed energy is at least \(1/2+m\theta/2\), or the gap places it within \(O(\sqrt\theta)\) in norm of \(g_0\) up to scalar sign/phase. In that case the bounded \(U\)-expectation is at least \(m/2\). This gives \(1/2+m\theta/2\) at \(c=0\). For continuity as \(c\downarrow0\), extend near-minimizers by zero to the line. Their full Gaussian Sobolev energies are bounded, so the high Hermite tail is uniformly small and the embedding into Gaussian \(L^2\) is compact. A strong \(L^2\) limit, weak in the form domain, vanishes on the negative half-line; its local ordinary Sobolev representative has zero trace at 0, so is admissible for the half-line form. Lower semicontinuity and the bounded potential prove convergence of the bottoms, giving (2).

On survival and the good event, \(\int(C-D)\ge-\sqrt2\delta T\), while \(D\ge U(D)-c\). Exponential Markov, independence, the Gaussian moment bound \({\bf E}e^{\theta\int C}\le e^{2\theta^2T}\), and the killed Feynman–Kac norm in stationary \(L^2(\gamma)\) therefore give
\[
 {\bf E}[q_\epsilon(W);\text{good}]
 \le \exp\{[\sqrt2\delta\theta+c\theta+2\theta^2-\lambda_c(\theta)]T\}
 \le e^{-(1/2+\kappa)T}.                                                  \tag{3}
\]
Here first take \(\theta\) small, then \(c,\delta\) small in (2), and \(\kappa>0\) fixed. For clarity, the last Feynman–Kac factor is \(\langle1,e^{-T(-\mathcal L+\theta U)_D}1\rangle\le e^{-T\lambda_c(\theta)}\) on the killed domain, whose stationary mass is at most one. Whether to allow equality at \(-c\) does not affect the killed expectation. Now (3) is \(O_h(\epsilon^{1+2\kappa})\), and the bad environment probability is \(O_h(\epsilon^{\delta^2/4})\). Markov's inequality proves (1), with \(\eta=\min(\kappa,\delta^2/4)\). The same bound holds for \(-W\).

## 2. A directional late-time cell bound

Fix disjoint compact old and late time intervals \(I,J\subset(0,\infty)\) with \(\max I<\min J\). Fix \(h>0\) small enough that the old segment \((I-[0,h])\) and the late segment \((J-[0,h])\) lie strictly inside two positively separated blocks, with old block above time 0. Call \(t\in J\) a contact time if some \(a\in I\) has \(B_a=B_t\) and the two reversed increment paths of length \(h\) are ordered everywhere, in either direction. On each fixed compact Brownian time horizon restrict temporarily to \(\sup|B|\le M\).

Choose an open older interval \((l,r)\) disjoint from the enlarged late block and an inner compact interval \([A,B']\subset(l,r)\) covering \(I-[0,h]\) with margin. Condition off \((l,r)\). In reverse chronological order the inner path is dominated, **on the bounded-path restriction**, by \(C_M\) times a Brownian path \(Y\) with independent standard normal starting value, using a constant independent of all time cells. Indeed its density relative to that reversed reference equals
\[
 \frac{p_{A-l}(B_l,Y_{\rm end})\,p_{r-B'}(Y_0,B_r)}
      {p_{r-l}(B_l,B_r)\,\varphi(Y_0)} .
\]
The heat kernels have fixed positive time parameters; bounded \(B_l,B_r,Y_0\) bound the denominator away from zero and the numerator from above. We may thus bound the probability under the product law of the unchanged exterior and the independent older reference, times \(C_M\).

Consider a mesh-\(d\) interval in \(J\), with deterministic representative \(t_i\) within distance \(d\) of each point in the cell; let \(z_i=B_{t_i}\), \(W_i(u)=B_{t_i-u}-B_{t_i}\). Take \(e=d^{1/2-b}\) with a small universal \(b>0\). Except on an event superpolynomial in \(d\), the older reference and the exterior late Brownian block both have oscillation at distances \(d\) at most \(e\). This uniform modulus bound follows by the reflection principle on \(O(d^{-1})\) deterministic overlapping windows of length \(O(d)\). A contact in the cell, with older time \(a\) approximated by a mesh point in the reversed reference, implies its older grid value is within \(2e\) of \(z_i\) and its next increments dominate \(W_i-4e\) or lie below \(W_i+4e\) throughout \([0,h]\). All these older grid segments stay inside the strict inner interval. Conditional on the exterior, the start value at each grid point has bounded density and is independent of its future increments. Union-bounding the \(O(d^{-1})\) possible old grid points gives conditional probability at most \(C d^{-1}e(q_{4e}(W_i)+q_{4e}(-W_i))\), besides the modulus exception. Both \(W_i\) signs have the standard Brownian wall law **uniformly** over the deterministic late representatives; no independence across cells is needed. By (1), the unconditional probability that this late cell contains a contact, with the original bounded-path restriction, is
\[
               O_{M,I,J,h}\bigl(d^{-1}e^{2+\kappa}+e^\eta\bigr)
                             =O_{M,I,J,h}(d^{\rho_0})                    \tag{4}
\]
for some universal \(\rho_0>0\), on choosing \(b\) sufficiently small.

## 3. The exceptional set

For dyadic mesh \(d\) the expected number of late cells in \(J\) meeting that localized contact set, on the bounded restriction, is \(O(d^{-1+\rho_0})\). The sum over dyadic meshes of their expected \((1-\rho_0/2)\)-covering costs is finite. Thus their almost-sure Hausdorff dimension is at most \(1-\rho_0/2\). Let \(M\to\infty\) through integers and use countably many rational old and late intervals and positive \(h\)'s; the dimension exponent is independent of these localizations.

Almost surely every \(t>0\) has a complete excursion in a strictly earlier subinterval, by the Brownian interior-excursion argument on all positive rational horizons. If \(t\in E\) and \(B_t\ne B_0\), the compactness argument for the [two-sided span plateau](evans-pitman-tang-brownian-span-volume-absolute-continuity.md) gives a lag limit strictly between \(0,t\), with endpoint equality and one weak sign of all comparison increments. Its earlier endpoint \(a\in(0,t)\) and any sufficiently small backward duration \(h\) fall in one of the localized contact sets just covered. The leftover zero set \(B_t=B_0\) has Hausdorff dimension \(1/2\), and is itself contained in \(E\), since lag \(t\) then belongs to \(K_t\) and not to any \(K_s\) with \(s<t\). This proves the claimed bounds, taking \(\rho\le\min(\rho_0/2,1/2)\).
