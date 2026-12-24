# Aldous's 1991 meeting-time conjecture for every finite Markov chain

Research candidate, 19 Dec 2026. Finite irreducible continuous-time Markov chains, with no reversibility, uniformity, laziness, or stationarity requirement on the initial states.

**Theorem.** For a chain with \(n\ge2\) states and maximum expected hitting time \(H=\max_{x,y}\mathbb E_x T_y\), the maximum expected meeting time \(M\) of two independent copies satisfies
\[
 M\le 160(n-1)H.
 \tag{1}
\]
More precisely, if \(H_{\rm s}\) is the corresponding maximum hitting time for the chain's additive reversibilization, then \(M\le20 H_{\rm s}\) and \(H_{\rm s}\le8(n-1)H\). The dependence on \(n\) cannot be improved in order. This answers Conjecture 1 on printed p. 187 of [David Aldous, *Meeting times for independent Markov chains*, Stochastic Process. Appl. 38 (1991), 185–193](https://www.stat.berkeley.edu/~aldous/Papers/me38.pdf#page=3). The different reversible harmonic-mean Conjecture 2 and coalescence questions are not asserted here.

## 1. Symmetrized hitting time is at most \(8(n-1)H\)

Let \(Q\) be the rate matrix (nonnegative off-diagonal), \(\pi\) its invariant probability, and \(Q^*\) its adjoint in \(L^2(\pi)\), the stationary time reversal. Then
\[
 Q_{\rm s}=(Q+Q^*)/2,\qquad c_{xy}=\pi_x(Q_{\rm s})_{xy}
   =\tfrac12(\pi_xQ_{xy}+\pi_yQ_{yx})\quad(x\ne y)
\]
define a reversible chain and its symmetric electrical conductances. The \(\pi\) masses sum to one. For every nontrivial cut \(A,A^c\), by stationarity its conductance equals the original outward stationary flow \(\sum_{x\in A,y\notin A}\pi_xQ_{xy}\), and also the inward flow.

Choose as \(A\) the shore of stationary mass at least \(1/2\). For any start in \(A\), the first exit is bounded by the hitting time of any fixed state in \(A^c\), whose mean is at most \(H\). Thus a stationary trajectory has probability at least \(\pi(A)/2\ge1/4\) of starting in \(A\) and leaving it by time \(2H\), by Markov's inequality. The expected number of outward transitions in that time under stationarity is \(2H\,c(A,A^c)\), which bounds that probability from above. Every cut consequently has capacity at least \(\kappa=(8H)^{-1}\).

For any distinct \(x,y\), max flow–min cut in the undirected conductances produces a unit flow with \(|f_e|\le c_e/\kappa\); equivalently give each directed orientation capacity \(c_e/\kappa\), cancel opposing flows and cycles, and keep only paths from \(x\) to \(y\). After cycle cancellation the unit flow decomposes into weighted simple paths, so \(\sum_e|f_e|\le n-1\). Its energy is at most
\[
 \sum_e f_e^2/c_e\le\kappa^{-1}\sum_e|f_e|\le8(n-1)H .
\]
By Thomson's principle this bounds effective resistance. The continuous-time commute identity with total vertex mass \(\sum\pi_x=1\) gives \(H_{\rm s}\le \max_{x,y}R_c(x,y)\le 8(n-1)H\); there is no discrete-time total-conductance multiplier in this normalization.

## 2. Arbitrary-start mixing in \(O(H_{\rm s})\) without reversibility

Put \(D=-Q\), \(S=-Q_{\rm s}=(D+D^*)/2\), and \(P_t=e^{-tD}\). Use \(L^2(\pi)\) throughout. The mean-zero subspace is invariant under all three operators and adjoints, and \(S\) is positive definite there. Denote by \(G=S^{-1}\) on this subspace extended by zero on constants. If \(g(x,y)\) is its integral kernel relative to \(\pi\), then
\[
 g(y,y)=\mathbb E_\pi^{\rm s} T_y\le H_{\rm s},
 \qquad \operatorname{tr}G=\sum_y\pi_y g(y,y)\le H_{\rm s}.
 \tag{2}
\]
Indeed \(Sg(\cdot,y)=\mathbf1_{\{\cdot=y\}}/\pi_y-1\), so \(g(y,y)-g(\cdot,y)\) solves the hitting-time Dirichlet equation. Its \(\pi\)-average is \(g(y,y)\). In particular \(\lambda_1(S)\ge 1/H_{\rm s}\) on the mean-zero subspace.

For the reversible heat kernel \(P_t^{\rm s}=e^{-tS}\), the diagonal excess \(P_t^{\rm s}(y,y)/\pi_y-1\) is nonnegative, nonincreasing by spectral expansion, and has integral \(g(y,y)\). Consequently at time \(t>0\) each diagonal excess is at most \(H_{\rm s}/t\); spectral Cauchy–Schwarz bounds the absolute off-diagonal excess by the same number. Thus for any \(f\) and \(u>0\),
\[
 \|f\|_2^2
 \le u\langle f,Sf\rangle+\langle f,e^{-uS}f\rangle
 \le u\langle f,Sf\rangle+(1+H_{\rm s}/u)\|f\|_1^2,
 \tag{3}
\]
using \(I-e^{-uS}\le uS\) and the uniform kernel bound. This all-times inequality is important; the reversible spectral gap alone would leave an extra dependence on \(\pi_{\min}\).

For a point-start density \(f_t=P_t^* f_0\) relative to \(\pi\), mass remains one and the density nonnegative. Put \(v(t)=\|f_t\|_2^2\). The skew part cancels in
\(v'(t)=-2\langle f_t,S f_t\rangle\). If \(v(t)\ge4\), take \(u=4H_{\rm s}/v(t)\) in (3) to obtain \(v'(t)\le-v(t)^2/(4H_{\rm s})\). Integrating the reciprocal until reaching 4 gives \(\|f_{H_{\rm s}}\|_2^2\le4\) uniformly over all starts. Subsequently use the gap from (2) on \(f_t-1\):
\[
 \|P_t(x,\cdot)-\pi\|_{\rm TV}
 \le \tfrac{\sqrt3}{2}\exp(-(t-H_{\rm s})/H_{\rm s})\quad(t\ge H_{\rm s}).
 \tag{4}
\]
In particular at \(4H_{\rm s}\) the bound is less than \(1/8\), with no assumption that the original chain is normal.

## 3. Stationary weighted collisions and a symmetrized trace bound

On the mean-zero subspace consider the positive self-adjoint operator
\[
 C=\int_0^\infty P_tP_t^*\,dt .
\]
The gap of \(S\) gives \(\|P_t\|_{2\to2}\le e^{-t/H_{\rm s}}\) there by energy dissipation, so the integral converges. Differentiating the integrand and integrating gives \(DC+CD^*=I\) on this subspace. Multiply by \(C\) and take traces to obtain
\[
 2\operatorname{tr}(S C^2)=\operatorname{tr} C,\qquad
 (\operatorname{tr} C)^2
 \le \operatorname{tr}(S C^2)\operatorname{tr}(S^{-1}),
\]
the second by Hilbert–Schmidt Cauchy–Schwarz for \(S^{1/2}C\) and \(S^{-1/2}\). In particular
\[
 \int_0^\infty\big(\|P_t\|_{\rm HS}^2-1\big)\,dt
 =\operatorname{tr} C\le \tfrac12\operatorname{tr}G .
 \tag{5}
\]
The subtracted \(1\) is precisely the contribution of the constant subspace. This comparison controls the integrated squared transition matrix even though \(P_t\) is not self-adjoint.

Now take two independent stationary copies \(X,Y\), and let
\(Z_t=\mathbf1_{\{X_t=Y_t\}}/\pi(X_t)\). Under \(\pi\otimes\pi\) its mean is 1, and direct conditioning gives
\[
 \mathbb E[Z_0 Z_t]=\sum_{x,y}\pi_x P_t(x,y)^2/\pi_y=\|P_t\|_{\rm HS}^2.
\]
Writing \(L_T=\int_0^T Z_t\,dt\), stationarity, (5), and then (2) give
\[
 \mathbb E L_T=T,\qquad
 \mathbb E L_T^2
 =2\int_0^T(T-t)\|P_t\|_{\rm HS}^2\,dt
 \le T^2+T\,\operatorname{tr}G.
\]
At \(T=H_{\rm s}\) the second moment inequality yields \(\mathbb P_{\pi\otimes\pi}(L_T>0)\ge1/2\), hence a meeting by that time with probability at least \(1/2\). The factor \(1/\pi(X_t)\) is essential for turning the stationary collision correlation into the Hilbert–Schmidt trace, also for very nonuniform stationary distributions.

From an arbitrary pair start, use (4) at time \(4H_{\rm s}\). The product law is within \(1/4\) total variation of \(\pi\otimes\pi\), so the probability of a meeting in the next \(H_{\rm s}\) units is at least \(1/4\). This implies a meeting by time \(5H_{\rm s}\) with that probability. The Markov property at successive deterministic blocks, with bounds uniform in both positions, yields \(M\le20H_{\rm s}\). Combining with §1 proves (1).

## 4. Sharp order and priority

On the one-directional cycle of \(n\) states, jump rate 1 to the next state gives \(H=n-1\). The difference of two independent copies is the symmetric nearest-neighbor walk with rate 1 in each direction on the same cycle. Starting at cyclic gap \(j\), its mean time to hit zero is \(j(n-j)/2\), by the second-difference equation. Thus \(M=\lfloor n^2/4\rfloor/2\) and \(M/H\sim n/8\). The directed-cycle example already appears in Aldous's paper; the new assertion is the matching **linear-in-\(n\) upper order**, not its necessity or the optimal absolute multiplier.

Aldous 1991 proves \(M=O(H)\) under reversibility and states that for nonreversible chains his approach gives only a cubic factor in the number of states. [Aldous–Fill, Chapter 14.2](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S2.html) presents the reversible comparisons. [Oliveira, *On the coalescence time of reversible random walks*, 2012](https://arxiv.org/abs/1011.3029) and [Oliveira–Peres, *Random walks on graphs: new bounds on hitting, meeting, coalescing and returning*, 2019](https://doi.org/10.1137/1.9781611975505.13) give important reversible/graph results; these are not the nonreversible conjecture. The Nash-type dissipation argument in (3) and the weighted collision second moment use standard tools; the absolute reversibilization comparison and its linear-state cut/flow transfer are what answer the old question. Targeted searches under the exact conjecture citation and under collision, additive reversibilization and nonreversible meeting formulations did not locate this result. No assertion concerning optimal \(K\), simultaneous discrete-time meeting, or Conjecture 2 is made.
