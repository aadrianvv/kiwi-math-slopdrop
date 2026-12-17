# Universal two-state dynamics of near-maximal Kemeny walks

Here \(G_n\) are connected simple \(n\)-vertex graphs with \(K(G_n)=(1/54+o(1))n^3\). On each graph use ordinary nearest-neighbor simple random walk, either at unit jump rate in continuous time or in discrete time. Hitting is at time zero when the starting point is in the target. There are disjoint sets \(A_n,B_n\) with stationary probabilities \(1/2+o(1)\) such that, uniformly over \(x\in A_n\), \(y\in B_n\), the laws of \(T_y/n^3\) and \(T_{B_n}/n^3\) from \(x\) converge to \(\mathrm{Exp}(27)\). The same is true with the two sets reversed. Within either set, uniformly over both vertices, the expected hitting time is \(o(n^3)\).

Consequently, from any initial vertex in \(A_n\) or \(B_n\), the label of the most recently visited set at time \(n^3t\) converges in Skorokhod \(J_1\) topology to a symmetric two-state chain, with rate \(27\) in each direction and the corresponding initial state. The hit of an independent stationary target from a stationary start, scaled by \(n^3\), tends to
\(\frac12\delta_0+\frac12\mathrm{Exp}(27)\). The slowest nonconstant mode accounts for \(1-o(1)\) of the Kemeny constant.

This is a dynamics companion to [asymptotic barbell stability](kemeny-aldous-fill-barbell-stability.md); it is for *every* asymptotically maximizing sequence, not just for exact barbells.

## 1. Killed eigenvector

Take \(A=A_n,B=B_n\) to be the actual heavy-neighborhood clusters constructed in the necessity proof of stability. Both are connected with induced diameters \(O(\sqrt n)\). Let \(D=\operatorname{dist}(A,B)=(1/3+o(1))n\), \(M=2|E(G)|=(2/9+o(1))n^2\), and \(\pi\) be stationary. We have \(\pi(A),\pi(B)\to 1/2\), and \(L=D-o(n)\) distinct unit edges on a connecting geodesic are bridges separating \(A\) and \(B\). After removing these bridges, the quotient of the resulting components is the path of length \(L\): it is a tree and each of its \(L\) edges is traversed once in order by the connecting geodesic. In particular there is a function \(g\) equal to \(1\) on \(A\) and \(0\) on \(B\), constant on each component, whose differences across these bridges are all \(1/L\) in absolute value.

Let \(S=\{y\}\) for arbitrary \(y\in B\), or \(S=B\), and let \(\lambda_S\) be the lowest Dirichlet eigenvalue of \(I-P\) on functions zero on \(S\). Its form is
\[
  \mathcal E(f,f)=M^{-1}\sum_{uv\in E(G)}(f(u)-f(v))^2.
\]
There is a nonnegative normalized eigenfunction \(f\), extending it by zero on \(S\): take a Rayleigh-quotient minimizer and replace it by its absolute value, which cannot increase the form. This does not require the nonkilled graph to remain connected. The preceding test gives \(\lambda_S\le [ML\pi(A)]^{-1}=(2+o(1))/(MD)\). The electrical energy inequality, valid for all vertices, is
\[
   |f(u)-f(v)|^2\le M R_{uv}\mathcal E(f,f).
\]
Since some \(y\in B\) has \(f(y)=0\), \(R_{uv}\le n-1\) and \(M\lambda_S=O(1/n)\), it gives a uniform sup bound. As the two induced diameters are \(O(\sqrt n)\), \(f=o(1)\) uniformly on \(B\), and its oscillation on \(A\) tends to zero. The normalization, the uniform bound and \(\pi((A\cup B)^c)=o(1)\) imply \(f=\sqrt2+o(1)\) uniformly on \(A\). Since \(R_{xy}\le D+O(\sqrt n)\) for \(x\in A,y\in B\), the energy inequality with such \(x\) and a killed \(y\) then yields
\[
  \lambda_S\ge (2-o(1))/(MD).
\]
Thus \(n^3\lambda_S\to27\) and \(\|f-\sqrt2\,\mathbf 1_A\|_{L^2(\pi)}\to0\) uniformly in the target.

## 2. From conditional stationarity to arbitrary starts

The initial density \(\mathbf1_A/\pi(A)=\sqrt2 f+o_{L^2(\pi)}(1)\), and \(\langle f,\mathbf1\rangle_\pi=1/\sqrt2+o(1)\). The killed semigroup is an \(L^2(\pi)\) contraction. In continuous time it acts by \(e^{-t\lambda_S}\) on \(f\), while the discrete killed transition is a self-adjoint compression of \(P\), of norm at most one, and its \(k\)-th power acts on \(f\) by \((1-\lambda_S)^k\). Pairing the evolution of the density with \(\mathbf1\) proves
\[
  \mathbb P_{\pi(\cdot\mid A)}(T_S>n^3 t)\ \longrightarrow\ e^{-27t}
\]
uniformly in the target, at every fixed \(t\ge0\), using integer parts in discrete time. The \(L^2\) error of the spectral reduction is uniform over all unscaled times; no estimate on the higher killed modes is needed.

For \(u,v\in A\), the commute identity gives \(\mathbb E_u T_v\le M\,\operatorname{diam}(G[A])=O(n^{5/2})\); the same is true in \(B\). For any \(s,t\ge0\) (integers in discrete time), the strong Markov property gives
\[
 \mathbb P_u(T_S>t+s)\le \mathbb P_v(T_S>t)+\mathbb P_u(T_v>s).
\]
Indeed on \(\{T_v\le s,\,T_S>t+s\}\) the walk is not killed by \(T_v\) and needs to survive for at least another \(t\). Apply this in both directions and average over \(v\) with the conditional stationary law. With \(s=\lceil n^{11/4}\rceil=o(n^3)\), the Markov term tends to zero uniformly. This proves the claimed convergence uniformly in \(u\in A\) at every positive scaled time, and at zero since the target is disjoint. Uniform convergence in the scaled time variable now follows from monotonicity and continuity of the exponential distribution (use a finite grid on a large compact interval and control the remaining tail by its value at the last grid point). The expected within-set claim was already obtained by commute. At fixed target vertex, a uniform geometric tail in scaled time follows as well from the general bound \(\mathbb E_u T_y\le M(n-1)\) and the strong Markov property at consecutive times \(2M(n-1)\); the same bound applies to \(T_B\) by choosing any \(y\in B\).

The two-state assertion follows by taking successive hitting times of the opposite cluster. The strong Markov property and the uniform limit, conditional on any entrance vertex, give joint convergence of each fixed number of successive scaled holding times to independent exponentials of rate \(27\). On any compact time interval, the probability of at least \(k\) jumps has limsup at most the probability that the sum of \(k\) such exponentials lies in that interval, tending to zero as \(k\to\infty\). For at most a fixed number of jumps, convergence of every jump time implies \(J_1\) convergence via a piecewise-linear time change matching the ordered jumps, almost surely distinct and not at the deterministic endpoints in the limit. The tight count removes the truncation. This assertion refers to the last-visit label and does not identify the exact position during crossing excursions.

For an independent stationary initial vertex and target, the probability of opposite clusters tends to \(1/2\) and that of the same cluster also to \(1/2\); the probability of either lying outside tends to zero. The law of their hitting time follows from the uniform bounds above.

## 3. One isolated slow mode

Let \(0=\lambda_1<\lambda_2\le\cdots\le\lambda_n\) be the eigenvalues of \(I-P\). The bridge test \(g\) above has stationary variance at least \(\pi(A)\pi(B)\), so the variational principle gives
\[
    1/\lambda_2\ge ML\,\pi(A)\pi(B)=(1/54-o(1))n^3.
\]
The exact spectral expression \(K(G)=\sum_{j=2}^n1/\lambda_j\) bounds \(1/\lambda_2\) from above, giving \(n^3\lambda_2\to54\) and \(\sum_{j=3}^n1/\lambda_j=o(n^3)\).

**Prior boundary.** [Aldous–Fill, *Reversible Markov Chains and Random Walks on Graphs*, §5.2](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch5.S2.html) calculate the leading times on the exact barbell; the worst-case relaxation time was resolved by [Aksoy, Chung, Tobin and Tait (2018), Theorem 4](https://sinanaksoy.com/publication/aksoy-2018/aksoy-2018.pdf#page=4). The new statement here is the uniform law and dynamical characterization of *all* near-maximizers of Kemeny's constant, as a consequence of the new structural stability.
