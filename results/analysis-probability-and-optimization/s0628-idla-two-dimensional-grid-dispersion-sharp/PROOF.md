# Sharp IDLA dispersion order on the square grid

Research proof, 18 December 2026. Not externally refereed. This is the grid companion to [the torus proof](idla-two-dimensional-torus-dispersion-sharp.md), completing the other graph in the same question, not a separate tally.

**Theorem.** For the \(L\)-by-\(L\) square grid with its nearest-neighbor edges and ordinary simple random walk, put \(N=L^2\). The sequential and parallel IDLA *worst-origin* dispersion times are both \(\Theta(N(\log N)^2)\) in expectation. Both have that order with probability tending to one from a corner origin. The upper bounds hold uniformly over origins; no matching lower bound for every origin is claimed.

The model, worst-origin convention, and target are those of [Rivera–Stauffer–Sauerwald–Sylvester, arXiv:1808.09219v2, §§2 and 7, Open Problem 1](https://arxiv.org/pdf/1808.09219#page=34). Their Theorem 3.1/Corollary 3.2 bound both dispersion times above by \(O(t_{\rm hit}\log N)\) in probability and expectation; their Theorem 4.1 gives stochastic domination from sequential to parallel from the same origin. We adapt the torus lower bound to the changing vertex degrees; there is no artificial boundary self-loop in the discrete-time model.

## 1. Degree-normalized completed odometer

Use the grid's positive edge Laplacian \(\mathscr L=\operatorname{diag}(d_x)(I-P)\), where \(P\) is ordinary simple random walk and \(d_x\) is the degree, lying between 2 and 4. The heat semigroup of \(-\mathscr L\) is the product of two continuous-time reflecting path walks, rate one on each edge. Its stationary measure is uniform. Let \(G\) be the Green kernel of \(\mathscr L\) with mean zero.

For a path of length \(L\) in vertices labeled \(0,\ldots,L-1\), an orthonormal eigenbasis is the constant \(L^{-1/2}\) and
\[
 (2/L)^{1/2}\cos(\pi k(j+1/2)/L),\qquad
 \lambda_k=2(1-\cos(\pi k/L)),\quad k=1,\ldots,L-1.
\]
This follows by extending the cosine by reflection across the two half-integer endpoints and applying the ordinary second difference. Tensoring yields
\(\max|G(x,z)|\le (4/N)\sum_{(i,j)\ne(0,0)}(\lambda_i+\lambda_j)^{-1}
=O(\log N)\), since \(\lambda_k\ge4k^2/L^2\). The energy identity \(\sum_{\{x,y\}}(G(x,z)-G(y,z))^2=G(z,z)\) is unchanged. Thus \(R_{\rm eff}(x,y)=O(\log N)\) uniformly, giving \(t_{\rm hit}=O(N\log N)\) by the commute identity. This also justifies the uniform upper bound noted above.

Start particles at \((0,0)\), and let \(U(x)\) be the total number of departures at full occupation. As in the torus argument, for each particle pick any currently unoccupied vertex \(y\) before it starts. Its visits to \(x\) before settling are dominated by visits before hitting \(y\); once it first hits \(x\ne y\), their tail is geometric with mean \(d_x R_{\rm eff}(x,y)=O(\log N)\). Conditional tails and the union bound give the uniform per-particle per-vertex departure cap \(C\log^2 N\) with probability \(1-o(1)\). In particular \(\max_x U(x)\le C N\log^2 N\) there.

In the sequence of actual jumps form the martingale \(M(z)\) with difference \(G(x_{\rm next},z)-PG(x_{\rm current},z)\) for every \(z\). Its increments are \(O(\log N)\) and its bracket on the cap is bounded by \(C\max_x U(x)\,G(z,z)=O(N\log^3 N)\), using \(1/d_x\le 1/2\) and the energy identity. The same stopped Freedman bound and union over \(z\) give \(\max_z |M(z)|=O(\sqrt N\log^3 N)\) with high probability. Now write
\[
 V(x)=U(x)/d_x,\qquad \overline V=N^{-1}\sum_x V(x).
\]
With one endpoint per site at completion, telescoping the Green differences and using
\((P-I)G(x,z)=-(\delta_z(x)-1/N)/d_x\) gives
\[
           V(z)=\overline V+N G((0,0),z)+M(z).
\]
Since the last occupied vertex has made no departures, \(\min V=0\). It follows that
\[
 V(z)\ge N\big(G((0,0),z)-\min_xG((0,0),x)\big)-2\max_x |M(x)|.            \tag{1}
\]
Using the unweighted \(U\) instead of \(V\) in this identity would not be valid at a reflecting boundary.

## 2. Opposite-corner localization

The one-dimensional reflecting heat kernel \(p_t(0,j)\) is decreasing in \(j\): as in the torus argument its first differences obey a finite tridiagonal system with nonnegative off-diagonals, as follows by subtracting the heat equations and reflecting across the endpoint half-integers. They start nonnegative. For \(a=L-1\), uniform over \(0\le j<L\) and \(t\in[A L^2,(A+1)L^2]\) with \(A\) an absolute sufficiently large constant,
\[
 p_t(0,a)\ge c/L,\qquad
 p_t(0,j)-p_t(0,a)\ge \frac cL\,\frac{(a-j)^2}{L^2}.                       \tag{2}
\]
Indeed the expansion is
\[
 L^{-1}+(2/L)\sum_{k=1}^{L-1}
   e^{-t\lambda_k}\cos(\pi k/(2L))\cos(\pi k(j+1/2)/L).
\]
The \(k=1\) cosine difference is at least \(c((a-j)/L)^2\) by the cosine difference identity, and its prefactor \(\cos(\pi/(2L))\) is bounded below. Each \(k\)-th cosine difference is at most \(k^2\) times the first in absolute value, by the Chebyshev derivative estimate. The gap \(\lambda_k-\lambda_1\ge (4-\pi^2/4)k^2/L^2>0\) for \(k\ge2\) makes the higher sum less than half the first term when \(A\) is large; it also makes the constant dominate all nonconstant terms in the first estimate of (2). Product heat kernels, monotonicity for all other times, and the Green time integral now yield
\[
 N(G((0,0),x)-\min G((0,0),\cdot))
 \ge c\big((a-x_1)^2+(a-x_2)^2\big).
\]
Its proof is to integrate the product kernel difference over the \(L^2\)-length window in (2), while dropping other nonnegative contributions; the minimum is at the opposite corner \((a,a)\).

Choose \(K=\lfloor N^{1/3}\rfloor\). Every site still empty after \(N-K\) particles has had zero departures and, under the completed cap, has final \(U(x)\le C K\log^2 N\). Equation (1) then places them all in the fixed opposite-corner box \(\{x:\max_i(a-x_i)\le R_N\}\), \(R_N=\lceil C N^{1/4}(\log N)^2\rceil\), with probability \(1-o(1)\). As for the torus, this localization event itself belongs to the past of the final \(K\) preassigned independent paths even though its probability was proved using completed odometer data. Each of those paths must hit this box before it can settle.

## 3. Independent hitting lower bound and the original step clock

In the variable-speed product walk, the two distances to the opposite endpoint \(a\) are independent birth–death coordinates. They admit monotone couplings by letting ordered pairs run until meeting and then share the path (unit jumps and no simultaneous jumps). The corner origin maximizes both distances and the box is a lower set. Thus its probability of surviving to time \(t\) before hitting the box is at least the probability from uniform stationarity of this *variable-speed* walk. For this latter law the torus killed-semigroup Jensen argument applies directly: take the logarithmic test function in the maximal coordinate distance to \((a,a)\), zero inside \(R_N\), one beyond \(L/4\), and logarithmically interpolated. It has squared norm at least a positive constant, and energy \(O(1/[N\log(L/R_N)])\) because each shell has \(O(r)\) edges. The result is a tail lower bound \(c e^{-C t/(N\log N)}\) from the corner.

The discrete walk directions agree with those of the variable-speed chain at every jump. Given these directions, its continuous holding times can be written \(E_i/d_{x_i}\) for independent rate-one exponentials \(E_i\). Since \(d_x\ge2\), a continuous box hitting time larger than \(t\) achieved within at most \(\lfloor t\rfloor\) jumps requires \(\sum_{i\le\lfloor t\rfloor}E_i>2t\), of probability \(e^{-\Omega(t)}\). (Use the preassigned infinite clock sequence even if it stops earlier.) Therefore the ordinary step-count hitting tail at \(\lfloor t\rfloor\) is bounded below by \(c e^{-C t/(N\log N)}-e^{-\Omega(t)}\). At \(t=\kappa N\log N\log K\) with small absolute \(\kappa>0\), this is at least \(c'K^{-1/2}\). The \(K\) future walks are independent of the past localization event, so their longest time exceeds \(t\) with probability \(1-o(1)\). Theorem 4.1 and the known uniform upper bound now give the theorem. This proves the sharp order in the authors' grid problem, without a precise grid coefficient or a lower bound from all interior origins.
