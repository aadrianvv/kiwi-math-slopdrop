# Sharp sequential and parallel IDLA dispersion time on the two-dimensional torus

Research proof, 18 December 2026. Not externally refereed.

**Exact question.** [Rivera, Stauffer, Sauerwald and Sylvester, *The dispersion time of random walks on finite graphs*, arXiv:1808.09219v2, §7 Open Problem 1](https://arxiv.org/pdf/1808.09219#page=34) ask for the two-dimensional grid/torus dispersion order. They give bounds from \(N\log N\) to \(N(\log N)^2\) and suggest the latter. This note answers the **torus** clause. It does not state a sharp constant.

**Theorem.** Let \(G=(\mathbb Z/L\mathbb Z)^2\), \(N=L^2\), and start all \(N\) particles from any one vertex. In sequential internal DLA, each particle runs independent simple random walk and stops at its first unoccupied vertex before the next particle starts. In the authors' parallel internal DLA all active walks run together, with one settling at each newly occupied vertex. Dispersion is the largest number of steps made by any individual particle. Both dispersion times are
\[
                         \Theta\!\big(N(\log N)^2\big)
\]
in expectation and bounded above and below by fixed positive multiples of this quantity with probability \(1-o(1)\). By the authors' Theorem 4.1, the parallel time stochastically dominates the sequential time from the same origin. Their Theorem 3.1/Corollary 3.2 supply both upper bounds in terms of \(t_{\rm hit}\log N\). Since \(t_{\rm hit}=O(N\log N)\) here by the Green/resistance estimate below and the commute identity, only the sequential lower bound needs proof.

## 1. A uniform estimate for the completed odometer

Translate the common origin to \(0\). Let \(P\) be the simple random walk transition matrix, let \(\mathscr L=4(I-P)\) be the positive graph Laplacian, and let \(G(x,z)\) denote its mean-zero Green kernel: \(\mathscr L G(\cdot,z)=\delta_z-1/N\), \(\sum_x G(x,z)=0\). The Fourier eigenvalues on the torus are \(\lambda_i+\lambda_j\), with \(\lambda_i=2(1-\cos(2\pi i/L))\). Hence
\[
 \max_{x,z}|G(x,z)|\le \frac1N\sum_{(i,j)\ne(0,0)}
             (\lambda_i+\lambda_j)^{-1}\le C\log N,\qquad
 \sum_{\{x,y\}}(G(x,z)-G(y,z))^2=G(z,z).                                  \tag{1}
\]
Here the sum of reciprocals reduces to the usual two-dimensional harmonic sum by \(\lambda_i\ge c\min(i,L-i)^2/L^2\); the identity is summation by parts. In particular the unit-edge effective resistance \(R(x,y)=G(x,x)+G(y,y)-2G(x,y)\) is \(O(\log N)\).

Preassign an infinite independent simple random walk from \(0\) to each particle. Conditional on the past of the sequential process before a particle is started, fix any one then-unoccupied target \(y\). The particle stops no later than its walk's first visit to \(y\). For \(x\ne y\), the number of departures from \(x\) along this entire preassigned walk up to \(T_y\) has a geometric upper tail with mean parameter \(\mathbb E_x[\#\text{ visits to }x\text{ before }T_y]=4R(x,y)\le C\log N\): after the first visit to \(x\), each excursion from \(x\) succeeds in hitting \(y\) before returning with the same probability, by the Markov property. The mean identity follows by solving the killed Poisson equation, or equivalently by the unit-current potential from \(x\) to \(y\). At \(x=y\) there are no departures before \(T_y\). A union bound, using the conditional geometric tails before each particle, therefore gives an event of probability \(1-o(1)\) on which **each of the \(N\) particles makes at most \(C(\log N)^2\) departures from any one vertex**. In particular the full odometer \(U(x)\), the cumulative number of departures at \(x\) after all particles have stopped, satisfies \(\|U\|_\infty\le C N(\log N)^2\).

For fixed \(z\), over the concatenated sequence of actual walk steps let \(M(z)\) be the terminal sum of martingale differences \(G(x_{\rm next},z)-PG(x_{\rm current},z)\). Starting the next particle again at \(0\) is not a walk step. Increments are bounded by \(C\log N\), and on the departure-cap event the terminal predictable quadratic variation is at most
\[
 \sum_x U(x)\sum_y P(x,y)(G(y,z)-G(x,z))^2
               \le C\|U\|_\infty\,G(z,z)\le C N(\log N)^3 .
\]
The displayed inequality uses the defining variance's upper bound by the second moment around \(G(x,z)\), then (1). Freedman's bounded-increment martingale inequality, in its maximum form up to a variance threshold, gives
\[
              \max_z |M(z)|\le C\sqrt N(\log N)^3                         \tag{2}
\]
with probability \(1-o(1)\). Formally one may pad with zero increments after completion, apply the stopped maximal inequality on each deterministic finite index horizon and let the horizon increase. On the cap event the variance threshold applies throughout; the remaining failure probability after a union over \(N\) sites is at most \(2N\exp[-c(\log N)^3]\).

All endpoints of the \(N\) completed particles are the \(N\) distinct vertices. Telescoping each walk (without teleportation steps) gives
\[
  -N G(0,z)=M(z)-\tfrac14(U(z)-\overline U),\qquad
       \frac{U(z)}4=\frac{\overline U}4+N G(0,z)+M(z),                     \tag{3}
\]
where \(\overline U=N^{-1}\sum_x U(x)\). The last vertex to be filled has had no departures, so \(\min U=0\). Consequently
\[
    \frac{U(z)}4 \ge N\big(G(0,z)-\min_x G(0,x)\big)-2\max_x|M(x)|.          \tag{4}
\]

## 2. Discrete Green minimum and a uniform quadratic gap

On the cycle let \(A=\{\lfloor L/2\rfloor,\lceil L/2\rceil\}\) (one vertex if \(L\) is even), and set \(\delta(j)=d_{\mathbb Z/L\mathbb Z}(j,A)\). Let \(p_t(j)\) be the continuous-time cycle heat kernel from zero with rate one to each neighbor. Its values are nonincreasing in \(d(j,0)\). Indeed by reflection they depend only on the radial distance \(r\in[0,\lfloor L/2\rfloor]\); the successive differences \(p_t(r)-p_t(r+1)\) start nonnegative and satisfy a tridiagonal differential system with nonnegative off-diagonal coefficients. In the interior it is the second difference system; at either endpoint only the diagonal term changes because the two reflected neighbors coincide or one is in the final radial class. This is a positive finite system. In particular the torus product heat kernel at \((a_1,a_2)\in A^2\) is its minimum at every time.

There is an absolute \(c_*>0\) and some absolute \(A_0<\infty\) such that, uniformly in \(j\) and \(A_0 L^2\le t\le(A_0+1)L^2\),
\[
 p_t(a)\ge c_*/L,\qquad
 p_t(j)-p_t(a)\ge \frac{c_*}{L}\frac{\delta(j)^2}{L^2},\qquad a\in A.        \tag{5}
\]
For the second inequality expand in Fourier cosines. The first cosine difference \(\cos(2\pi j/L)-\cos(2\pi a/L)\) is at least \(c(\delta(j)/L)^2\), for both parities, by the cosine difference identity relative to the antipodal angle. The absolute \(k\)-th cosine difference is at most \(k^2\) times the first difference, by the derivative bound of the Chebyshev polynomial \(T_k\) on \([-1,1]\). For \(2\le k\le L/2\), \(\lambda_k-\lambda_1\ge c k^2/L^2\), using \(\lambda_k\ge16 k^2/L^2\) and \(\lambda_1\le 4\pi^2/L^2\). Thus at the indicated times, choosing \(A_0\) large enough makes the weighted sum of all higher differences at most half of the first Fourier term. The first Fourier multiplier is bounded below by a positive constant for \(t\le(A_0+1)L^2\). The first claim similarly follows by bounding the sum of all nonconstant modes below half the constant \(1/L\). The parity case \(k=L/2\) has at most the usual multiplicity two and causes no difficulty.

The Green representation for the variable-speed walk with each edge rate one is
\[
 G(0,(x_1,x_2))=\int_0^\infty\big(p_t(x_1)p_t(x_2)-1/N\big)\,dt .
\]
Subtract the value at an antipode in \(A^2\); the integrand difference is nonnegative at all times by monotonicity. On the time window of (5) use the product difference and \(p_t\ge c_*/L\). Integrating over its length \(L^2=N\) gives
\[
 N\big(G(0,(x_1,x_2))-\min G(0,\cdot)\big)
                   \ge c\big(\delta(x_1)^2+\delta(x_2)^2\big).            \tag{6}
\]

## 3. Localization of the last holes uses only a past event

Set \(K=\lfloor N^{1/3}\rfloor\). Any empty vertex after \(N-K\) particles has had zero departures so far; on the per-particle cap event its *final* odometer therefore satisfies \(U(x)\le C K(\log N)^2\). By (2), (4), and (6), all such sites are in the deterministic antipodal box
\[
 B=\{x:\max(\delta(x_1),\delta(x_2))\le R_N\},\qquad
 R_N=\left\lceil C_8 N^{1/4}(\log N)^2\right\rceil
\]
with probability \(1-o(1)\), choosing \(C_8\) sufficiently large. This box has \(R_N<L/8\) for large \(N\). Although the proof employed the *completed* odometer, the event \(\mathcal E=\{\text{all holes after }N-K\text{ are in }B\}\) is measurable before the final \(K\) walks start. Hence it is independent of their preassigned infinite trajectories. Once it occurs, all subsequent holes are also in \(B\), so the length of each of those \(K\) walks before settling is at least its own first hitting time of \(B\) from \(0\).

## 4. A lower tail for hitting the antipodal box and the maximum

Use the continuous-time walk of per-edge rate one temporarily. Each coordinate distance to \(A\) is a continuous-time birth–death chain (including when \(A\) is an adjacent pair by reflection). Two such radial chains can be coupled monotonically: run them until meeting, then use the same chain, since single-coordinate nearest-neighbor jumps cannot cross in continuous time. The two coordinate chains are independent, and \(0\) has maximal distance to \(A\) in each. The box \(B\) is a lower set in these two distances. Therefore \(\mathbb P_0(T_B>t)\ge\mathbb P_\pi(T_B>t)\) for the uniform law \(\pi\) on the torus.

For a test \(0\le f\le1\) vanishing on \(B\), positivity of the killed semigroup and Jensen's inequality for its self-adjoint spectral measure give
\[
  \mathbb P_\pi(T_B>t)\ge \langle f,e^{-t\mathscr L_B}f\rangle_\pi
     \ge \|f\|_{2,\pi}^2
               \exp[-t\langle f,\mathscr L_B f\rangle_\pi/\|f\|_{2,\pi}^2].
\]
Here \(\mathscr L_B\) is the Dirichlet restriction with zero extension through \(B\). Let \(r(x)=\max(\delta(x_1),\delta(x_2))\). Take \(f=0\) on \(r\le R_N\), \(f=1\) on \(r\ge L/4\), and logarithmic interpolation \(f(x)=\log(r(x)/R_N)/\log(L/(4R_N))\) between these values. Then \(\|f\|_{2,\pi}^2\ge c\), and its energy is \(O(1/[N\log(L/R_N)])\): edge increments at radius \(r\) are \(O(1/[r\log(L/R_N)])\), each radius has \(O(r)\) edges (including the two end shells), and the graph form in stationary probability normalization is \(N^{-1}\sum_{\{x,y\}}(f(x)-f(y))^2\). We obtain
\[
                    \mathbb P_0(T_B>t)\ge c_9 e^{-C_9 t/(N\log N)}.        \tag{7}
\]
To return to step time, give each preassigned walk independent rate-four Poisson jump clocks. If its continuous-time \(T_B\) exceeds \(t\) but its step count to \(B\) is at most \(2t\), the number of jumps by \(t\) is at most \(2t\); that has probability \(\le e^{-c t}\). Thus the discrete tail at \(2t\) is at least the right side of (7) minus \(e^{-ct}\).

Take \(t=a N\log N\log K\) for a sufficiently small fixed \(a>0\), so the discrete tail in the last line is at least \(c K^{-1/2}\). The maximum of the \(K\) independent first hitting times of \(B\) exceeds \(2t\) with probability at least \(1-\exp(-c\sqrt K)\). These paths are independent of the past event \(\mathcal E\), by §3. Hence the sequential dispersion is at least a constant times \(N(\log N)^2\) with high probability, also giving the expectation lower bound. The parallel comparison and the existing upper bounds stated above finish the theorem.

**Prior scope.** The authors' own estimate, conjectured scale, universal hitting upper bound and exact sequential/parallel stochastic order are credited. Standard Green/resistance and martingale tools are used. The useful additional step is the *completed* finite-torus odometer estimate used to localize holes before the final independent walks, not an infinite-lattice IDLA shape theorem. Targeted searches for Open Problem 1 and a two-dimensional dispersion lower bound matching \(N\log^2N\) did not locate an earlier proof; this is not exhaustive priority certification.
