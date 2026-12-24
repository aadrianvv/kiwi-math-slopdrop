# The exact sequential IDLA dispersion constant on the two-dimensional torus

Research proof, 18 December 2026. Not externally refereed. This is a same-package refinement of [the sharp-order torus proof](idla-two-dimensional-torus-dispersion-sharp.md), not a new count of the open problem.

**Theorem.** On the \(L\times L\) square torus with \(N=L^2\) vertices, let \(\mathcal D_N^{\rm seq}\) be the maximum number of steps made by an individual particle when \(N\) independent simple random walks settle sequentially at their first unoccupied vertex, all starting from one common origin. Then
\[
 \frac{\mathcal D_N^{\rm seq}}{N(\log N)^2}
                      \longrightarrow \frac{1}{4\pi}
 \quad\text{in probability and in mean}.                                \tag{1}
\]
Here \(\log\) is natural and simple random walk takes one step per unit of discrete time. The graph is transitive, so the origin may be arbitrary. This does not give the exact constant for parallel dispersion or for the grid. The named target and earlier order bounds are [Rivera–Stauffer–Sauerwald–Sylvester, arXiv:1808.09219v2, §7 Open Problem 1](https://arxiv.org/pdf/1808.09219#page=34).

## 1. Uniform Green asymptotic and a uniform hitting estimate

Write \(G_L(x,y)\) for the mean-zero Green kernel of the unit-edge graph Laplacian \(\mathscr L=4(I-P)\), on the torus, where \(P\) is ordinary (discrete-time) simple random walk. Use a representative \(x\in[-L/2,L/2]^2\) and Euclidean norm. Uniformly in \(x\),
\[
     G_L(0,x)=\frac{1}{2\pi}\log\frac{L}{|x|+1}+O(1).                     \tag{2}
\]
Here are details establishing the normalization and uniform error. Let \(p_t(x)\) be the kernel on \(\mathbb Z^2\) with rate one along each edge, and \(p_t^{(L)}\) its periodicization. Fourier inversion compares \(\lambda(\theta)=2\sum_{i=1}^2(1-\cos\theta_i)\) to \(|\theta|^2\) to give, uniformly in \(x\) for \(t\ge1\),
\[
 p_t(x)=\frac{e^{-|x|^2/(4t)}}{4\pi t}+O(t^{-2}).
\]
Indeed \(\lambda\ge c|\theta|^2\) on the Fourier square and \(|\lambda-|\theta|^2|\le C|\theta|^4\), so the \(L^1\) difference of the Fourier integrands there is \(O(t\int |\theta|^4e^{-ct|\theta|^2}d\theta)=O(t^{-2})\); the extended Gaussian tail contributes exponentially little. We also have
\[
 p_t(x)\le \frac C{1+t}
              \exp\!\left[-c\min\left\{|x|,\frac{|x|^2}{1+t}\right\}\right].
\]
For this, split the heat convolution at \(t/2\); one of its two positions must have norm at least \(|x|/2\). Bound the other heat kernel by \(C/(1+t)\) from Fourier inversion, and use the Chernoff tail for the two coordinate differences of independent Poisson clocks, whose small exponential log-moments are \(O(t\theta^2)\). This proves the stated bound after optimizing \(|\theta|\) in a fixed bounded interval.

For nonzero \(j\in\mathbb Z^2\), \(|x+Lj|\ge cL|j|_\infty\). The preceding bound makes the total nonzero-wrap contribution to \(\int_0^{L^2} p_t^{(L)}(x)\,dt\) uniformly \(O(1)\): for \(t\le L\) the sum is bounded by \(C(1+t)^{-1} e^{-cL}\), and for \(L\le t\le L^2\) by \(C t^{-1}e^{-cL^2/t}\), which integrates to a constant. For \(t\ge L^2\), the finite torus spectrum gives \(\sup_x|p_t^{(L)}(x)-1/N|\le C N^{-1}e^{-ct/L^2}\), using \(\lambda(2\pi j/L)\ge c|j|^2/L^2\) on the centered Fourier labels. Integrating it and the constant subtraction on \([0,L^2]\) shows that \(G_L(0,x)=\int_0^{L^2}p_t(x)\,dt+O(1)\). Write \(r=|x|+1\). The part up to \(r^2\) is \(O(1)\) by the displayed off-diagonal bound (separate \(t\le r\) and then substitute \(r^2/(1+t)\); bounded \(r\) is immediate). On \([r^2,L^2]\) the local expansion can be integrated with bounded error, replacing its exponential by \(1\) at cost \(O(\int_{r^2}^{\infty}r^2 t^{-2}dt)\). This proves (2).

For any set \(A\) of \(m\ge1\) vertices let \(\mu\) be uniform on it and \(G_\mu(x)=\sum_y G_L(x,y)\mu(y)\). If \(T_A\) is the first hit in discrete steps (zero when starting in \(A\)), then outside \(A\) the conditional mean increment of \(G_\mu\) is \(1/(4N)\), by the Green equation. Stopping (bounded \(G_\mu\), finite hitting mean) gives
\[
 \sup_x\mathbb E_x T_A
 \le 4N\left(\max_xG_\mu(x)-\min_xG_\mu(x)\right)
 \le \frac{N}{\pi}\log(N/m)+C N=:M_m.                                    \tag{3}
\]
To see the second inequality, (2) bounds the minimum uniformly below by a constant. For the maximum, at any center \(x\), choose the distances \(r_i\) of the \(m\) target points in increasing order; lattice counting gives \(r_i+1\ge c\sqrt i\). Thus the average of their logarithms \(\log(L/(r_i+1))\) is at most \(\log(L/\sqrt m)+C\) by Stirling's estimate. Combining \(4N\), the factor \(1/(2\pi)\) and \(\log(L/\sqrt m)=\tfrac12\log(N/m)\) proves (3). Increase \(C\) if needed so \(M_m\ge N\) for all \(m\).

## 2. Upper constant, including mean convergence

For any integer hitting time \(T_A\) and \(M\ge\sup_x \mathbb E_x T_A\),
\(\sup_x\mathbb E_x\binom{T_A}{j}\le M^j\) for \(j\ge0\). For the induction, distinguish the least time \(i<T_A\) of the selected \(j\) times in \(\{0,\ldots,T_A-1\}\). Conditional on the history through \(i+1\), the remaining binomial coefficient has mean at most \(M^{j-1}\) by the Markov property (when the hit is precisely at \(i+1\), the residual time is zero). For \(j=1\) use the mean bound directly. Summing over \(i\) proves the induction. Consequently \(\mathbb E_x(1+\theta)^{T_A}\le(1-M\theta)^{-1}\) for \(0\le\theta<1/M\). In particular, for any fixed small \(\epsilon>0\), with the uniform \(M_m\) in (3),
\[
 \sup_x\mathbb P_x(T_A>t)\le
 \epsilon^{-1}\exp[-(1-2\epsilon)t/M_m]
\]
for large \(N\), by choosing \(\theta=(1-\epsilon)/M_m\) and bounding \(\log(1+\theta)\).

At the launch of each sequential walk the unoccupied set is known; there is precisely one particle for each value \(m=N,N-1,\ldots,1\). The last tail bound is uniform in the actual set, so a union bound applies after conditioning on each launch history. For \(t=bN(\log N)^2\) with \(b>1/(4\pi)\), choose \(\epsilon\) so \(B_0=(1-2\epsilon)\pi b>1/4\). Writing \(\alpha_m=\log m/\log N\), the contribution of that value of \(m\) is at most
\[
 \epsilon^{-1}N^{-B_0/(1-\alpha_m+C\pi/\log N)}.
\]
There exists \(\eta>0\) such that, for all large \(N\) and \(0\le\alpha\le1\),
\((\alpha+\eta)(1-\alpha+C\pi/\log N)<B_0\); this follows directly from \(\alpha(1-\alpha)\le1/4\). Each displayed term is thus at most \(\epsilon^{-1}N^{-\eta}/m\), and their sum tends to zero. This proves the upper in probability at every \(b>1/(4\pi)\).

The same tail bound with \(\epsilon=1/4\) and \(\max M_m=O(N\log N)\) gives \( \mathbb P(\mathcal D_N^{\rm seq}/[N(\log N)^2]>u)\le C N e^{-c u\log N}\). Integrating this bound for \(u\) above any sufficiently large fixed cutoff yields a tail expectation tending to zero as \(N\to\infty\). Hence the upper is compatible with convergence in mean once the lower is proved.

## 3. Lower constant from the last \(\lfloor\sqrt N\rfloor\) particles

The completed-odometer argument in the torus order proof applies to \(K=\lfloor\sqrt N\rfloor\), not only \(K=\lfloor N^{1/3}\rfloor\): the per-particle per-vertex cap is \(C(\log N)^2\), the full martingale error is \(O(\sqrt N(\log N)^3)\), and their bound on the full odometer of a vertex still empty with \(K\) particles remaining is \(CK(\log N)^2\). The exact quadratic Green gap from that proof therefore localizes all those holes to the same deterministic antipodal box \(B\) of radius \(R=\lceil C_1 N^{1/4}(\log N)^2\rceil\) with probability \(1-o(1)\). The event of this localization is measurable before those \(K\) walks start, hence independent of their preassigned full trajectories. The step count for each of those walks is at least its own first step hitting time of \(B\).

For continuous time with rate one along each edge (total jump rate four), the product birth–death distance coupling in the order proof gave survival from the origin at least that from uniform stationarity, since \(B\) is a lower box in distances to the antipodal site or pair in each coordinate. As before, for \(0\le f\le1\) vanishing on \(B\) we may lower bound the stationary survival at time \(s\) by
\[
 \langle f,e^{-s\mathscr L_B}f\rangle_\pi
      \ge \|f\|_{2,\pi}^2
          \exp[-s\langle f,\mathscr L_B f\rangle_\pi/\|f\|_{2,\pi}^2],
\quad \pi\equiv1/N .
\]
For the sharp coefficient use a **circular** logarithmic test. Take one antipodal center \(z_0\), write \(r(x)=|x-z_0|\) in the centered fundamental square, \(R'=3R\), \(L_0=L/4\), \(h=\log(L_0/R')\). Set \(f=0\) for \(r\le R'\), \(f=1\) for \(r\ge L_0\), and \(f=\log(r/R')/h\) between; the zero disk covers \(B\) also for odd \(L\). Then \(\|f\|_{2,\pi}^2=1-o(1)\): away from any fixed small macroscopic disk around \(z_0\), \(f=1-O(1/h)\), and the disk area fraction can be made arbitrarily small. Moreover
\[
 \langle f,\mathscr L_B f\rangle_\pi
           =\frac{2\pi+o(1)}{N h},\qquad
           h=\tfrac14\log N+O(\log\log N).                               \tag{4}
\]
For (4), count each edge once in a positive coordinate direction. In the interior annulus the difference is \((x_i-z_{0,i})/(h r^2)+O(1/(h r^2))\) by Taylor expansion of \(\log r\). After squaring and summing the two directions, the leading summand is \(1/(h^2 r^2)\); the aggregate error is \(O(h^{-2}\sum_{r(x)\ge R'}r(x)^{-3})=O(h^{-2}/R')\). The two boundary shells each have \(O(r)\) edges with difference \(O(1/(h r))\) and satisfy the same error bound; the torus seams lie in the constant part. Comparison with unit-square integrals gives \(\sum_{R'<r(x)<L_0}r(x)^{-2}=2\pi\log(L_0/R')+O(1/R')\), since the gradient is \(O(r^{-3})\) and the boundary strips have the same error. Finally the Dirichlet form is \(N^{-1}\) times the edge sum. This proves (4) without an angular or square-test loss.

For the number of discrete steps fix any \(b\in(0,1/(4\pi))\) and set \(t=bN(\log N)^2\). A continuous time \(s=(1+\delta)t/4\) for any fixed small \(\delta>0\) has rate-four jump count with mean \((1+\delta)t\). If the continuous time to \(B\) exceeds \(s\) but the discrete hitting requires at most \(t\) jumps, then the Poisson count at \(s\) is at most \(t\), of probability \(\le e^{-c_\delta t}\). Thus the discrete hitting tail at \(t\) is at least
\[
 (1-o(1))\exp[-(1+o(1))\,2\pi(1+\delta)b\,\log N]-e^{-c_\delta t}.
\]
The arbitrary \(\delta\) can be chosen small enough that the exponent \(2\pi(1+\delta)b\) is strictly less than \(1/2\); equivalently the rate-four conversion loses an arbitrarily small relative amount. One can also take \(\delta\downarrow0\) sufficiently slowly in the Poisson bound for relative \(o(1)\) loss. For some \(\beta<1/2\) this tail is at least \(N^{-\beta}\) for large \(N\). Since \(K=\lfloor\sqrt N\rfloor\), the maximum of the independent final trajectories' hitting times exceeds \(t\) with probability \(1-o(1)\). The past localization event then transfers the conclusion to sequential dispersion. The matching upper and uniform tail integrability of §2 prove (1).

**Priority.** The authors' order prediction, stochastic sequential–parallel comparison, and earlier upper estimates are credited in the order proof. Standard heat and Dirichlet-form estimates are provided here to pin down the constant. A targeted search for the sequential two-dimensional torus constant and this open problem did not locate this asymptotic; this is not exhaustive priority certification.
