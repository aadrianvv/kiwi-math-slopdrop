# A radial return clock and eventual covering for the planar Wiener sausage

Same package as the [planar-walk origin clock and Erdős–Taylor test](erdos-taylor-planar-disc-cover-origin-clock-integral-test.md). Let \(B\) be standard planar Brownian motion from 0, write \(W_t=\bigcup_{0\le s\le t}B(B_s,1)\) for its open unit-radius sausage, \(T_r=\inf\{t:B(0,r)\subset W_t\}\), and \(R_t=\sup\{r:B(0,r)\subset W_t\}\). Fix \(0<a<b<\infty\), put \(d=\log(b/a)\), and let \(C(t)\) count the completed \(a\to b\to a\) radial cycles by time \(t\), starting the first at the first hit of radius \(a\).

**Theorem.** Almost surely,
\[
 \frac{C(T_r)}{(\log r)^2}\longrightarrow\frac{2}{d},\qquad
 \frac{(\log R_t)^2}{C(t)}\longrightarrow\frac d2.
 \tag{1}
\]
For a deterministic nondecreasing deadline \(f:[3,\infty)\to[2,\infty)\),
\[
 \limsup_{r\to\infty}\frac{\log T_r}{\log f(r)}
   =\begin{cases}
     0,&\displaystyle\int_3^\infty \frac{\log r}{r\log f(r)}\,dr<\infty,\\
     +\infty,&\text{otherwise},
   \end{cases}
 \quad\text{a.s.}
 \tag{2}
\]
Thus (2) gives the exact eventually-cover-all-discs test, including for deadlines given only at integer radii, with the corresponding series. For \(0=t_0<t_1<\cdots<t_k\) and \(x_j>0\), the joint limit at radii \(r_j=\exp(\sqrt{nt_j})\) is
\[
 \lim_{n\to\infty}\Pr\bigl(\log T_{r_j}\le nx_j,\;1\le j\le k\bigr)
 =\exp\!\left(-4\sum_{j=1}^k
              \frac{t_j-t_{j-1}}{\min_{\ell\ge j}x_\ell}\right).
 \tag{3}
\]
The same results hold for any fixed positive sausage radius, for open or closed sausage balls, and for open or closed target discs. All stated cycle limits are for each fixed pair \(a,b\).

**Prior and scope.** [Meyre–Werner, 1994](https://doi.org/10.1080/17442509408833897) bound the constant in the fast-cover limsup; [Hough–Peres, 2007, (2)](https://arxiv.org/pdf/math/0409239#page=1) obtain the exact constant \(1/4\) for \(\limsup(\log R_t)^2/(\log t\log_3t)\). We use their genuine Brownian annular estimate, Lemma 3.3, not a transfer from a lattice path. The pathwise radial clock, eventual-cover integral test, and multi-radius clock law are the contributions here; a targeted search did not locate them in this scope.

## Annular excursions and radial cycles

Set \(\phi_r=(\log r)^2/\log\log r\). For any fixed \(0<\delta<1/4\), choose the small fixed \(A>0\) allowed in [Hough–Peres, Lemma 3.3, printed p. 4663](https://arxiv.org/pdf/math/0409239#page=12), and set \(P_r=2A r(\log r)^3\). Their count \(N_r\) of completed radial crossings from \(2r\) to \(P_r\) before \(T_r\) lies between \((1-4\delta)(2/3)\phi_r\) and \((1+4\delta)(2/3)\phi_r\) outside error \(O_\delta((\log\log r)^2/\log r+r^{-\delta})\). This estimate is precisely for covering the origin-centred radius-\(r\) disc with the unit-radius planar Wiener sausage. The errors are summable on \(r=e^{j^2}\), whose successive logarithms have ratio tending to 1.

The durations and radial paths of the successive \(a\to b\to a\) cycles are i.i.d. by the strong Markov property and rotational invariance: the law of the future radial trajectory from a point at a fixed radius is independent of its angle. No independence of the full two-dimensional angular paths is needed. The first path from 0 to radius \(a\) has no recorded outer hit for large \(r\). Within each cycle, the number of completed annular crossings is zero unless the walk reaches \(P_r\) before returning from \(b\) to \(a\), an event of probability
\[
 p_r=\frac{\log(b/a)}{\log(P_r/a)}
\]
by the logarithmic harmonic function on an annulus. Each such outer hit is followed by a visit to radius \(2r\) before any return to \(a\). At each inward visit to \(2r\), the chance of hitting \(a\) before the next \(P_r\) hit is
\[
 q_r=\frac{\log(P_r/(2r))}{\log(P_r/a)}.
\]
Thus the count in one cycle has the Bernoulli\((p_r)\) times independent geometric\((q_r)\) law on positive successes. A crossing started earlier but ending during this cycle is counted by the same rule, since the current cycle starts at \(a<2r\) and must itself pass \(2r\) before its first \(P_r\) hit. Completed outer-hit counts add exactly over cycles. Inclusion of a crossing ending exactly at \(T_r\) changes \(N_r\) by at most one.

Here \(p_r\sim d/\log r\), \(q_r\sim 3\log\log r/\log r\), so the mean crossing count per cycle is \(p_r/q_r\sim d/(3\log\log r)\). For \(m\asymp(\log r)^2\) cycles, the Chernoff deviation probability at any fixed relative accuracy is at most \(2\exp(-c m p_r)\): if \(Y\) is one cycle's count, \(\log\mathbb E e^{\lambda q_r Y}=\lambda p_r+O(\lambda^2 p_r)\) for small fixed \(\lambda\) of either sign, since the rescaled geometric variable has uniform exponential second moments. Given \(\epsilon>0\), compare the counts after \(\lfloor(2/d-\epsilon)(\log r)^2\rfloor\) and \(\lfloor(2/d+\epsilon)(\log r)^2\rfloor\) cycles to \(N_r\), taking \(\delta\) sufficiently small for strict gaps. The two count inequalities imply the corresponding chronological cover-time sandwich. This step uses no independence between \(N_r\) and the radial cycles. Summability, a countable \(\epsilon\downarrow0\), and monotonic interpolation give the first limit in (1). Inverting on completed cycle times and squeezing an arbitrary time between consecutive completed cycle times give the second limit.

## The duration tail and deadline

The inbound time \(V^{\rm in}\) from \(b\) to \(a\) has
\[
 \Pr(V^{\rm in}>u)\sim \frac{2d}{\log u}.
\]
In fact the probability to hit \(R>a\vee b\) before \(a\) is exactly \(d/\log(R/a)\). For an upper bound take \(R=\sqrt u/\log u\), splitting according to this hit and the event that neither boundary has been hit by \(u\). The latter probability is at most \(O(R^2/u)=O((\log u)^{-2})\) by the mean exit time from the disc. For a lower bound take \(R=\sqrt u\log u\) and subtract the probability of hitting \(R\) by \(u\), at most \(O(e^{-c(\log u)^2})\) by the Gaussian maximal bound. The outgoing \(a\to b\) time has finite mean by the disc exit-time formula. Using the inbound time as a lower bound and splitting at \(u/2\) for the upper bound therefore gives \(\Pr(\log V>x)\sim 2d/x\) for the full cycle duration \(V\).

The deduction of (2) from the completed-cycle sandwich is the same elementary independent-duration argument as in §3 of the lattice manuscript: for \(m_\alpha(r)=\lfloor\alpha(\log r)^2\rfloor\) use inverse radius \(e^{\sqrt{i/\alpha}}\), or its upper integer rounding for integer deadlines. Convergence of the series of duration-tail probabilities follows exactly under the stated integral by monotone integral comparison; in that case bound every sufficiently late log-duration by an arbitrarily small multiple of the corresponding log-deadline, and sum the durations. Divergence gives an arbitrarily large individual log-duration on infinitely many appropriate cycles, by independence. The fixed initial time to radius \(a\) has no effect on either direction. For (3), the log sum of the durations differs from their maximum log-duration by at most \(\log m\) (and the fixed initial time changes the limit by zero); use independent maxima on successive deterministic index ranges in the clock sandwich. The tail coefficient \(2d\) times the clock coefficient \(2/d\) is 4.

Finally, Brownian scaling gives the same clock identity for any fixed open sausage radius \(s>0\): it replaces \((a,b,r,t)\) by \((a/s,b/s,r/s,t/s^2)\), leaving \(d\) and the leading logarithmic scale unchanged. A closed radius-\(s\) sausage is squeezed between open radii \(s\) and \(s+\varepsilon\), and a closed target disc between open discs of radii \(r\) and \(r+\varepsilon\), so their clock constants agree. This handles the contact convention before applying the same deadline and joint clock arguments.
