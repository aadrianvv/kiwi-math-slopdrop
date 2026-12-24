# Full coverage at the sharp degree-uniform clock

This is a companion to [the counterexample and Brownian vacant-component process](PROOF.md) for Benjamini's ICM 2010 Conjecture 4.1. It concerns the harder stopping time when **every** vertex has been visited. It does not address the separate lower-tail conjecture about exponentially small probabilities of very early full coverage.

**Theorem.** Let \(G\) be a connected, simple, vertex-transitive \(n\)-vertex graph with \(n\ge2\), of degree \(d\), with unit edge resistances and resistance diameter \(R_*\). For discrete simple random walk, with \(\tau_{\rm cov}\) its cover time, an absolute \(C\) satisfies
\[
 \max_x\mathbb E_x\tau_{\rm cov}\le
 C\left[n\log n+n^{3/2}\sqrt{R_*}\right].
 \tag{1}
\]
We also obtain the degree-sensitive alternative
\[
 \max_x\mathbb E_x\tau_{\rm cov}\le C\left[n\log n+n^2/d\right].
 \tag{2}
\]
Thus on the original uniformly bounded resistance class, complete coverage has \(O(n^{3/2})\) expected time uniformly; the \(n^{3/2}\) order is attained on \(C_m\square K_m\), \(n=m^2\). More generally \(C_m\square K_q\) attains the resistance-dependent term, up to constants, with \(n=mq\) and \(R_*\asymp m/q\); the complete graph shows the separate \(n\log n\) term cannot be dropped. These are expectation bounds and matching orders in explicit families, not a universal limiting law. The main manuscript's continuous-curve limit is for the vacant fraction, not the first time the last unvisited point disappears.

## 1. The whole quantile curve of resistance from a point

Write \(\mathcal L=dI-A\) for the combinatorial Laplacian, \(M=\mathcal L^+\) for its Euclidean Moore–Penrose inverse. By transitivity \(M_{yy}\) is constant. For a fixed \(x\) take the function
\[
 v(y)=R_{\rm eff}(x,y)=2(M_{xx}-M_{xy}),\qquad
  \mathcal L v=2(n^{-1}\mathbf1-\mathbf1_{\{x\}}).
 \tag{3}
\]
In this convention current is sent from the other vertices toward \(x\). Across each nontrivial threshold cut of \(v\), the currents all have the same sign, and their absolute sum is at most two by (3). Let \(v_1\le\cdots\le v_n\) be the ordered values, with \(v_1=0\). For \(j-i\le\lfloor d/2\rfloor\) we claim \(v_j-v_i\le24/d\), by the voltage-rank estimate in [the earlier log-free edge-connectivity bound](../s0384-aldous-fill-sharp-isoperimetric-commute/sauerwald-zanetti-edge-connectivity-log-free-commute.md) with threshold current bounded by two rather than one. To replay the estimate, set \(\Delta=v_j-v_i>0\). Each middle-half vertex lies strictly between the end ranks, and has at least \(d/2\) neighbors outside them. The currents of these edges have magnitude at least \(\Delta/4\), and cross one of the two thresholds just outside the middle half, with total current at most four. Hence there are at most \(32/(d\Delta)\) middle vertices. At the midpoint cut there are at most \(8/\Delta\) edges of drop at least \(\Delta/4\); all other crossing edges have both endpoints among the middle vertices and number at most \(16/\Delta\) by the degree bound. The midpoint cut has at least \(d\) edges since a connected simple transitive \(d\)-regular graph has edge connectivity \(d\) (the minimum-cut orbit proof is in the main manuscript, §3). This proves the claim, including ties by assigning the midpoint to one side.

Summing such rank increments, rather than just bounding the two ends, gives
\[
 v_i\le C_0(1/d+i/d^2)\qquad(1\le i\le n).
 \tag{4}
\]
In particular \(R_*\le C_1n/d^2\) and, for some absolute \(c_2,C_2>0\),
\[
 |\{y:R_{\rm eff}(x,y)\le r\}|\ \ge\ c_2\min(n,d^2r),
     \qquad r\ge C_2/d .
 \tag{5}
\]
For example take the integer part of the smaller of \(n\) and \(d^2r/(4C_0)\) in (4), increasing \(C_2\) if needed. This bound holds at every center. The connected degree-one case has \(n=2\) and satisfies (1)–(2) directly.

## 2. Chaining and complete coverage

Use the Gaussian free field pinned at one vertex with canonical metric \(\delta(x,y)=\sqrt{R_{\rm eff}(x,y)}\). Let \(N(\epsilon)\) be its covering number by balls of radius \(\epsilon\) in this metric. A maximal \(\epsilon\)-separated set is an \(\epsilon\)-net; its balls of radius \(\epsilon/3\) are disjoint. Applying (5) with \(r=\epsilon^2/9\) shows that for \(\epsilon\ge C_3/\sqrt d\),
\[
 N(\epsilon)\le C_4\max\{1,n/(d^2\epsilon^2)\}.
\]
Always \(N\le n\), and the diameter in this metric is \(D=\sqrt{R_*}\le C_5\sqrt n/d\). Dudley's entropy integral for the expected field maximum therefore gives a contribution at most \(C\sqrt{(\log n)/d}\) from \(\epsilon\le C_3/\sqrt d\). For the remaining scales in the integral up to \(D\) use
\[
 \sqrt{\log(2N(\epsilon))}\le
 C (n/(d^2\epsilon^2))^{1/4};
\]
indeed the ratio inside the power is bounded below by an absolute positive constant on this interval, and logarithm is bounded by a square root. Integration bounds the remaining contribution by \(C n^{1/4}d^{-1/2}R_*^{1/4}\). By [Ding–Lee–Peres, Theorem 1.1](https://arxiv.org/pdf/1004.4371#page=2), expected cover time is at most a universal constant times \(|E|=nd/2\) times the square of the expected field maximum. This gives (1), with (2) following from \(R_*\le C_1n/d^2\).

If an upper-tail version is wanted, apply Markov's inequality in successive blocks of twice the upper bound in (1) (rounded up), with the strong Markov property. A fresh walk from the current vertex can only take longer to cover than one retaining the previously seen vertices. Thus the normalized cover time has a uniform exponential upper tail; this is a late-coverage bound, not one for early-coverage probabilities.

## 3. Matching orders and relation to previous results

On \(C_m\square K_q\), \(m,q\ge3\), shorting every clique gives a cycle with \(q\) unit resistors in parallel for each link, so antipodal resistance is at least \(\lfloor m/2\rfloor\lceil m/2\rceil/(mq)\). Conversely the spreading/collection currents cost at most \(2/q\), and parallel transport along a shortest arc costs at most \(m/(2q)\). Thus \(R_*\asymp m/q\). Every complete cover must hit the opposite cycle position, which takes \(\lfloor m/2\rfloor\lceil m/2\rceil\) cycle jumps in mean by the one-dimensional gambler's ruin formula. The independent geometric waits between these jumps have mean \((q+1)/2\). Therefore \(\mathbb E\tau_{\rm cov}\gtrsim qm^2\asymp n^{3/2}\sqrt{R_*}\). The \(n\log n\) obstruction of the complete graph is the classical coupon collector with \(R_*=2/n\).

The quantitative input of the proof is the resistance **ball-volume** estimate (5), obtained by switching the earlier two-terminal rank argument to the point-to-uniform potential (3), not a new cover-time/field comparison. The static edge-connectivity commute result of [Sauerwald–Zanetti 2019, Theorem 6.3](https://doi.org/10.4230/LIPIcs.ICALP.2019.93) concerns two-point quantities, not the chaining step. [Tessera–Tointon, Theorem 2.3](https://arxiv.org/pdf/2001.01467#page=8) controls maximal resistance via the graph-distance diameter, including unbounded degrees. [Berestycki–Hermon–Teyssier, Theorem 1.1 and §6](https://arxiv.org/pdf/2202.02255#page=55) treat bounded-degree cover fluctuations; their cycle-by-Ramanujan construction already exploits very different behavior in two factor directions to separate strong uniform transience from a Gumbel limit. The earlier construction is not the growing-degree worst-case mean cover bound or the global vacant-component process of our main example. Their [stationary hitting-time refinement](https://arxiv.org/abs/2601.03864) concerns exponential approximation of individual hitting times. Targeted searches did not locate (1)–(2) with absolute constants for arbitrary degrees, nor (5).
