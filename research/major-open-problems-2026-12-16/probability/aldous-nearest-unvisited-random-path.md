# The nearest-unvisited walk on a stationary weighted path

17 December 2026. Research draft, independently proof-checked.

Consider the path on vertices \(0,\ldots,n-1\), with positive edge lengths. A walk starts at a vertex and repeatedly goes to the nearest unvisited vertex, stopping at the first time it has visited all vertices. Let \(L_{n,i}\) be its length when started at \(i\). There is no return to the start. We prove a law for the whole profile \((L_{n,i})_{i=0}^{n-1}\).

This gives a negative answer to the unnumbered weak-concentration question in [Aldous, §2.5, pp. 8–9 of the 2021 revision](https://arxiv.org/pdf/1912.13175v2#page=8), also present on p. 8 of [the December 2019 preprint](https://arxiv.org/pdf/1912.13175v1#page=8). That question concerns replacing lengths by independent exponentials of the respective means, then using a uniform start, by analogy with [Aldous's concentration theorem for first-passage percolation](https://arxiv.org/abs/1604.06418). This is separate from the numbered max/min and coefficient-of-variation questions for a deterministic weighted graph. The known infinite homogeneous Poisson-line greedy walk ultimately goes in one direction: see [Bordenave–Foss–Last (2011), §2](https://doi.org/10.1007/s11134-011-9246-x) and [Gabrysch (2016), §1](https://doi.org/10.1017/jpr.2016.46). We credit that special case and give a deterministic positive-Cesàro-mean argument for general two-sided paths, then derive finite-path length and adjacent-start laws. The cited lines do not state the finite laws; no exhaustive priority claim is made.

**Theorem.** Let \((X_j)_{j\in\mathbb Z}\) be a stationary ergodic sequence of positive edge lengths, with \(X_j\) the length from \(j\) to \(j+1\), and \(\mu=\mathbb E X_0\in(0,\infty)\). Assume greedy comparisons are almost surely strict. In particular this holds for iid atomless edge lengths: the two competing distances from a vertex use disjoint edge intervals, giving independent atomless sums, and only countably many intervals are involved. Let \(D_i\in\{-,+\}\) be the eventual direction of the corresponding walk on the full integer path starting at \(i\); this is well-defined almost surely.

1. For an independent uniform vertex \(U_n\), the law of \(L_{n,U_n}/n\), conditional on the edge environment, converges weakly almost surely to the uniform distribution on \([\mu,2\mu]\). The same holds unconditionally. Its \(q\)-th moments converge for every \(q\ge1\) with \(\mathbb E X_0^q<\infty\).
2. For deterministic \(i_n/n\to\alpha\in(0,1)\), the law of \(L_{n,i_n}/n\) converges to the two-point mixture at \(\mu(1+\alpha)\) and \(\mu(2-\alpha)\), with respective probabilities \(\mathbb P(D_0=-)\) and \(\mathbb P(D_0=+)\). The probabilities are both \(1/2\) if the edge law is invariant under reflection. This strengthens the failure of weak concentration even with no start randomness: take iid mean-one exponentials and \(\alpha\ne1/2\).
3. The adjacent-start average satisfies almost surely
\[
 \frac1{n^2}\sum_{i=0}^{n-2}|L_{n,i+1}-L_{n,i}|
 \longrightarrow \frac{\mu}{2}\mathbb P(D_0\ne D_1).
\]
For iid exponentials the constant is strictly positive. Thus even the average over adjacent vertex pairs can be of order the total path length, not the individual edge length.

## 1. Eventual direction and the exact finite-path decomposition

After \(j\ge1\) steps of the greedy walk on an integer path, the visited set is an interval of \(j+1\) vertices and the walk sits at an endpoint. If the current endpoint has an unvisited neighbor ahead, the walk can turn only if that forward edge is at least as long as the whole explored interval: it must cross the old interval to reach the next vertex on the other side.

For a two-sided deterministic environment whose positive and negative Cesàro means are both \(\mu>0\), put
\[
 S^+(m)=\sum_{j=0}^{m-1}X_j,\qquad S^-(m)=\sum_{j=-m}^{-1}X_j .
\]
Both equal \(\mu m+o(m)\). If a \(j\)-edge interval contains zero, its span is \(S^+(\ell)+S^-(j-\ell)=\mu j+o(j)\), uniformly in \(0\le\ell\le j\), since \(\max_{m\le j}|S^\pm(m)-\mu m|=o(j)\). Also \(X_{m-1}/m\to0\) and \(X_{-m}/m\to0\) by subtracting successive partial sums divided by \(m\). It follows that \(\max_{-j-1\le h\le j}X_h=o(j)\). The forward edge therefore cannot be longer than the explored span for any sufficiently large \(j\). The walk takes only finitely many turns. In the stationary ergodic environment both Cesàro limits hold almost surely at every start \(i\), so the direction \(D_i\) is well-defined. The sequence of direction marks is a translation-equivariant factor of the edge environment, hence stationary and ergodic. Reflection, if present, exchanges the two directions and makes their probabilities equal.

For each start \(i\) choose a finite, translation-equivariant warm-up, for example the walk up through the last turn, or its first step if there are no turns. Choose \(R_i<\infty\) large enough that the interval of radius \(R_i\) contains the whole warm-up. Any finite path containing this interval strictly inside it agrees with the full-line walk until it reaches its first endpoint: before that time neither frontier candidate has been removed by truncation. After the warm-up it moves in direction \(D_i\) to that endpoint, and afterwards makes one sweep to the far endpoint because only vertices in the reverse direction remain. Let \(W_n=\sum_{j=0}^{n-2}X_j\), and let \(d_n(i,e)\) be the path distance from \(i\) to endpoint \(e\). For \(R_i<i<n-1-R_i\) this gives exactly
\[
 L_{n,i}=W_n+
 \begin{cases}
 d_n(i,0),&D_i=-,\\
 d_n(i,n-1),&D_i=+,
 \end{cases}
 +C_i .
 \tag{1}
\]
The finite nonnegative \(C_i\) is the warm-up length minus the signed displacement of its terminal position from \(i\), positive displacement being in direction \(D_i\). Thus it is independent of the eventual finite endpoint. The pair of marks \((R_i,C_i)\) is also stationary and ergodic.

For moment estimates and deterministic domination one has
\[
 L_{n,i}\le3W_n
 \tag{2}
\]
on every positive weighted finite path, whether or not (1) applies. Each move adds exactly one new edge to the visited interval, for a total new-edge cost \(W_n\). If it also crosses the already explored interval while both frontiers are still available, the extra crossing cost is at most the length of the skipped forward frontier edge, by the greedy comparison. The skipped edge cannot be charged twice: the next return to that side must consume it as the next unvisited edge, and until that return every current endpoint lies on the opposite side. Thus voluntary extra costs sum to at most \(W_n\). The one possible forced turn after the first endpoint costs at most another \(W_n\), after which the walk only has one direction available.

## 2. Finite laws, including the adjacent average

For a fixed sequence \(i_n/n\to\alpha\in(0,1)\), stationarity allows a common two-sided coupling with the start at zero and the two endpoints at \(-i_n\) and \(n-1-i_n\). Both endpoints recede, so (1) holds almost surely for all sufficiently large \(n\) in this coupling. The two one-sided Cesàro laws and \(C_0/n\to0\) give the stated two-point mixture.

For the quenched statement instead keep the finite path on \(0,\ldots,n-1\) in one common environment. Almost surely,
\[
 \max_{0\le i<n}|d_n(i,0)/n-\mu i/n|\longrightarrow0,\qquad
 \max_{0\le i<n}|d_n(i,n-1)/n-\mu(1-i/n)|\longrightarrow0 .
\]
These are the uniform partial-sum consequence of the Cesàro law and \(W_n/n\to\mu\). Put \(g_-(x)=\mu(1+x)\), \(g_+(x)=\mu(2-x)\). For each integer \(M\), outside at most \(2(M+1)\) boundary indices and the indices where \(R_i>M\) or \(C_i>M\), equation (1) shows that \(L_{n,i}/n-g_{D_i}(i/n)\) tends to zero uniformly. The limiting proportion of these exceptional indices is at most \(\mathbb P(R_0>M\text{ or }C_0>M)\), by the ergodic theorem, and tends to zero with \(M\). By (2) all normalized lengths are almost surely eventually bounded by a common constant. Consequently the replacement by \(g_{D_i}(i/n)\) is valid in empirical averages of continuous tests.

For any continuous \(\varphi\), the ergodic theorem on fixed proportionate subintervals and a step approximation in \(x\) give
\[
 \frac1n\sum_{i=0}^{n-1}\varphi(g_{D_i}(i/n))
   \longrightarrow \sum_{s\in\{-,+\}}\mathbb P(D_0=s)
                    \int_0^1\varphi(g_s(x))\,dx .
\]
Both integrals are the same uniform-distribution expectation. This proves the conditional limit and hence the unconditional one. For \(q\ge1\), \((L_{n,i}/n)^q\le 3^q n^{-1}\sum_{j=0}^{n-2}X_j^q\) by (2) and Jensen. Averages of identically distributed integrable nonnegative variables are uniformly integrable (apply Jensen to the convex positive excess above a truncation level). This proves the stated moment convergence and also yields the corresponding fixed-start moments.

For the adjacent-start average, the same replacement applies to pairs \((i,i+1)\), since a bad index can spoil at most two pairs. Up to uniform \(O(1/n)\) after replacement, the normalized pair difference is \(\mu|1-2i/n|\boldsymbol1\{D_i\ne D_{i+1}\}\). The same step approximation and the ergodic theorem give the claimed constant since \(\int_0^1|1-2x|dx=1/2\). For unit-mean iid exponentials, condition on the shared edge \(X_0\ge M\). The two starts at 0 and 1 proceed monotonically away from each other on the infinite path if every outward next edge is shorter than the shared edge plus the sum of already traversed outward edges on its side. On either side the union bound for a violation, conditional on \(X_0\ge M\), is at most
\[
 e^{-M}\sum_{j\ge0}\big(\mathbb E e^{-X_1}\big)^j=2e^{-M}.
\]
Indeed the \((j+1)\)-st outward edge is independent of the preceding \(j\). Hence the event \(D_0\ne D_1\) has probability at least \(e^{-M}(1-4e^{-M})>0\) for \(M>\log4\). A common exponential mean other than one is obtained by scaling.

## 3. Explicit failure of weak concentration

For the uniform start and iid mean-one exponential edge lengths, \(L_{n,U_n}/n\) converges to the uniform law on \([1,2]\), with mean tending to \(3/2\), variance tending to \(1/12\), and coefficient of variation tending to \(1/(3\sqrt3)\). In particular \(L_{n,U_n}/\mathbb E L_{n,U_n}\) does not converge in probability to one. The largest edge is \(o(n)\); indeed, even the largest **total contribution of a single edge** is \(o(n)\) in the root-centered coupling. In that coupling for a fixed interior fraction, or with \(i_n=\lfloor nU\rfloor\) and one independent uniform \(U\in(0,1)\), there are almost surely finitely many fixed warm-up traversals, and thereafter each edge is crossed at most twice (first one directional run, then the sweep). The two-sided Cesàro argument bounds the largest edge of either part of the interval by \(o(n)\). Thus the failure is not caused by a single long or repeatedly traversed edge. These are statements about the nearest-unvisited length, not about first-passage time between two fixed vertices.
