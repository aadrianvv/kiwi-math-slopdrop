# Euler-tour excursion laws on growing-degree spectral expanders

Research draft, not externally peer reviewed. This replaces the dense-degree hypothesis in [the dense-expander proof](aldous-yu-eulerian-dense-expander-excursion-extremes.md), keeping its exact tour representation, exchangeability, scope and literature credits. In particular, the longest-excursion clause of [Ferudun's Problem 8.2](https://eulersolve.org/papers/amr-096-0015/paper.pdf?v=3eeb5cae6b50#page=12) is covered, not the separate 2014 Hamming-cube or fixed-dimensional-torus questions of [Aldous–Yu](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf#page=4).

**Theorem.** Let \(G_n\) be simple \(d_n\)-regular graphs of order \(n\to\infty\), with \(d_n/(\log n)^3\to\infty\) and \(1-\lambda_2(P_n)\ge g>0\). For the uniform bidirected Euler tour at any root \(o_n\), the empirical measure of lengths divided by \(n\) converges in probability to \(\operatorname{Exp}(1)\), and the shifted lengths \(L_{j,n}/n-\log d_n\) converge as a point process to the Poisson process of intensity \(e^{-x}\,dx\), with Gumbel maximum. The theorem does not require the one-step walk to be aperiodic. The improvement is a stopped, degree-sensitive visit bound that replaces the crude per-step arrival estimate.

## 1. Counting the total effects of the deleted arcs

Suppress \(n\), and let \(B=\lceil q_n\log n\rceil\) with \(q_n=\min\{(d/(\log n)^3)^{1/4},\log n\}\). Then \(B/\log n\to\infty\) and \(B^2\log n/d\to0\). Let \(k\) be fixed, \(C_0>k+2\), and \(H=\lceil C_0 n\log n\rceil\). Using the resistance and inclusion-determinant bound of §1 of the dense proof at every vertex, the probability that the spanning tree has any degree greater than \(B\) is at most \(n(2e/(gB))^B\), smaller than any fixed inverse power of \(n\). Work conditional on the full tree with all its degrees at most \(B\), and the revealed prefixes of at most \(k-1\) earlier excursions, each of length at most \(H\) and each with at most \(B\) visits to every nonroot vertex.

Start just after the next root departure. Explore either the actual excursion, or the auxiliary path that rejects the root among next destinations at each step; stop upon return to the root (actual walk), when some nonroot vertex first exceeds \(B\) visits in this excursion, or at a deterministic horizon \(t\le H\), whichever comes first. Let \(\sigma\) be the stopping time in this time scale. For each \(i<\sigma\) the current vertex \(Z_i\) is nonroot and its remaining next choices are uniform, with excluded set \(E_i\) consisting of already used arcs, the one reserved tree exit and, in the auxiliary path, the root. There are at most \(kB+2=o(d)\) excluded arcs. Here and below repeated removals can be counted twice in upper bounds. Denote the conditional transition by \(Q_i\).

Use counting-measure norms. For any real test function \(u\), the cumulative perturbation of the base transition kernel satisfies the pathwise bound
\[
 \left|\sum_{i<\sigma}(Q_i-P)u(Z_i)\right|
 \le \frac{C_k B^2}{d}\|u\|_1+2B|u(o)|\mathbf1_{\{\text{auxiliary path}\}}.
 \tag{1}
\]
In fact, omitting a set \(E_i\) from the \(d\) equally probable choices changes the expectation by
\[
 \frac{|E_i|Pu(Z_i)-\sum_{y\in E_i}u(y)}{d-|E_i|}.
\]
Before stopping every source is used as current vertex at most \(B\) times. The total \(\sum_i |Pu(Z_i)|\) is at most \(B\|Pu\|_1\le B\|u\|_1\), because \(P\) is doubly stochastic. Among used incoming arcs to any nonroot vertex, at most \(kB\) have been discovered (one per past visit); at most \(k-1\) have been used into the root. Each used arc can be counted in at most \(B\) of the current step's exclusions, by applying the source bound to the union of used arcs over the interval. The same argument for reserved tree exits uses at most \(B\) tree children at any destination. Finally the artificial rejection of the root occurs only at its \(d\) neighbors, with at most \(B d\) such current steps. The denominator is at least \(d/2\). These facts prove (1).

For the stopped martingale \(M_\sigma(u)=\sum_{i<\sigma}(u(Z_{i+1})-Q_i u(Z_i))\), its bracket is bounded by
\[
 \sum_{i<\sigma} Q_i u^2(Z_i)
 \le \frac{2}{d}\sum_v B\sum_{y\sim v}u(y)^2
 =2B\|u\|_2^2.
 \tag{2}
\]
The increments are bounded by \(2\|u\|_\infty\). We use the elementary bounded-increment martingale estimate \(2\exp[-c\min(a^2/V,a/b)]\) for exceeding size \(a\) in absolute value when the bracket is at most \(V\) and increments are bounded by \(b\). For example, conditional Taylor expansion gives \(\mathbb E[e^{\theta \Delta M}\mid\mathcal F]\le\exp(C\theta^2\mathbb E[(\Delta M)^2\mid\mathcal F])\) for \(\theta b\le1\); iterate the exponential supermartingale with its bracket subtraction, use Markov and optimize \(\theta\), then repeat with negative sign. All stopped sums can be padded by zeros up to the deterministic horizon.

If \(u-Pu=f\), telescope for either process:
\[
 \sum_{i<\sigma} f(Z_i)=u(Z_0)-u(Z_\sigma)+M_\sigma(u)+\sum_{i<\sigma}(Q_i-P)u(Z_i).
 \tag{3}
\]
On the mean-zero subspace, \(u=(I-P)^{-1}f\) satisfies \(\|u\|_2\le g^{-1}\|f\|_2\) and \(\|u\|_1\le C_g(\log n)\|f\|_1\). For the second, write the inverse as half the sum of powers of the lazy kernel. The first \(O_g(\log n)\) terms are contractions on \(\ell^1\); the rest are summable by the lazy spectral gap and \(\|h\|_1\le \sqrt n\|h\|_2\). No absolute gap assumption on \(P\) is used.

## 2. A self-contained visit cutoff and hazard calculation

For each \(x\ne o\), first use (3) with \(f=\mathbf1_x-1/n\). Then \(\|u\|_1=O_g(\log n)\) and \(\|u\|_2=O_g(1)\). Also \(|Pu(v)|\le d^{-1/2}\|u\|_2\), so \(\|u\|_\infty=O_g(1)\), while \(|u(o)|=O_g(d^{-1/2})\) because \(f(o)=-1/n\). By (1) the perturbation is \(o(B)\) uniformly, and (2) bounds the bracket by \(O_g(B)\). At a visit-limit failure at \(x\) by time \(H\), the first \(B\) visits to \(x\) were counted before the stopping visit; thus the left side of (3) is at least \(B-H/n=(1-o(1))B\). Because the endpoint contribution is bounded, the stopped martingale exceeds a fixed positive fraction of \(B\) there. The bound following (2) gives failure probability at most \(e^{-c_g B}\) for each \(x\), and summing over \(x\) gives a superpolynomially small conditional probability. This argument works for the actual and the auxiliary exploration, and all the bounds are uniform over the good history.

For the root hazard, use \(f=P(\cdot,o)-1/n=d^{-1}\mathbf1_{\{\cdot\sim o\}}-1/n\). Then \(\|u\|_1=O_g(\log n)\), \(\|u\|_2=O_g(d^{-1/2})\), and \(u=f+Pu\) gives \(\|u\|_\infty=O_g(d^{-1})\). Thus (1) gives \(o(1)\) and (2) gives \(O_g(B/d)\). With \(\eta=(B\log n/d)^{1/4}\to0\), the martingale exceeds \(\eta\) in absolute value with superpolynomially small probability, since both \(\eta^2d/B=\sqrt{d\log n/B}\) and \(\eta d\) grow faster than \(\log n\). Except with superpolynomially small probability the auxiliary path has not failed by horizon \(t\le H\), and (3) now gives
\[
 \sum_{i<t}P(Z_i,o)=t/n+o(1)
 \tag{4}
\]
with uniformly small error for this deterministic horizon.

The actual hazard vanishes at a neighbor whose arc to the root is a reserved exit or is already used. There are at most \(B+k-1\) such neighbors, visited at most \(B(B+k-1)\) times. All other root-neighbor visits have hazard \(d^{-1}+O_k(B/d^2)\). By (4), the total number of root-neighbor visits is \(O(d\log n)\) on the controlled path, so this last approximation costs only \(O_k(B\log n/d)=o(1)\); the exceptional visits cost \(O_k(B^2/d)=o(1)\). It follows that \(\sum_{i<t}h_i=t/n+o(1)\), and since \(\max h_i\le2/d\), \(\sum_{i<t}h_i^2=O(\log n/d)=o(1)\). All uniform superpolynomial error bounds are conditional on the full tree and an allowed past only, and are unaffected by the actual first nonroot vertex.

The forced-avoidance product therefore yields exactly the uniform survival estimate (5) of the dense proof on \(1\le\ell\le H\) (use \(t=\ell-1\) after the initial root departure). The real failure probability is as above, and \(\mathbb P(L>H)=O(n^{-C_0+o(1)})\), so one can iterate over the first fixed \(k\) excursions with the same negligible error. The exchangeability, joint tail estimate and factorial-moment arguments of §3 of the dense proof now give all the conclusions unchanged.
