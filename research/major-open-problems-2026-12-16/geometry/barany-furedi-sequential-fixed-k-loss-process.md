# Sequential Bárány–Füredi transition: marked arrivals and later losses

This is a process-level companion to the sharp [\(k=1\) window](barany-furedi-ball-convex-position-exact-window.md) and [fixed-\(k\) windows](barany-furedi-fixed-k-convexity-poisson-window.md) for [Bárány–Füredi (1988)](https://www.renyi.hu/~barany/cikkek/30.pdf#page=2). It uses the static expected symmetric-difference results, not just their Poisson count marginals. It is the same problem package, not a separate historical closure.

Fix \(k\ge1\). Use one infinite i.i.d. uniform sequence \(X_1,X_2,\ldots\) in \(B^d\), successively revealing the sample hulls. For \(k=1\) put \(B_d=2^{d/2}d^{3/4}\), \(m=1\), and \(\kappa=e/\sqrt{2\pi}\). For \(k\ge2\) take the constants of the fixed-\(k\) window, namely \(B_d=b^d d^\gamma,\ m=1/a-(k-1)\) and \(\kappa=\Lambda_k(1)\). In both cases the mean nonface count at size \(N/B_d\to t>0\) is \(\kappa t^{k+m}\). Set \(c=k!\kappa\).

For a \(k\)-set \(S\) with ordered indices \(i_1<\cdots<i_k\), put \(u_j=i_j/B_d\). Let \(h_S\) be the affine-span distance to zero and let \(F_d\) be its continuous CDF (for \(k=1\), \(F_d(h)=h^d\)). Define its depth mark \(r_S=B_d^k F_d(h_S)\). A loss is the first sample size at which the tuple has arrived and is not a face; call it immediate if this happens at its last arrival and delayed otherwise.

**Theorem.** The point process of losses with their scaled times, ordered arrival marks, depth marks and immediate/delayed labels converges on bounded time windows to the following process. Take a unit-intensity Poisson process on
\[
  \{0<u_1<\cdots<u_k,\ r>0\}
\]
with intensity \(du_1\cdots du_k\,dr\). Map each atom to its loss time and label
\[
   \tau=\max\{u_k,(r/c)^{1/m}\},\qquad
   \begin{cases}
     \text{immediate},&r<c u_k^m,\\
     \text{delayed},&r>c u_k^m,
   \end{cases}
\]
retaining all arrival and depth marks. The two time processes are independent, with respective intensities \(k\kappa t^{k+m-1}\,dt\) and \(m\kappa t^{k+m-1}\,dt\). Thus the first loss has survival function \(\exp(-\kappa t^{k+m})\), and its cause, independently of its time, is immediate with probability \(k/(k+m)\). Given a limiting immediate loss at \(t\), its earlier arrivals are the order statistics of \(k-1\) uniforms on \((0,t)\) and its depth mark is independently uniform on \((0,c t^m)\). Given a delayed loss at \(t\), all \(k\) arrival marks are the order statistics of \(k\) uniforms on \((0,t)\), and its depth mark is \(ct^m\). In particular the cause for \(k=1\) is a fair coin. The ordered loss count process converges in \(J_1\), and all positive moments of the scaled first-loss time converge.

## 1. Poisson process of low-distance tuple arrivals

Restrict first to \(u_k\le T,\ r\le R\) for finite positive \(T,R\). Each \(r_S\) is exactly uniform on \((0,B_d^k)\). For \(k\ge2\) keep only tuples whose directional Gram matrices are in the small fixed tolerance of the critical equicorrelation matrix used in the static Poisson proof. The first-moment cost of the cutoff is \(o(1)\): the inverse CDF at \(R/B_d^k\) tends to the critical distance \(\sqrt{q_*}\) by the static beta endpoint estimate, and conditionally below this level the random simplex shape concentrates on the regular tangential model by the same \(D=d-k+1\) power of the simplex volume in the affine Blaschke–Petkantschin density. The expected number with \(r\le R\) is bounded before any cutoff.

The rare-tuple dependency estimate from that proof also holds for all marks in this box. Two distinct tuples with \(j\) points in common have joint retained probability bounded by \(e^{-d(2J_k-J_j-\epsilon)}\), where \(J_k=k\log b\) and \(J_j<j\log b\) for \(1\le j<k\). Hence summing over \(O(B_d^{2k-j})\) such pairs is \(o(1)\), after choosing the fixed Gram tolerance small enough. Individual rare probabilities are \(O(B_d^{-k})\), so the sum of products over dependent pairs is \(O(B_d^{-1})\). Disjoint tuple events (including all their depth data) are independent. If \(k=1\), no cutoff or overlap estimate is needed.

For a nonnegative continuous test function \(\phi(\mathbf u,r)\) supported in the box, independently retain each rare tuple with conditional probability \(1-e^{-\phi(\mathbf u,r)}\) given its marks. The [dependency-graph Poisson bound](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf#page=2) applies to these indicators by the same bounds. The mean tends to
\(\int_{0<u_1<\cdots<u_k}(1-e^{-\phi(\mathbf u,r)})\,d\mathbf u\,dr\),
by the uniform depth law and an ordered-tuple Riemann sum on the grid \(B_d^{-1}\mathbb N\). Removing the Gram cutoff changes this and the no-retained probability by \(o(1)\). Since the no-retained probability is the Laplace functional of the tuple process, this proves Poisson convergence on compact mark windows.

## 2. Transfer from proxy to actual losses, including the label

At integer sample size \(n\), use the proxy that \(S\) has failed when it exists and \(r_S<c(n/B_d)^m\). This proxy is monotone in \(n\). True failure is also monotone: a face of a larger hull defined by a tuple still defines a face after deleting other sample points, by its supporting hyperplane and general position. The proper-face condition can be treated as allowing the whole hull as an improper face at the first tiny sample sizes.

Let \(e_d(n)\) be the expected symmetric difference between the true and proxy sets at size \(n\). For any \(0<\epsilon<T<\infty\),
\[
             \sup_{\epsilon B_d\le n\le T B_d}e_d(n)\longrightarrow0.       \tag{1}
\]
Indeed a subsequence contradicting (1) would have a further subsequence \(n/B_d\to t\in[\epsilon,T]\). For \(k\ge2\), the static window's own \(h\)-cutoff \(h_{\rm crit}\) has
\(\binom nk F_d(h_{\rm crit})\to \kappa t^{k+m}\), so
\(B_d^k F_d(h_{\rm crit})\to k!\kappa t^m\). For \(k=1\) the static radial cutoff likewise becomes \(c t\) in \(r\)-coordinates. Moving this depth cutoff to \(c(n/B_d)^m\) costs expected discrepancy at most the cutoff displacement times \(\binom nk/B_d^k\), by the uniform radial-mark law. The static symmetric-difference result then gives (1).

At a fixed macroscopic finite grid in time, including \(T\), the actual and proxy failed-index sets agree simultaneously with probability tending to one. The two families of sets are monotone, so they have exactly the same tuples lost by \(T\), with paired loss times differing by at most the grid mesh plus \(O(B_d^{-1})\). In particular no infinitely large depths need be considered for those tuples: the proxy cutoff at time \(T\) is bounded. Tightness of the tuple count follows from the static law. Sending the mesh to zero after \(d\to\infty\) transfers the proxy process from §1, paired by the actual tuples themselves, without yet asserting the labels agree.

The label needs a separate argument, as a time near the last arrival does not guarantee an actual immediate loss. At deterministic size \(n\), the expected number of mismatching tuples containing the newest index \(n\) equals
\(\binom{n-1}{k-1}e_d(n)/\binom nk=k e_d(n)/n\)
by exchangeability of all the tuple indicators under sample relabeling. A label discrepancy at birth entails precisely such a status mismatch. Summing from \(\epsilon B_d\) to \(T B_d\) gives \(o(1)\) by (1). For earlier births, every discrepancy entails a true or proxy loss by \(\epsilon B_d\); the sum of their expected counts is \(2\kappa\epsilon^{k+m}+o(1)\) by the static limit and uniform marker law. Let \(\epsilon\downarrow0\). Hence with probability tending to one, all observed labels match. The tie \(r=c u_k^m\) and fixed time endpoints are null sets under the limiting intensity; for the discrete threshold rounding the proxy time differs from the continuous map by at most \(O(B_d^{-1})\).

This proves the claimed marked process limit. The limit has finitely many distinct loss times on each bounded window and jumps of size one; the pairing and fine-grid argument then also gives \(J_1\) convergence of the counting process (in particular the probability of simultaneous losses on a bounded window tends to zero).

## 3. First-loss law and integrability

On the immediate region \(t=u_k\), the preceding ordered arrival simplex has volume \(t^{k-1}/(k-1)!\) and the radial mark range length \(c t^m\). On the delayed region \(r=c t^m\), one has \(dr=cm t^{m-1}dt\) and the full ordered arrival simplex has volume \(t^k/k!\). These give the asserted intensities and conditional marks; the two regions are disjoint in the underlying Poisson process, hence independent. Their sum has integrated intensity \(\kappa t^{k+m}\).

For all positive moments, take block length \(\lfloor B_d\rfloor\). Survival of the growing sample through any \(\ell\) complete blocks forces each block individually to be \(k\)-convex by heredity. These block events are independent, and their probabilities tend to \(e^{-\kappa}<1\) by the static window. Consequently the tail of the first loss divided by \(B_d\) is bounded, uniformly for large \(d\), by a geometric bound in the number of complete unit blocks. This is a uniform exponential tail on the real rescaled time axis and proves convergence of every positive moment. No claim concerns \(k\) growing with \(d\).
