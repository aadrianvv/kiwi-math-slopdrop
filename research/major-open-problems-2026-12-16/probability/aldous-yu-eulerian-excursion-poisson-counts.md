# Poisson fluctuations of Euler-tour excursion counts

Research draft, not externally peer reviewed. Notation, last-exit construction, cutoff and scope are as in [the dense-expander proof](aldous-yu-eulerian-dense-expander-excursion-extremes.md) and its [growing-degree upgrade](aldous-yu-eulerian-growing-degree-expander-excursions.md). [Ferudun's Problem 8.2](https://eulersolve.org/papers/amr-096-0015/paper.pdf?v=3eeb5cae6b50#page=12) specifically asks about fluctuations of the number of excursions of a given length as well as the longest excursion. His exact complete-graph first-moment theorem is prior. The following gives count fluctuations, jointly with the extreme process; it does not claim a finite-\(n\) formula for the whole vector of lengths.

**Theorem.** Let \(G_n\) be the growing-degree regular expanders of the preceding theorem, with starting root \(o_n\), simple-walk kernel \(P_n\) and tour excursion lengths \(L_{j,n}\). Put \(N_{\ell,n}=\#\{j:L_{j,n}=\ell\}\). Fix any finite list of distinct integers \(\ell\ge2\). Along a subsequence on which \(\mu_\ell=\lim_n d_n P_n^\ell(o_n,o_n)\) exists for each listed \(\ell\), the corresponding \(N_{\ell,n}\) converge jointly to independent Poisson variables of means \(\mu_\ell\), independent also of the limiting high-excursion Poisson point process. All these means belong to \([0,1]\).

For \(K_n\), the list can instead consist of any finite number of pairwise distinct integers \(\ell_{r,n}\ge2\) with \(\ell_{r,n}/n\to s_r<\infty\). Their counts converge to independent Poisson variables of respective means \(e^{-s_r}\), independent of the extreme process. The \(s_r\) need not be distinct. In particular fixed length counts of at least two have rate-one Poisson limits, including in the same tour.

## 1. Conditional local masses

As before, fix the number \(k\) of excursions to be tested, condition on the entire last-exit tree of maximum degree at most \(B\) and any revealed good prefix of at most \(k-1\) excursions, and choose \(C_0>k+2\) and \(H=\lceil C_0 n\log n\rceil\). The visit cutoff, uniform no-return exponential estimate, and negligible conditional probability of current-excursion failure are the ones proved in the preceding notes. The initial root exit is uniform on its remaining arcs; it differs from a simple-walk exit in total variation at most \((k-1)/d\). Suppress \(n\). Let \(Z_0\) be the vertex after this first exit, and let \(Z\) follow the stepwise forced-avoidance law from there. For integer \(\ell\ge2\), put \(t=\ell-2\). The conditional probability of a real return exactly at step \(\ell\) is
\[
 \mathbb E_{\mathrm{avoid}}\!\left[\prod_{j<t}(1-h_j)\,h_t;\
       \text{visit-safe prefix through }t\right]
 +O(n^{-A})
 \tag{1}
\]
for every fixed \(A\), as long as \(\ell\le H\). Here \(h_j\) is the real conditional root-return hazard evaluated at the auxiliary path and the product accounts for no return on the moves before the final one. Formula (1) is the same conditional transition factorization as for survival, with the final factor now a return rather than survival. A real visit-limit failure up to that point has superpolynomially small probability.

Suppose first \(\ell\) is fixed. Before the cutoff each auxiliary step is uniform among base neighbors with at most \(kB+2\) excluded; by successive coupling the law of \(Z_t\) differs in total variation from \(P^{\ell-1}(o,\cdot)\) by \(O_{\ell,k}(B/d)\). For fixed \(\ell\) and large \(n\) current-excursion visit cutoff cannot occur in the prefix. The product in (1) is \(1+O_\ell(1/d)\), since every hazard is at most \(2/d\). At most \(B+k-1\) terminal vertices might have their root arc reserved or already used, and the auxiliary terminal distribution at each possible vertex is at most \(2/d\), even at \(t=0\) by the initial uniform root departure. Therefore the mean error in replacing \(h_t\) by \(d^{-1}\mathbf1_{\{Z_t\sim o\}}\) is \(O_k(B/d^2)\): each exceptional vertex contributes at most \(1/d\), and other eligible ones have pointwise error \(O_k(B/d^2)\). This proves the uniform estimate
\[
 \mathbb P\{L=\ell\mid T,\text{revealed good prefix}\}
 =P^\ell(o,o)+O_{\ell,k}(B/d^2).
 \tag{2}
\]
The stated bound \(\mu_\ell\le1\) follows from \(P^\ell(o,o)=d^{-1}P^{\ell-1}(o,N(o))\).

On \(K_n\) every nonroot vertex is a neighbor. Formula (1) can be used throughout \(2\le\ell\le H\). Conditional on the auxiliary past, within the visit cutoff the probability of the next position belonging to the same exceptional set of size at most \(B+k-1\) is at most \(2(B+k-1)/d\); if \(t=0\), this follows from the initial departure. The exceptional set here consists of the tree children and the sources of arcs that had entered the root on *earlier excursions*; it is fixed before the current departure since the prefix under consideration has no root return. Up to a superpolynomially small exceptional probability the survival product in (1) equals \(e^{-t/n}(1+o(1))\), uniformly in the allowed histories and \(t\le H\), by the preceding hazard-sum estimate. On the safe prefix \(h_t\le2/d\), and outside exceptional vertices \(h_t=(1+o(1))/d\). Multiplying on the controlled paths, the mean contribution lost by removing terminal exceptional vertices is \(O(B/d)\) relative to \(d^{-1}e^{-t/n}\). The superpolynomial error is negligible even at \(H\). Consequently
\[
 \mathbb P\{L=\ell\mid T,\text{revealed good prefix}\}
  =(1+o(1))\,n^{-1}e^{-\ell/n}\qquad(2\le\ell\le H)
 \tag{3}
\]
uniformly. The shifts \(t=\ell-2\), \(d=n-1\) change the main term only by \(1+o(1)\).

## 2. Joint rare categories

For each exact local category, write \(\nu_{\ell,n}=dP^\ell(o,o)\) in (2) or \(\nu_{\ell,n}=e^{-\ell/n}\) in (3). The conditional probability is \((\nu_{\ell,n}+o(1))/d\), where the error is absolute in the parenthesis even when \(\nu_{\ell,n}\to0\). The conditional probability of an extreme tail \(L/n-\log d>x\) is \((e^{-x}+o(1))/d\) by the preceding survival theorem, and differences give the corresponding extreme interval probabilities. Exact categories of bounded normalized lengths are disjoint from any fixed extreme intervals for large \(n\).

Given any specified allocation of the first \(k\) excursion labels to these categories, condition successively on the tree and revealed good prefixes as in the preceding extreme proof. Failure at any time before the \(k\)th completion has probability \(o(n^{-k})\), hence \(o(d^{-k})\). The uniform conditional estimates give probability \(d^{-k}\bigl(\prod_r\nu_{r,n}+o(1)\bigr)\), with the tail and interval masses for the extreme labels. This is valid even when a listed local mean vanishes: the factors in the product remain bounded, and the inside errors are absolute. Exchangeability converts this into every mixed factorial moment of the specified local counts and disjoint extreme counts. The factorial moments identify independent Poisson variables as in the preceding theorem. Applying this jointly to finite interval lists gives the claimed independence from the limiting extreme process.
