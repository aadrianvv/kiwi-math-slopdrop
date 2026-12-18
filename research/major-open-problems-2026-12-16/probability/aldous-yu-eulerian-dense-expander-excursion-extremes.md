# Exponential excursion lengths and Poisson extremes in random Euler tours of dense expanders

Research draft, not externally peer reviewed.

[Aldous–Yu, *Random Eulerian circuits* (problem proposed 1996, public in 2003, written note 2014), example (a), p. 4](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf#page=4), ask about expected excursion counts for the complete graph with every edge replaced by its two directed arcs. Their different example (b) asks for the shortest excursion on the Hamming cube, and Conjecture 0.1 concerns fixed-dimensional tori. [Ferudun, September 2026](https://eulersolve.org/papers/amr-096-0015/), already gives the complete-graph first-moment asymptotic in its sharp range and a correction at lengths of order \(n^{3/2}\). No new first-moment claim for that problem is made here. Ferudun's Lemma 2.4 already uses the one-step forced-avoidance hazard product for the first excursion on the complete graph. His [Problem 8.2, p. 12](https://eulersolve.org/papers/amr-096-0015/paper.pdf?v=3eeb5cae6b50#page=12) asks for joint laws, explicitly including the longest excursion; the theorem below answers that clause and gives a joint empirical and extreme-value limit for all dense regular spectral expanders. It does not give fixed-length count fluctuations. Searches for the joint empirical, Poisson and Gumbel statements did not find exact prior; this is not a priority certification.

**Theorem.** Let \(G_n\) be connected simple \(d_n\)-regular graphs of order \(n\to\infty\), with \(d_n\ge\epsilon n\) and \(1-\lambda_2(P_n)\ge g>0\) for fixed \(\epsilon,g\); \(P_n\) is simple random walk and \(\lambda_2\) is its second-largest eigenvalue, not its second-largest absolute eigenvalue. Choose any root \(o_n\). Orient each edge both ways, and take a uniformly random Euler tour written starting at the root, with no prescribed first arc. Let \(L_{1,n},\ldots,L_{d_n,n}\) be the successive excursion lengths between root visits, in number of directed edges. Then
\[
 \frac1{d_n}\sum_{j=1}^{d_n}\delta_{L_{j,n}/n}
 \ \xrightarrow{\mathbb P}\ \operatorname{Exp}(1)
 \quad\text{weakly},
\]
and the point process \(\sum_{j=1}^{d_n}\delta_{L_{j,n}/n-\log d_n}\) converges locally to a Poisson point process on \(\mathbb R\) of intensity \(e^{-x}\,dx\). In particular
\[
 \mathbb P\!\left\{\max_j L_{j,n}/n-\log d_n\le x\right\}
 \ \longrightarrow\ \exp(-e^{-x})\qquad(x\in\mathbb R).
\]
No aperiodicity is needed. If the tour is sampled as a cyclic object without a fixed root cut, choose any of its root-based cuts or use the unordered lengths; each cyclic tour admits exactly \(d_n\) labeled root cuts, so the two statistics are unchanged in law.

## 1. Exact exploration and uniformly rare bad histories

Suppress \(n\) in the proof. Use the last-exit representation of the BEST bijection (also described in the original Aldous–Yu note): choose a uniform spanning tree \(T\) of \(G\), oriented toward \(o\), and choose independent uniform permutations of outgoing arcs at each vertex, reserving the outgoing tree arc for last at each nonroot vertex. Then starting at \(o\) use arcs in the designated orders. For clarity, an Euler tour gives exactly this data: last exits from nonroot vertices form an outgoing tree toward the root, because the last-exit times strictly increase along a chosen edge not entering the root. Conversely, the stack traversal cannot stop at a nonroot (balance). If it stops at the root with some arcs still unused, the residual arcs are balanced, the root has none remaining, and any vertex with an unused arc still has its outgoing tree arc unused. Following that arc forces the next vertex to have an unused outgoing arc by balance. Following the tree to the root is a contradiction. The number of allowed stack orders is independent of the tree, proving the stated uniform law. Given the full tree and the revealed tour history, the unexposed parts of the nonreserved outgoing orders remain uniform. This uses a stopping rule based only on already drawn prefixes, not a conditioning on future lengths. Finally the excursion sequence is exchangeable: permuting complete root-to-root blocks is a bijection of tours and each block leaves the root by a distinct outgoing arc.

We need a uniform tail for the root degree of \(T\). The unit-conductance resistance of any edge is at most \(2/(dg)\): write the unnormalized Laplacian as \(d(I-P)\) and use the spectral gap on the orthogonal complement of constants in the resistance quadratic form. The inclusion probability of any fixed set \(F\) of tree edges is bounded by the product of its edge resistances. Indeed, using reduced incidence columns \(b_e\) with the root row removed, the weighted matrix-tree identity and the determinant lemma show that \(\mathbb E_T\prod_{e\in T\cap F}(1+z_e)=\det(I+\operatorname{diag}(z_e)_{e\in F}[b_e^\mathsf{T}L_o^{-1}b_f]_{e,f\in F})\), where \(L_o\) is the reduced Laplacian. The coefficient of \(\prod_{e\in F} z_e\) is the PSD Gram determinant, bounded by the product of its diagonal entries by Hadamard. These entries are precisely the edge resistances. Consequently for \(B=\lceil(\log n)^2\rceil\)
\[
 \mathbb P\{\deg_T(o)>B\}\le {d\choose B}(2/(dg))^B
 \le (2e/(gB))^B ,
 \tag{1}
\]
which is smaller than any fixed inverse power of \(n\).

Fix an integer \(k\) and a constant \(C_0>k+2\), and put \(H=\lceil C_0 n\log n\rceil\). Call a completed excursion good if its length is at most \(H\) and it visits each nonroot vertex at most \(B\) times, counting each occurrence after the root's initial exit. Suppose we are past at most \(k-1\) good excursions, and \(\deg_T(o)\le B\). The estimates below hold uniformly over the revealed tree and any such past, before testing the length of the next excursion. The initial departure of the next excursion is to an available neighbor of \(o\); all estimates from then on are uniform in that starting vertex.

During this excursion also consider the artificial exploration that, at each step, removes \(o\) from the set of allowed next vertices. This is the one-step condition of not ending the excursion, not conditioning the whole \(H\)-step path on avoiding the root. Before some vertex acquires more than \(B\) current-excursion visits, at most \(kB+1\) possible arcs at a vertex are excluded by earlier departures or its reserved tree exit and at most one more by removal of \(o\). For large \(n\) the reserved tree exit cannot yet be the only unused arc, since \((k+1)B<d-2\). Thus each real or artificial step, up to stopping at root return or the first visit-limit failure, has conditional probability at most \(2/d\) of going to a specific nonroot vertex. Such a failure by time \(H\), for either exploration, has conditional probability at most
\[
 n{H\choose B}(2/d)^B\le n(2eH/(dB))^B.
 \tag{2}
\]
For a fixed vertex, failure requires \(B\) visits among the next \(H\) draws even if it is the initial one. Condition successively at any chosen \(B\) arrival times, only counting steps made up to and including the first failure. This gives (2), which is smaller than any fixed inverse power because \(H/d=O(\log n)\). No independence of visits is assumed.

## 2. Uniform rare-tail hazard estimate

On a visit-safe artificial path, at a current nonroot vertex \(v\) the real one-step root-return hazard is zero unless \(v\sim o\), its outgoing arc \(v\to o\) is unused, and that arc is not the reserved tree exit. Otherwise the hazard is \(1/(d-1-u)\) where \(u\) is the number of outgoing arcs already used at \(v\). Indeed all allowed nonreserved arcs are equiprobable, including \(v\to o\). Thus the hazard differs from \(\mathbf1_{\{v\sim o\}}/d\) by \(O_k(B/d^2)\) per eligible visit. Ineligible neighboring vertices come from at most \(B\) tree children of \(o\) and \(k-1\) sources of used root-return arcs. Along a visit-safe artificial path they are visited at most \((B+k)B\) times in total. The total error in replacing the hazards by \(\mathbf1_{\{v\sim o\}}/d\) on at most \(H\) moves is \(O_k(HB/d^2+B(B+k)/d)=o(1)\).

For the neighbor occupation, define \(f(v)=\mathbf1_{\{v\sim o\}}-d/n\). This has mean zero for uniform stationarity. Let \(w=(I-P)^{-1}f\) on the zero-mean subspace. The norm \(\|w\|_{L^2(\pi)}\le g^{-1}\|f\|_{L^2(\pi)}\le g^{-1}\). Since \(w=f+Pw\) and
\[
 |Pw(v)|\le\sqrt{n/d}\,\|w\|_{L^2(\pi)},
\]
we have a uniform bound on \(\|w\|_\infty\), without any restriction on the lowest eigenvalue. On the artificial path \(Z_0,Z_1,\ldots\) until a failure, its next-step kernel \(Q_i\) is the base uniform-neighbor law with at most \(kB+2\) choices excluded. Hence \(\|Q_i(Z_i,\cdot)-P(Z_i,\cdot)\|_{\mathrm{TV}}\le (kB+2)/d\). For fixed \(t\le H\), on the no-failure event,
\[
 \sum_{i<t}f(Z_i)
 = w(Z_0)-w(Z_t)
 +\sum_{i<t}\bigl(w(Z_{i+1})-Q_i w(Z_i)\bigr)
 +\sum_{i<t}(Q_i-P)w(Z_i).
 \tag{3}
\]
Stop the martingale sum at the failure if there is one; it has bounded increments. The last sum on the no-failure event is \(O_k(HB/d)=O_k(\log^3 n)\). Azuma's inequality bounds the probability that the stopped martingale exceeds \(n^{2/3}\) in absolute value by \(2\exp(-c n^{1/3}/\log n)\) uniformly in \(t\le H\) and in the conditioned history. Equations (2)–(3) imply that except on an artificial-path event of superpolynomially small probability,
\[
 \sum_{i<t} h_i=t/n+o(1),\qquad \sum_{i<t} h_i^2=O(H/d^2)=o(1),
 \tag{4}
\]
where \(h_i\) are the real root-return hazards evaluated on that path. All errors here are uniform for the specified histories and \(t\le H\).

For integer \(1\le\ell\le H\), \(L>\ell\) requires no root return in the first \(\ell-1\) moves after the initial departure. Along the artificial exploration the probability of a real surviving visit-safe prefix is the expectation of \(\prod_{i<\ell-1}(1-h_i)\) restricted to visit-safe prefixes. This is the exact product rule, by factoring each real transition probability into one-step survival and its conditional nonroot transition probability. On failed paths the artificial process can simply be stopped; their contribution to real survival is at most (2). On the event (4) the product is \(\exp[-(\ell-1)/n+o(1)]\) uniformly; on the complement it is at most one. Since \(e^{-\ell/n}\ge n^{-C_0+o(1)}\), the superpolynomial absolute error is negligible relatively, even at \(H\). We conclude that
\[
 \mathbb P\{L>\ell\mid T,\text{revealed good past}\}
   = e^{-\ell/n}(1+o(1))
 \quad(1\le\ell\le H),
 \tag{5}
\]
uniformly, and that the conditional probability of the next excursion not being good is \(O(n^{-C_0+o(1)})\) by taking \(\ell=H\) and applying (2).

## 3. Empirical law and extremes from exchangeability

For every fixed \(k\), (1) and (5) give the following joint estimate at thresholds \(\ell_1,\ldots,\ell_k\), either of order \(n\) or of the form \(\lfloor n(\log d+x_j)\rfloor\) with fixed real \(x_j\):
\[
 \mathbb P\{L_1>\ell_1,\ldots,L_k>\ell_k\}
  =(1+o(1))\exp\!\left(-\sum_{j=1}^k\ell_j/n\right).
 \tag{6}
\]
Here one can take a zero threshold as automatic. To justify iteration, at each completion condition on the full tree and all revealed exits, not on a future path. First restrict to tree degree at most \(B\) and to good excursions at every previous step. For the next event intersecting survival with goodness changes (5) by at most \(O(n^{-C_0+o(1)})\). Both this per-step error and the total probability of any failure before the \(k\)th completion are \(o(n^{-k})\), negligible even when every displayed threshold is at the extreme scale. Taking conditional expectations and multiplying the successive uniform estimates yields (6). In particular, the joint distribution of any fixed number of \(L_j/n\) tends to independent rate-one exponentials.

For the empirical law, apply the first two estimates at \(\ell=\lfloor nx\rfloor\) and exchangeability: the variance of the fraction above \(x\) tends to zero and its expectation to \(e^{-x}\). Convergence at a fixed finite set of continuity thresholds and tightness via a large fixed \(x\) give convergence in probability of the empirical law.

For the extremes, let \(Y_j=L_j/n-\log d\). From (6),
\[
 (d)_k\,\mathbb P\{Y_j>x_j,\ 1\le j\le k\}\ \longrightarrow\ \prod_{j=1}^k e^{-x_j}.
\]
Take differences of tail probabilities to obtain the same mixed factorial-moment limits for the counts in any finite list of disjoint intervals \((a,b]\) and upper rays \((a,\infty)\): a factor \(e^{-a}-e^{-b}\) (or \(e^{-a}\)) for each prescribed point. Exchangeability supplies the factor \((d)_k\), since all factorial choices require distinct excursions. These counts converge jointly to independent Poisson variables. For a direct moment justification, tightness follows from first moments; bounds on every higher factorial moment give uniform integrability of each mixed polynomial along a subsequence. In a subsequential limit the mixed factorial moments factor as declared. Their exponential generating series, by monotone expansion at nonnegative arguments, is \(\exp(\sum_i\lambda_i z_i)\), which identifies the independent Poisson law. The finite interval counts and compact count tightness give vague point-process convergence. The upper-ray count at \(x\) in particular converges to Poisson mean \(e^{-x}\); its zero event proves the Gumbel limit.
