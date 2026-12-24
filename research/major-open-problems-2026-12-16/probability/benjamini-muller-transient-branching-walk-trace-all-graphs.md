# Arbitrary-graph transience of branching-walk traces and the sharp percolation bound

Benjamini–Müller [*On the trace of branching random walks*, Groups Geom. Dyn. **6** (2012), §4.2, Conjecture 4.5, printed p. 244](https://ems.press/content/serial-article-files/29618?nt=1#page=14), first circulated in [2010](https://arxiv.org/abs/1002.2781), ask whether the trace of a transient branching random walk is almost surely transient for simple random walk on general graphs. Their surrounding setup has bounded degree. We prove this for every connected locally finite graph, without unimodularity or a degree bound. More generally, the image of **any** transient locally finite rooted tree under a tree-indexed simple random walk in a graph of spectral radius \(<1\) is almost surely transient. For a transient branching walk of offspring mean \(m>1\) we also prove the optimal uniform bound
\[
 p_c(\operatorname{Tr})\le 1/m \qquad\text{almost surely on survival}.          \tag{1}
\]
The graph \(G\) and its trace are unweighted; \(\operatorname{Tr}\) has precisely the edges crossed by the spatial branching walk. We do not assert transience of the trace of a single walk, nor do we replace the walk testing trace transience by a second branching walk.

**Priority and scope.** Benjamini–Müller [Theorems 3.1–3.2, pp. 236–238](https://ems.press/content/serial-article-files/29618?nt=1#page=6) prove SRW transience and \(p_c<1\) for the trace on unimodular base graphs. Their proof of Theorem 3.1 already uses the pushforward of a genealogical flow, after pruning to bounded edge multiplicities using invariant percolation. The new control below is an exact oriented edge-collision estimate, requiring no pruning of a deterministic tree's flow and no stationarity of the base graph. [Hutchcroft, 2020, Theorems 1.1–1.2](https://arxiv.org/pdf/1910.01018#page=2) resolves different Benjamini–Müller conjectures on ends and nonintersection of two independent branching walks under symmetry hypotheses; it does not give the present arbitrary-graph conclusions. The 2007 Benjamini–Gurel-Gurevich–Lyons conjecture about running another **branching** walk on the trace is instead Benjamini–Müller Conjecture 4.6 in strengthened form and is not asserted here. Targeted searches for the exact Conjecture 4.5 and trace percolation results did not locate the arbitrary-graph theorem or the sharp uniform bound (1).

## 1. An edge-collision estimate without degree control

Write \(d(v)\) for the degree and \(P\) for the nearest-neighbor transition matrix on \(G\). Its norm \(\rho\) on \(\ell^2(V,d)\) is the common return spectral radius. Indeed, diagonal even powers of the self-adjoint operator \(P\) give its vector spectral moments. By irreducibility, comparison using a fixed path to \(o\) and back shows that the diagonal even-moment exponential rate at any vertex is at most that at \(o\). The spectral theorem on the dense span of the coordinate vectors gives the norm claim. In particular
\[
 p^r(v,w)/d(w)\le \rho^r/\sqrt{d(v)d(w)}.
\]
Let \(X,Y\) be independent walks from \(w\), and index the \(i\)-th edge by the transition from time \(i\) to \(i+1\), beginning at index \(0\). By reversibility the probabilities that their \(i,j\) edges agree in the same or opposite directions, respectively, are
\[
 \sum_u\frac{p^i(w,u)p^j(w,u)}{d(u)}
     =\frac{p^{i+j}(w,w)}{d(w)},\qquad
 \sum_{u}\sum_{v\sim u}\frac{p^i(w,u)p^j(w,v)}{d(u)d(v)}
     =\frac{p^{i+j+1}(w,w)}{d(w)}.                                         \tag{2}
\]
These are probabilities of equality as **edges**, not as vertices; the denominators are why no degree bound is needed. Their sum is at most \(2\rho^{i+j}\).

For a single walk, conditional on its \(i\)-th directed edge \(u\to v\), the chance of reusing its undirected edge at step \(j>i\) is
\[
 p^{j-i-1}(v,u)/d(u)+p^{j-i-1}(v,v)/d(v)\le 2\rho^{j-i-1}.                \tag{3}
\]
Assume \(\rho<1\). If two rays of a fixed genealogy share \(L\) initial edges and then separate, their spatial paths have one such common stem and, given its labels, two independent suffixes from the same spatial vertex. This follows because every child transition uses independent randomness, even if different children move to the same vertex. Given the genealogical rays independently of all spatial labels, (2)–(3) give
\[
 \mathbb E_{\rm spatial}\!\left[\sum_e N_e(X)N_e(Y)\right]
 \le \left(1+\frac4{1-\rho}\right)L +\frac6{(1-\rho)^2},                   \tag{4}
\]
where \(N_e\) counts all visits to the undirected edge \(e\). The stem–stem term uses \(L\) diagonal pairs and a summable lag from (3); each of the two stem–suffix terms is at most \(2/(1-\rho)^2\); the suffix–suffix term is at most \(2/(1-\rho)^2\) by (2).

## 2. Finite-energy transport

A transient, locally finite rooted tree carries a finite-energy nonnegative outward unit flow, or equivalently a probability \(\nu\) on its infinite rays with finite
\[
 \sum_{k\ge1}\sum_{|v|=k}\nu([v])^2=\mathbb E_{\nu\otimes\nu}L.
\]
Here \([v]\) is the cylinder of rays through \(v\); the equality follows by summing the probabilities that two independent rays agree through generation \(k\). The equivalence with transience is the standard tree unit-flow criterion. Fix such a \(\nu\) independently of the spatial labels. For each realized embedding set \(I_e=\int N_e(X(\xi))\,\nu(d\xi)\). Tonelli and (4) yield \(\mathbb E_{\rm spatial}\sum_e I_e^2<\infty\).

Take the signed pushforward current \(\theta(u,v)=\int(N_{u\to v}-N_{v\to u})\,d\nu\). On the almost-sure event \(\sum_e I_e^2<\infty\), all these integrals are absolutely convergent, and at each vertex there are finitely many incident edges. For each fixed ray the spatial path eventually leaves every finite set, since \(\rho<1\) and the displayed pointwise bound on \(p^r(v,w)\) is summable for every fixed \(w\). Fubini gives this for \(\nu\)-a.e. ray at almost every spatial embedding. The signed divergences along each such ray telescope to \(1\) at its start and \(0\) elsewhere, which may be integrated at each vertex by absolute convergence. Thus \(\theta\) is a unit flow to infinity on the crossed-edge trace, of energy at most \(\sum_e I_e^2\). Thomson's criterion proves transience.

For a locally transient branching walk with mean \(m>1\), \(m\rho\le1\), hence \(\rho<1\). For completeness, if \(m\rho>1\), choose a generation spacing \(k\) with \(m^k p^k(o,o)>1\). Retain only descendants at \(o\) every \(k\) generations, beginning from a particle at \(o\). This is a supercritical one-type Galton–Watson process, so on its positive-probability survival event the original walk returns to \(o\) infinitely often. This contradicts local transience. The same argument excludes infinite mean. The source assumes no zero offspring (and \(m>1\)); we allow zero offspring, conditioning on genealogical survival.

We give the genealogy input in the stronger form needed below. For every fixed \(p>1/m\), on survival the original tree a.s. has a descendant subtree with ray probability \(\nu\) such that \(\mathbb E_{\nu\otimes\nu}p^{-L}<\infty\). Truncate offspring by keeping at most \(B\) children, choosing \(B\) so the truncated mean \(b\) exceeds \(1/p\). In this bounded Galton–Watson tree the population martingale \(b^{-n}Z_n\) has bounded second moment: the sum of its increment variances is \(\sum_{n\ge0}\operatorname{Var}(\mathrm{offspring})b^{-n-2}<\infty\). Its limit \(W\) has mean one and is positive with positive probability. If \(W_u\) denotes the same limit based at \(u\), then on \(W>0\) the cylinder masses \(b^{-|u|}W_u/W\) are consistent and define \(\nu\). Moreover
\[
 \mathbb E\sum_{k\ge1}p^{-k}\sum_{|u|=k} b^{-2k}W_u^2
       =(\mathbb EW^2)\sum_{k\ge1}(pb)^{-k}<\infty.
\]
The resulting weighted sum of \(\Pr_{\nu^2}(L\ge k)\) bounds \(\mathbb E_{\nu^2}p^{-L}\). On survival of the original tree, \(Z_n\to\infty\) a.s.: with extinction probability \(q\in(0,1)\), the conditional probabilities \(q^{Z_n}\) converge to the extinction indicator; when \(q=0\) the population is nondecreasing and cannot remain forever at a positive finite level since the offspring law is not the point mass at one. Given the original generation \(n\), the independently truncated descendant trees each have the same positive probability of \(W>0\). The conditional chance of no such tree is at most \((1-\Pr(W>0))^{Z_n}\). On survival some vertex therefore admits the desired subtree. This construction uses only the genealogy. Apply §2 to that subtree (conditional on its starting label, its proper descendant labels still use fresh randomness). The full trace contains its transient trace and is connected, so is transient as well. This proves Conjecture 4.5 in its stated regime.

## 3. Quenched percolation with mean-sharp bound

Let \(p>1/m\) and \(p<1\), hence \(p>\rho\). In the selected subtree from §2, condition on two rays having common stem length \(L\). The total number of **distinct** common spatial edges is at most \(L+D\), where \(D\) counts common edges of the two suffixes: any common edge not in the stem is in both suffix traces. If \(D\ge k\), choose one collision pair of indices for each of \(k\) distinct edges. The \(i\)'s are all distinct, as are the \(j\)'s; the sum of the \(k\) values \(i+j\) is at least \(k(k-1)\). Hence one collision has \(i+j\ge k-1\). A union bound in (2) gives, uniformly in the splitting vertex,
\[
 \Pr(D\ge k)\le 2\sum_{i+j\ge k-1}\rho^{i+j}\le C_\rho(k+1)\rho^{k-1}.
\]
Thus \(\mathbb E p^{-D}\le C_{\rho,p}<\infty\). Integrate over the independently sampled \(\nu\)-rays and use §2: for almost every spatial embedding the quantity
\[
 M=\iint p^{-|\mathcal E(\xi)\cap\mathcal E(\eta)|}\,\nu(d\xi)\nu(d\eta)
\]
is finite, with \(\mathcal E(\xi)\) the undirected edge set of the full spatial ray. All statements are conditional on that embedding from now on.

Percolate its trace with independent open-edge probability \(p\). For each \(r\), let \(A_r(\xi)\) be the finite set of distinct edges up to the first exit of the spatial ray from the ambient radius-\(r\) ball about the subtree start. This is defined for \(\nu\)-a.e. ray by the same escape argument as in §2. The random variable
\[
 Z_r=\int p^{-|A_r(\xi)|}\mathbf 1\{A_r(\xi)\ \text{all open}\}\,\nu(d\xi)
\]
has conditional mean one and second moment at most \(M\), since the ratio for each pair of finite edge sets is \(p^{-|A_r(\xi)\cap A_r(\eta)|}\). Hence with conditional probability at least \(1/M\) there is an open path from the start to outside radius \(r\). These exit events decrease with \(r\); their intersection is an infinite open component, since ambient balls are finite. The selected subtree trace is contained in the original trace, so the latter also percolates with positive conditional probability. Apply this for countably many rational \(p\downarrow1/m\) to obtain (1). No statement about critical percolation at \(p=1/m\) is needed.

## 4. Sharpness: one spherically symmetric tree attains the bound

Fix any supercritical offspring law of finite mean \(m\). Construct a locally finite rooted tree with degree \(d_j\) at depth \(j\ge1\), with \(d_j\to\infty\) and \(1/d_j\le\epsilon_0\) for all \(j\). Choose \(\epsilon_0<1/2\) so \(2m\sqrt{\epsilon_0(1-\epsilon_0)}<1\). Let \(R_n\) be the radial chain of a spatial SRW. Its inward probability is at most \(\epsilon_0\) globally (zero at the root). Put \(a=\sqrt{\epsilon_0/(1-\epsilon_0)}\) and \(c=2\sqrt{\epsilon_0(1-\epsilon_0)}\). Since \(\mathbb E_j a^{R_1-j}\le c\),
\[
 \mathbb E_i a^{R_n-i}\le c^n,\qquad
 G_m(i,j):=\sum_{n\ge0}m^n\Pr_i(R_n=j)\le a^{\,i-j}/(1-mc).
\]
In particular the branching walk is locally transient by the many-to-one identity, and \(G_m(j,j)\) is uniformly bounded.

Fix a percolation parameter \(p<1/m\). Choose \(\epsilon>0\) small and \(J\ge1\) large so that inward probabilities above and at level \(J\) are at most \(\epsilon\), and the larger root \(z=z_\epsilon\) of
\[
 m((1-\epsilon)z+\epsilon/z)=1
\]
satisfies \(p<z<1\). This is possible because \(z_\epsilon\to1/m\). For \(r>J\), the process \(m^n z^{R_n-J}\) stopped upon hitting \(J-1\) or \(r\) is a nonnegative supermartingale starting from \(J\), so
\(\mathbb E_J[m^{\tau_r};\tau_r<\tau_{J-1}]\le z^{-(r-J)}\). For a trajectory from \(0\) first reaching \(r\), its last level-\(J\) visit before that first hit is followed by a segment reaching \(r\) before \(J-1\). Sum over all possible such level-\(J\) visits, using the Markov property and nonnegative weights. This bounds the weighted first-hitting expectation from \(0\) by \(G_m(0,J)z^{-(r-J)}\). Decomposing all visits to \(r\) at its first hit then gives \(G_m(0,r)\le G_m(0,J)z^{-(r-J)}G_m(r,r)\).

Each distinct visited vertex at depth \(r\) can be reached from the root of the trace by just its unique ambient tree path of \(r\) edges, all of which must be open. The expected number of visited vertices at that depth is at most the expected total number of particles ever there, namely \(G_m(0,r)\). By independence of edge percolation, the joint probability of an open connection to depth \(r\) in the trace is at most \(p^r G_m(0,r)=O((p/z)^r)\), tending to zero. Fubini gives no infinite open cluster containing the root for a.e. trace. For \(p>0\) on any connected graph, the existence of an infinite open component with positive probability implies positive probability that the root lies in one, by opening a fixed finite connecting path and finite energy of Bernoulli percolation. Thus \(p_c\ge1/m\) a.s. by countably many \(p\uparrow1/m\), proving equality on survival.
