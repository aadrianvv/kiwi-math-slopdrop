# Sharp order and exponential upper tails for Lyons's toroidal cycle core

Let \(T_n\) be the uniform spanning tree of the nearest-neighbor \(n\times n\) square torus, let \(Q_n\) be the spanning subgraph of its *dual* consisting of edges not crossing \(T_n\), and let \(L_n\) count the edges of \(Q_n\) in at least one cycle. The square torus is self-dual, so this is the edge count of the upper determinantal law \(\mathbf P^1\) in [Lyons, *Random Complexes and \(\ell^2\)-Betti Numbers*, 2009, after Figure 1](https://rdlyons.pages.iu.edu/pdf/betti.pdf#page=9).

**Theorem.** There are absolute \(0<c<C<\infty\) such that for \(n\ge3\),
\[
 c n^{5/4}\le \mathbb E L_n\le C n^{5/4},
 \qquad \sup_{n\ge3}\mathbb E\exp(c L_n/n^{5/4})\le C.
\]
Moreover,
\[
 \lim_{b\downarrow0}\limsup_{n\to\infty}\mathbb P\{L_n\le b n^{5/4}\}=0 .
\]
Thus all distributional subsequential limits of \(L_n/n^{5/4}\) are positive and have uniformly integrable moments of every fixed order. The theorem proves the sharp order in Lyons's conjecture, **not** convergence of the ratio of expectations or its conjectured single asymptotic constant.

## 1. A local product comparison

Identify signed primal and dual edge spaces by crossing edges, using compatible orientations. The transfer-current kernel of \(T_n\) is the orthogonal projection onto the primal cut space. Consequently \(Q_n\) is determinantal with orthogonal projection kernel \(K=P_{B^\perp}\), where \(B\) is the span of the boundaries of dual faces: the primal vertex stars map to those boundaries. This is exactly the cotree identification in Lyons's torus example.

Let \(D_1,\ldots,D_j\) be lattice graphs inside pairwise disjoint embedded topological disks of the torus, with each \(D_i\) connected. Let \(E_D\) be the union of their edge sets. If \(Z_i\) is the graph cycle space of \(D_i\), then each local cycle has zero homology on the torus and hence, by cellular homology, its signed edge chain lies in \(B\). Thus the compression \(K_D\) of \(K\) to \(E_D\) is a positive contraction that annihilates \(Z=\bigoplus_i Z_i\). In particular
\[
 0\le K_D\le P_{Z^\perp}=\bigoplus_i P_{Z_i^\perp}.
\]
Every block \(P_{Z_i^\perp}\) is the free uniform spanning tree kernel of \(D_i\). The block diagonal determinantal law is a product of independent free USTs. Stochastic domination for determinantal contractions applies; the two contractions commute here since \(K_D P_{Z^\perp}=P_{Z^\perp} K_D=K_D\), so even the original [Lyons 2003 Theorem 8.1](https://www.numdam.org/item/10.1007/s10240-003-0016-0.pdf#page=32) suffices. Restrictions of a determinantal set have compressed kernels. We obtain domination on **every increasing event of the joint edge configuration** in these disks, not just separate marginal domination.

Also a fixed homologically trivial simple dual cycle cannot be contained in \(Q_n\): its signed cycle vector is a nonzero kernel vector of the marginal matrix on its own edges, and the probability of including all those edges is the determinant of that matrix. The finitely many simple cycles may be considered simultaneously. At least one simple cycle exists in \(Q_n\), since it has \(n^2\) vertices and \(n^2+1\) edges. All its simple cycles are therefore homologically nontrivial almost surely.

## 2. Local arm cost and the upper tail

For a lattice disk \(D=B(x,R)\) in lattice units, with \(x\) a lattice vertex, and an edge \(e\) incident to \(x\), let the event of interest be an occupied simple path through \(e\) that reaches the graph boundary of \(D\) on both sides of \(e\). For a free UST on \(D\), its probability is at most
\[
 C_0(1+R)^{-3/4}.                                                     \tag{1}
\]
Indeed, for large \(R\) it implies a single UST branch crossing twice between a fixed inner radius (say 10) and radius \(\lfloor R/2\rfloor\). This is the event \(A_0\) explicitly defined and bounded in the **proof** of [Benoist–Dumaz–Werner, *Near-critical spanning forests and renormalization*, §4.2, Lemma 10](https://arxiv.org/pdf/1503.08093#page=21). The proof bounds \(A_0(L,N)\) by \(C(L/N)^{3/4}\), using their Result D, not merely the exponent up to \(o(1)\). The radius \(\lfloor R/2\rfloor\) avoids any difference between graph and geometric disk boundaries. The bound for bounded \(R\) is made trivial by changing \(C_0\).

If the edge \(e\) lies on a cycle of \(Q_n\) and \(D\) is embedded as a disk, the cycle cannot be contained in \(D\). Its maximal consecutive segment inside \(D\) containing \(e\) is a proper simple subpath of the cycle, with two distinct endpoints on the graph boundary. It gives exactly the increasing event used in (1). A single disk of radius \(\lfloor n/10\rfloor\), (1), and §1 already give \(\mathbb P\{e\text{ is a core edge}\}\le C n^{-3/4}\).

Here is a joint estimate, including repeated edges. For a tuple \(e_1,\ldots,e_k\), \(k\ge2\), choose the anchor \(x_i\) of \(e_i\) to be its initial vertex when oriented in the positive coordinate direction. Let \(d_n\) be Euclidean torus distance in lattice units, and put \(r_i=\min_{\ell\ne i}d_n(x_i,x_\ell)\). For all useful large \(r_i\), take the disk of radius \(\lfloor r_i/5\rfloor\) about \(x_i\), omitting bounded \(r_i\). These disks are pairwise disjoint since \(r_i,r_\ell\le d_n(x_i,x_\ell)\), and are embedded since the maximal torus distance is at most \(n/\sqrt2\). By §1, (1), and the cycle restriction just established,
\[
 \mathbb P(e_1,\ldots,e_k\text{ all core edges})
     \le C_1^k\prod_{i=1}^k (1+r_i)^{-3/4}.                           \tag{2}
\]
The bounded \(r_i\) factors can be paid for by \(C_1\); in particular repeated anchors cause no problem.

For completeness the sum of (2) has a uniform factorial-type bound. Write \(w(x)=(1+d_n(0,x))^{-3/4}\). A lattice annular count gives \(\sum_x w(x)\le C_2 n^{5/4}\) and \(\sum_x w(x)^2\le C_2 n^{1/2}\). For every tuple take any nearest-neighbor map \(f:[k]\to[k]\) with \(f(i)\ne i\). After summation it is upper bounded by the sum over all \((k-1)^k\) maps of the product \(\prod_i w(x_i-x_{f(i)})\), with the nearest-neighbor property dropped inside each summand. Each weak component of a functional digraph consists of a directed cycle of length at least two and trees directed toward it. Sum out each non-cycle vertex leaf-first at cost \(\sum w\). On a cycle of length \(h\ge2\), sum out one vertex by Cauchy–Schwarz at cost at most \(\sum w^2\), uniformly in the adjacent vertices (for \(h=2\) they are the same vertex). The remaining graph is a path of \(h-2\) edges; sum it at cost at most \(n^2(\sum w)^{h-2}\). Thus the cycle cost is at most
\[
 C_2^{h-1} n^{2+1/2+(5/4)(h-2)}=C_2^{h-1} n^{5h/4}.
\]
There are two edge orientations to choose at each anchor, so all factors combine to \(\mathbb E L_n^k\le (C_3 k)^k n^{5k/4}\). The one-edge bound covers \(k=1\). Since \(k!\ge(k/e)^k\), the exponential bound follows by the power series with a sufficiently small uniform \(c\).

## 3. Macroscopic local paths cannot be too short

Let \(D\) be a fixed planar disk and \(\mathcal T_\delta\) the free UST on the nearest-neighbor induced \(\delta\mathbb Z^2\) graph in \(D\). For every \(r>0\),
\[
 \lim_{b\downarrow0}\limsup_{\delta\downarrow0}\mathbb P\left\{
 \begin{array}{c}
  \mathcal T_\delta\text{ contains a path with endpoints at distance at least }r\\[-2pt]
  \text{and at most }b\,\delta^{-5/4}\text{ edges}
 \end{array}\right\}=0 .                                              \tag{3}
\]
Here the endpoints can be selected after seeing the whole tree. To prove it, choose any \(\epsilon\in(0,r/4)\). The discrete trunk-finiteness theorem in [Schramm, Theorem 10.2 and Theorem 11.1(i)](https://arxiv.org/pdf/math/9904022#page=57), in the exact induced-disk form [Benoist–Dumaz–Werner, Result B](https://arxiv.org/pdf/1503.08093#page=9), supplies a sufficiently fine finite deterministic net in \(D\), approximated by lattice vertices, such that the subtree it spans contains the \(\epsilon\)-trunk with probability at least \(1-\epsilon\) for all small \(\delta\). One first chooses a finer-than-required net of fixed points strictly in \(D\), possible because \(D\) is bounded, so approximating each by a vertex preserves the required net property. The trunk contains the closed middle arc between the first point at distance \(\epsilon\) from the start and the last point at distance \(\epsilon\) from the end of every path with endpoints more than \(2\epsilon\) apart; see [Schramm's definition before Theorem 10.2](https://arxiv.org/pdf/math/9904022#page=42). Equivalently, Result B gives a middle arc with each discarded end having displacement at most \(\epsilon\).

Choose one root among the net vertices and express the spanning subtree as the union of the finitely many paths to that root. In a tree the intersection of any two embedded arcs is a connected arc or empty. If a middle arc with endpoints separated by at least \(r-2\epsilon\) lies in a union of \(M\) root paths, the \(M\) intersection intervals cover it. A chain of overlapping intervals covers from start to end, and partitioning successively at points in the overlaps gives at most \(M\) subarcs each contained in one root path. By the triangle inequality at least one such subarc has endpoint displacement at least \((r-2\epsilon)/M\). Its scaled time is no more than that of the original path.

For each of the fixed finite collection of root paths, the natural-clock convergence of [Benoist–Dumaz–Werner, Appendix A, Proposition 14](https://arxiv.org/pdf/1503.08093#page=26) implies tightness in the topology of continuous curves run at time equal to a constant times \(\delta^{5/4}\) per edge (and extended constantly after the terminal time). Their Appendix A.1 uses the component of the induced lattice graph in the domain, which is the whole induced graph for a disk centered at a lattice site. In particular the probability that any one of the \(M\) paths makes a displacement at least \((r-2\epsilon)/M\) in natural time at most \(b\) tends to zero in the iterated upper limit \(b\downarrow0,\delta\downarrow0\), by compact-set uniform moduli of continuity. The same deduction works on a sufficiently long fixed time interval by tightness of total durations. The linear interpolation needed at nonvertex cutoff points costs at most two additional edges and does not affect the iterated limit. The exceptional probability \(\epsilon\) can be arbitrarily small, proving (3).

## 4. The lower bound on the torus

Identify the torus with \(\mathbb R^2/\mathbb Z^2\) at mesh \(\delta=1/n\), and choose an absolute small \(r>0\), for example \(1/100\). Choose finitely many deterministic centers whose radius-\(r/4\) disks cover the torus; replace the centers by nearest dual lattice vertices. For small \(\delta\), their radius-\(r/2\) disks still cover it. Each radius-\(4r\) disk is embedded and, when centered at its lattice vertex, is a translate of the same fixed disk discretization in (3).

Take any simple cycle of \(Q_n\), which exists and is homologically nontrivial by §1. Choose a center whose radius-\(r/2\) disk contains one vertex of the cycle. The cycle exits the radius-\(2r\) disk about that center. From that vertex to the first exit vertex in either orientation, its path stays in the radius-\(3r\) disk for \(\delta<r\), has endpoint displacement at least \(r\), and uses at most \(L_n\) edges. The existence of such a short path in the radius-\(4r\) graph is an increasing edge event. By §1 it is dominated by that same event in the free UST of that disk. Sum (3) over the finite cover to obtain the asserted lower-tail limit. In particular, some fixed \(b>0\) makes \(\mathbb P(L_n>b n^{5/4})\ge 1/2\) for all large \(n\), proving the lower expectation bound.

## Scope and sources

The sharp lattice double-crossing input and the free-tree natural parametrization are theorems of Benoist–Dumaz–Werner (2020), using respectively sharp LERW escape estimates and Lawler–Viklund natural-time convergence. [Schramm (2006), Problem 6.2](https://arxiv.org/pdf/math/0602151#page=24) attributes the toroidal cotree question to Lyons and separately asks about the homotopy-class distribution. Kenyon's 2000 planar LERW exponent is cited in Lyons's original question. The new step is the local product domination of the toroidal upper determinantal law, applied to core length and short-path events; neither it nor the asserted cotree bounds are inputs about an ordinary planar LERW. A toroidal cycle-rooted spanning forest is also a different law: its components have one cycle each, unlike a toroidal cotree with total cycle rank at least two. For related scaling laws in that distinct setting see [Kenyon, *Spanning forests and the vector bundle Laplacian*](https://projecteuclid.org/journals/annals-of-probability/volume-39/issue-5/Spanning-forests-and-the-vector-bundle-Laplacian/10.1214/10-AOP596.pdf) and [Berestycki–Laslier–Ray, *Dimers on Riemann surfaces I: Temperleyan forests*](https://arxiv.org/abs/2207.09875). No convergence of the toroidal cotree itself, no limit constant, and no conformal-invariance statement for its unsigned homology are asserted here.
