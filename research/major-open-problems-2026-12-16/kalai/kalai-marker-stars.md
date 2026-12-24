# Marker stars for Kalai's inequality, without a degree-versus-order threshold

Let \(G\) be a connected simple graph on \(n\) vertices of minimum degree \(\delta\), maximum degree \(\Delta\ge2\). Put
\[
 q(t)=(1+t/2)(2/3)^t=\Pr\{\operatorname{Bin}(t,1/3)\le1\}.
\]
Suppose \(S\) is a set of vertices at pairwise graph distance at least five. For every \(v\in S\), require
\[
 |N(u)\setminus N[v]|\ge t\qquad (u\in B(v,2)\setminus\{v\}).
\]
Here \(N[v]=N(v)\cup\{v\}\), \(B(v,r)\) is a closed graph-distance ball, and \(0\le t\le\delta\). If \(q(t)\le 1/(8\Delta^4)\), then the number \(s\) of nonempty faces including the whole Lipschitz potential polytope, equivalently of its polar the symmetric edge polytope, satisfies
\[
 \boxed{\quad s\ \ge\ 3^n \exp\left[\left(\log(5/3)-4(1+\Delta^2)q(t)\right)|S|-4nq(\delta)\right].\quad}
\]
In particular, \( |S|\ge16nq(\delta)\) implies \(s>3^n\), strictly more than Kalai's \(3^{n-1}\). There is no bipartiteness, minor or upper order restriction.

**Corollaries.** Call a vertex admissible if it has the displayed private-neighbor margin \(t\). A greedy distance-five packing works whenever the proportion of admissible vertices is at least \(16(1+\Delta^4)q(\delta)\), since \(|B(v,4)|\le 1+\Delta^4\). Thus the theorem applies to all regular graphs of degree \(d\ge64\) and girth at least five: take \(t=d-1\) (adjacent vertices have no common neighbor, nonadjacent ones have at most one). For numerical verification, at \(d=64\) one has \(8d^4q(d-1)<1\) and \(16(1+d^4)q(d)<1\); both expressions decrease thereafter since their successive ratios are bounded by \((65/64)^5(2/3)<1\). More generally when \(\Delta\ge10\), a private-neighbor margin \(\lceil24\log\Delta\rceil\le\delta\) suffices for the bound on \(q(t)\); the required admissible proportion is given by the same exact bound above. In particular only an exponentially small fraction in \(\delta\) of admissible vertices is needed if \(\Delta\) is polynomial in \(\delta\).

## 1. A face code larger than the ternary cube

Take independent uniform random choices on the disjoint blocks \(N[v]\), \(v\in S\), and on all remaining singleton vertices. A singleton has the three ordinary symbols \(+,0,-\). For a block with center \(v\) and \(d\) neighbors choose uniformly from the following *disjoint* set of words:

* \(3^{d+1}\) ordinary ternary words;
* for each sign \(\sigma\in\{+1,-1\}\), \(3^d\) marked words with center special of sign \(\sigma\) and each neighbor independently chosen from ordinary \(\sigma\), ordinary zero, and marked zero.

The uniform sample space therefore has size \(3^n(5/3)^{|S|}\). A word is good if every ordinary nonzero has at least two ordinary neighbors of the opposite sign, and every special center has at least two marked-zero neighbors. These tests are on the final symbols; the marked zeros remain distinct symbols.

Write the Lipschitz potentials in a good word as follows:

* ordinary nonzero of sign \(\sigma\): \(\sigma/2\);
* ordinary zero: 0;
* special center of sign \(\sigma\): \(3\sigma/4\);
* marked zero in that block: \(-\sigma/4\).

They are feasible. Edges not incident to special centers can be tight only between opposite ordinary nonzeros. At a special center its neighbors are of the three allowed types, and precisely the edges to its marked zeros are tight. Thus the active edge graph, oriented from smaller to larger potential, consists of isolated ordinary zeros, ordinary nonzero components of minimum degree at least two, and disjoint special stars (one center of degree at least two with all neighbors leaves). The stars are recognizable because they are the only components containing leaves. Their centers and signs, their marked zeros, and all ordinary signs are recovered from the oriented graph. This recovers the word exactly. The oriented tight-edge set identifies the unique relative-interior face of the Lipschitz polytope containing the point, so good words inject into nonempty faces.

## 2. Paying for forbidden words

Let \(A_u\) be failure of the goodness test at vertex \(u\). For a center, conditional on its mode, the count tested when a test is necessary has law \(\operatorname{Bin}(\deg u,1/3)\), also conditioning on the center sign in ordinary mode. For \(u\notin B(S,2)\) this same bound applies, since all its neighbors are singleton blocks. For \(u\in B(v,2)\setminus\{v\}\), condition on the center block if needed and on the symbol of \(u\). At least \(t\) neighbors of \(u\) are independent ordinary singleton blocks: the margin removes \(N[v]\), and a neighbor in a different center block would put the two centers at distance at most four. The count from these neighbors alone suffices. Thus
\[
 \Pr(A_u)\le p_u=\begin{cases}
 q(t)&u\in B(S,2),\\
 q(\delta)&u\notin B(S,2).
 \end{cases}
\]
Since each event reads only blocks meeting \(N[u]\), events at distance greater than four share no block. The dependency degree is at most \(\Delta^4\), by breadth-first counting. Set \(a_u=2p_u\). Then
\[
 a_u\prod_{w\sim_{\rm dep}u}(1-a_w)\ge 2p_u(1-2\Delta^4 q(t))\ge p_u.
\]
The asymmetric Lovász local lemma gives \(\Pr(\text{good})\ge\prod_u(1-a_u)\). For completeness, the usual proof bounds \(\Pr(A_u\mid\bigcap_{i\in I}\overline A_i)\le a_u\) by induction on \(|I|\): keep only the nonneighbors in the conditioning numerator, using independence, and bound the conditional probability of avoiding the neighbors in the denominator below by the product of their \(1-a_i\) by the smaller cases. The chain rule gives the claimed product and positive denominators.

Now \(a_u\le1/2\) and
\[
 \log\Pr(\text{good})\ge-4\sum_u p_u
 \ge-4nq(\delta)-4(1+\Delta^2)|S|q(t),
\]
using \(|B(v,2)|\le1+\Delta^2\). Multiplying by the sample-space cardinality proves the estimate. The coefficient of \(|S|\) exceeds \(1/4\), since \(\log(5/3)>1/2\) and \((1+\Delta^2)/(2\Delta^4)<1/4\) for \(\Delta\ge2\), proving the strict corollary.

This is a sufficient condition for graphical polytopes. It does not assert a result for all graphs of large minimum degree: large clusters with nearly coincident neighborhoods can violate the margin. Unlike a one-step ternary union bound, the gain from the stars accumulates linearly in the number of packed centers, so the order of the graph need not be bounded in terms of its degree.

The [ternary colouring and edge-gluing methods](kalai-symmetric-edge-glue.md) and the [series-parallel theorem](kalai-sp-all.md) cover other classes. [Mori–Mori–Ohsugi](https://arxiv.org/abs/2612.21463) study facets rather than the total number of faces. A targeted search did not locate the girth-and-degree case proved here; priority remains provisional.
