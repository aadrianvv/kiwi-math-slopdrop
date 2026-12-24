# An exact connectivity threshold for randomized near-neighbor graphs

In the [2017 preprint, §5 p.18](https://arxiv.org/pdf/1711.04712#page=18) and the [2020 published paper, §1.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC7480951/), Linderman–Mishne–Jaffe–Kluger–Steinerberger ask whether independently choosing **exactly** \(c_1\log\log n\) of each point's \(c_2\log n\) nearest neighbors produces a connected graph with high probability. The answer is no for all positive fixed \(c_1,c_2\). For sufficiently large \(c_2\), the actual threshold is asymptotic to \(\sqrt{2\log n/\log\log n}\). More generally we derive the threshold throughout a subpolynomial candidate-neighborhood range.

The prior [Broutin–Devroye–Fraiman–Lugosi Bluetooth theorem](https://arxiv.org/abs/1103.0351) has the same \(\sqrt2\) constant and the isolated-clique obstruction when candidate neighborhoods are **all points within a common radius** and \(nr^d\asymp\log n\). It is not a fixed-number nearest-neighbor theorem; the random denominators and eligible neighbors differ. Its Theorem 2 gives the lower threshold in a much wider radius regime. The component estimate below also gives the matching upper threshold for that radius model whenever \(nr^d=n^{o(1)}\) and \(nr^d\ge C_d\log n\), including the regimes beyond the earlier sharp upper theorem. The present question is a geometric analogue, not the original 1935 nongeometric Ulam problem. Neither result contradicts the giant-component result for independent Bernoulli retention in the paper posing it.

Let \(G_n(k,l)\) be built on \(n\) i.i.d. uniform points in \([0,1]^d\). Independently at each vertex choose a uniform \(l\)-subset of its \(k\) nearest other vertices; put an undirected edge whenever either endpoint chooses the other. Suppose \(k=n^{o(1)}\) and \(k\ge c\log n\) for any fixed \(c>0\). Put
\[
 b_n=\log k-\tfrac12\log\log n,\qquad
 a_n=\sqrt{\log n/b_n}.
\]
For every fixed \(0<\epsilon<1\), if \(l\le(1-\epsilon)a_n\) the graph is disconnected with probability tending to one. If \(k\ge C_d\log n\) for a sufficiently large dimensional constant and \(l\ge(1+\epsilon)a_n\), it is connected with probability tending to one. The same results hold for a Poisson sample of mean \(n\). In particular when \(k=\log^{\lambda+o(1)}n\) with finite \(\lambda\ge1\) (and suitable \(k/\log n\) for the upper result), the leading constant is \((\lambda-\tfrac12)^{-1/2}\) in units of \(\sqrt{\log n/\log\log n}\). We make no upper claim when the candidate graph itself is close to its critical connectivity coefficient.

## 1. Independent isolated-clique witnesses

Couple the choices at varying \(l\) by using initial segments of independent uniform candidate-list orderings, so it suffices to take \(l=\lfloor(1-\epsilon)a_n\rfloor\) here. Use a rate-one Poisson process on the cube of volume \(n\), equivalent by scaling to the unit cube model. Let \(r=(Lk)^{1/d}\) with a large fixed dimensional constant \(L\). There are \(\Omega(n/k)\) disjoint interior test balls of radius \(20r\).

In one such ball centered at \(z\), require exactly \(m=l+1\) points in \(B(z,1)\) and none in \(B(z,3)\setminus B(z,1)\). This costs \(\exp[-O(m\log(m+1))]\). These are the cluster points; each sees all the other cluster points on its list of \(k\). Also require \(k+1\) or more points in every one of finitely many directional guard balls of radius \(r/8\) centered at \(z+4r e\), for a fine fixed directional net \(\{e\}\). Choose the net so for each unit \(u\) one guard ball lies within distance \(r/2\) of \(z+4r u\). Require at most \(Ck\) total points within the whole test ball. Given the cluster event, these last requirements hold with probability \(1-e^{-\Omega(k)}\), by Poisson concentration, \(L\) large, and \(m=o(k)\). The guard balls need not be mutually disjoint.

For any \(y\) with \(|y-z|\ge6r\), the directional guard supplies at least \(k\) points closer to \(y\) than every cluster point: the guard point distance is at most \(|y-z|-4r+r/2\), whereas a cluster point is at least \(|y-z|-1\). If \(|y-z|<6r\), one guard ball provides \(k\) other eligible points within \(11r\), so its entire candidate list is determined inside the \(20r\) test ball. Thus isolation of the cluster can be certified wholly inside each test ball, on both incoming and outgoing choices.

The probability that every cluster point chooses just the other \(l\) cluster points is exactly \(\binom{k}{l}^{-m}\). Each of the at most \(Ck\) outside points within \(6r\) has at most \(m\) cluster points in its list and avoids them with probability at least \(\binom{k-m}{l}/\binom{k}{l}\ge e^{-C ml/k}\). The choices are independent conditional on the geometry. A test succeeds with probability at least
\[
 \exp[-m l\log(k/l)-O(l^2+l\log(l+1))].
\]
Since \(b_n\to\infty\), \(b_n=o(\log n)\), and \(\log(k/l)=(1+o(1))b_n\), this is at least \(n^{-(1-\epsilon)^2-o(1)}\). The independent tests give an isolated clique with failure probability at most \(\exp(-n^{c_\epsilon})\) for large \(n\). It is a proper component by the guards. Conditioning the Poisson process on exactly \(n\) points costs only a factor \(O(\sqrt n)\) in the failure bound. This proves the literal negative answer (also for arbitrarily small fixed \(c_2>0\)) and the lower threshold.

## 2. Local large components, joined without conditioning the choices

Take \(l=\lceil(1+\epsilon)a_n\rceil\) by monotonicity. Tile \([0,1]^d\) by equal cubes of side \(h=1/q\) with \(q=\lfloor(n/(\eta k))^{1/d}\rfloor\) and a sufficiently small fixed \(\eta=\eta_d>0\). With probability tending to one their occupancies \(m_i\) lie between \(\eta k/2\) and \(2\eta k\), by Chernoff and a union bound, using \(k\ge C_d\log n\); this works identically for the fixed-size and the Poisson sample. Henceforth condition on the positions with these bounds.

Every pair of vertices in the same or face-adjacent cells are in each other's candidate lists: their distance is at most \(2\sqrt d\,h\), a ball that meets only a fixed number of cells, whose total occupancy is less than \(k\) by choice of \(\eta\). Every candidate list stays in a fixed cell neighborhood of its owner: enough contiguous cells in one coordinate direction (inside the cube even at its boundary) contain more than \(k\) vertices within a fixed multiple of \(h\) by the lower count. Enlarge the neighbor index radius to one common integer \(J\). The resulting symmetric cell-neighbor relation, including the cell itself, contains the available transitions and has at most \(B\) neighbors per cell. All constants here depend only on \(d\) and the chosen \(\eta\).

For a fixed cut of \(s\le m_i/2\) points in cell \(i\), absence of even a selection from the \(s\) points to the others costs at most \(e^{-c_0 l s}\), because each source has \(m_i-s\ge c k\) eligible targets across the cut and samples without replacement. Choose
\[
 u=\left\lceil A\max\{(\log n)/l,\ k e^{-c_0 l/2}\}\right\rceil
\]
with \(A\) large. Then \(u=o(k)\) and \(\binom{m_i}{s}e^{-c_0 l s}\le e^{-c_0 l s/2}\) for \(s\ge u\), since \(\log(e m_i/u)\le c_0 l/2\). The sum from \(s=u\) through \(m_i/2\) is \(O(n^{-3})\). Thus every cell's induced graph has a component of size \(>m_i-u\) with high probability: otherwise there is a cut of size in \([u,m_i/2]\), by taking a component in that range, the complement of a larger component, or greedily grouping smaller components until reaching \(u\). Any two subsets of sizes at least half the occupancies in face-adjacent cells have an edge between them with high probability, simultaneously: a fixed pair has failure probability \(e^{-\Omega(l k)}\), and there are at most \(2^{O(k)}\) choices per pair of cells and \(O(n)\) cell pairs. Consequently the large cell components join into one component. Any different component then occupies at most \(u\) vertices in each cell. The next step does not condition on this random success event when estimating closure probabilities.

## 3. Count all residual components jointly by their cell occupancies

For any other component of size \(s\ge l+1\), its occupied cells form a connected set for the \(J\)-neighbor relation. (The minimum size is because every vertex chooses \(l\) distinct others.) If \(s_i>0\) is its occupancy in its cell and \(t_i=\sum_{j\sim i}s_j\), then each vertex in cell \(i\) has at most \(t_i\) choices in the purported component. In particular
\[
   t_i\le \min(s,Bu),\qquad \sum_{i:s_i>0}t_i\le Bs .
\]
For a fixed connected set of cells and occupancies, there are at most \(\prod_i(e m_i/s_i)^{s_i}\) actual vertex sets. Their probabilities of all choices remaining internal are at most \(\prod_i (t_i/k)^{l s_i}\). Multiplying these and using
\[
 \sum_i s_i\log(t_i/s_i)\le s\log B
\]
by Jensen gives the combined bound \([C(\min(s,Bu)/k)^{l-1}]^s\). The number of connected sets of \(j\) cells is at most \(M B^{2(j-1)}\), \(M=O(n/k)\) the cell count (encode a rooted tree traversal); the number of positive \(j\)-part compositions of \(s\) is at most \(2^s\). Therefore the required union bound is at most
\[
 M\sum_{s\ge l+1}
 \exp\left[-s\big((l-1)\log(k/\min(s,Bu))-C_1 l\big)\right].             \tag{2}
\]
The term \(C_1l\) may in fact be taken constant for exact lists of size \(k\); the larger error also covers the radius model below. This union bound is unconditional in the choices at the fixed positions, so no independence from cell-component events was asserted.

For \(s\le Bu\), the derivative of the positive penalty inside the negative exponential (including the factor \(s\)) is \((l-1)(\log(k/s)-1)-C_1l\). For \(s\ge Bu\) it is \((l-1)\log(k/Bu)-C_1l\). Both tend uniformly to \(+\infty\) since \(u=o(k)\) and \(l\to\infty\). Thus the first term controls the sum up to a bounded factor. At \(s=l+1\), one has \(s<Bu\) for large \(n\), and its penalty is \(((1+\epsilon)^2+o(1))\log n\), since \(\log(k/(l+1))\sim b_n\) and \(l^2=o(\log n)\). This makes (2) vanish and proves connectivity.

## 4. Fixed-radius comparison

The same upper proof applies to the Bluetooth model selecting a uniform \(l\)-subset of the points within a common radius \(r_n\), with \(k=nr_n^d\), \(k\ge C_d\log n\), \(\log k=o(\log n)\). On the same cell count event, choose \(\eta\) so adjacent-cell pairs are within \(r_n\), every candidate is in a fixed cell neighborhood, and every candidate list has size between \(c k\) and \(C k\). The cut and adjacent-component bounds use only these properties. In §3 replace \(t_i/k\) by \(C t_i/k\), which is precisely absorbed by \(C_1l\) in (2). Broutin–Devroye–Fraiman–Lugosi [Theorem 2](https://luc.devroye.org/Broutin%2BDevroye%2BFraiman%2BLugosi-BluetoothGraphs-2012.pdf#page=4) gives the matching lower bound: for \(\lambda=\lim\log k/\log\log n\in[1,\infty]\) their threshold factor \(\lambda/(\lambda-1/2)\) in units of \(\log n/\log k\) agrees with \(a_n^2\); arbitrary sequences are handled by passing to subsequences in this extended range. This radius-model statement is distinct from the fixed-\(k\) question above; in its logarithmic \(k\) regime both sides are their Theorem 1.