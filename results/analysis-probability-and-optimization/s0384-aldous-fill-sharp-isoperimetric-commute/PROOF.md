# Sharp commute times under unnormalized edge expansion on simple regular graphs

Research draft, not externally peer reviewed.

[Aldous–Fill, Open Problem 6.20, §6.5 (chapter dated 1994)](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch6.S5.html), asks for a uniform linear maximal mean commute-time bound on regular \(n\)-vertex graphs under the *unnormalized* edge condition \(|\partial_E A|\ge\delta |A|^\gamma\) for \(1/2<\gamma<1\) and all \(|A|\le n/2\). No degree limit is printed. [Benjamini–Kozma, arXiv:math/0212322, Theorem 2.1 and §3.1](https://arxiv.org/html/math/0212322v2#S3.SS1), already prove the intended bounded-degree statement and point out the unrestricted negative answer (an explicit multigraph, and the observation that simple examples are also possible). [Sauerwald–Zanetti (2019), §4](https://arxiv.org/pdf/1903.01342) give the bounded-degree result for dynamic graphs. [Huang–Liao–Tang (October 2026)](https://arxiv.org/abs/2610.25800) independently established the unrestricted regular maximum and rank-cut method before this draft. The distinct contribution of the full package is the sharper edge-profile and joint edge-connectivity bounds in the companion manuscripts, not a first proof of the unrestricted maximum. The proof below treats the sharp worst-case replacement when the degree is not fixed and the graph is simple, including its endpoint at \(\gamma=1\), not a fresh bounded-degree theorem or a first unrestricted counterexample.

**Theorem.** Fix \(\delta>0\). Consider finite connected unweighted simple regular graphs \(G\) with \(n\) vertices, of any degree, satisfying
\[
 |\partial_E A|\ \ge\ \delta |A|^\gamma \qquad (0<|A|\le n/2).
 \tag{1}
\]
Here \(\partial_E A\) denotes edges with exactly one endpoint in \(A\). For \(0<\gamma<1\) the maximum, over this class, of the maximal expected commute time is of order \(n^{2-\gamma}\): the upper bound is uniform and matching examples exist on every sufficiently large \(n\). At \(\gamma=1\) the uniform upper bound is \(C_\delta n\log(2n)\), and examples with order \(n\log n\) exist along an infinite sequence of \(n\).

The walk uses a single uniformly chosen incident edge at each unit of discrete time, or has a total rate-one continuous holding clock. This is the normalization of the \(n\)-scale question in Aldous–Fill; their discussion at (6.28) includes the all-graph lower bound \(2(n-1)\). If each edge instead has a rate-one clock, as defined in Benjamini–Kozma §3.1, commute times on a \(d\)-regular graph are divided by \(d\). The resistance estimate below explicitly gives either convention. Constant normalized conductance \(|\partial_E A|/(d |A|)\) for regular graphs is stronger than (1) at \(\gamma=1\); no failure of the usual expander bound is claimed.

## 1. A minimum-degree resistance bound by short rank intervals

In fact let \(G\) be any finite connected unweighted simple graph with minimum degree \(d\ge1\) and satisfying (1). Then
\[
 \max_{x,y} R_{\mathrm{eff}}(x,y)
 \ \le\ \frac{C_\gamma}{d}\left[1+\frac{1}{\delta}
 \begin{cases}
 n^{1-\gamma},&0<\gamma<1,\\
 \log(2n),&\gamma=1.
 \end{cases}\right].
 \tag{2}
\]
To prove it, fix distinct source \(x\) and sink \(y\). Let \(v\) be the voltage for one unit of current from \(x\) to \(y\), sorted as \(v_1\ge\cdots\ge v_n\), with the source first and sink last, permitted by the maximum principle. Let \(A_i\) be the first \(i\) vertices in this order. Every edge leaving \(A_i\) has nonnegative outgoing current, and the total is exactly one (sum the Laplacian over \(A_i\)). Tied endpoints cause only zero currents, so no connectedness or tie assumption on these ranked sets is needed.

Suppose \(d\ge2\), put \(h=\lfloor d/2\rfloor\), and take \(i<j\) with \(j-i\le h\). Write \(a=v_i,\ b=v_j,\ \Delta=a-b\). When \(\Delta>0\), let \(W\) consist of ranks strictly between \(i\) and \(j\), and \(M\subset W\) of the vertices whose voltage belongs to \([b+\Delta/4,a-\Delta/4]\). Each vertex of \(M\) has at least \(d/2\) distinct neighbors outside \(W\), by simplicity, each joined to it by an edge carrying current of magnitude at least \(\Delta/4\). Those edges cross one of the two rank cuts \(A_i,A_{j-1}\). Their total current magnitude is at most two, giving \(|M|\le16/(d\Delta)\). For the midpoint cut
\[
 A=\{z:v(z)\ge(a+b)/2\},
\]
each crossing edge either has both ends in \(M\) or has voltage drop at least \(\Delta/4\). There are at most \(4/\Delta\) of the latter by unit current across this cut. There are at most \((d/2)|M|\) of the former, since \(W\) has fewer than \(h\) vertices. Thus, writing \(k=|A|\), we have
\[
 i\le k\le j-1,\qquad \Delta\le 12/|\partial_E A| .
 \tag{3}
\]
For gaps equal to zero the upper bound on the span is automatic.

Sum spans (3) from rank \(1\) to \(m=\lfloor n/2\rfloor+1\) by intervals of \(h\) ranks (the last truncated). On the first interval \(k\le h\); simplicity and the minimum degree give \(|\partial_E A|\ge k(d-k+1)\ge d/2\). The first span is therefore at most \(24/d\). On each subsequent interval \(i=1+rh\) with \(r\ge1\), the midpoint cut has \(rh< k\le m-1\le n/2\), and its span is at most \(12/[\delta(rh)^\gamma]\). Summing \(r\) up to \(n/h\), and using \(h\ge d/3\), gives the right side of (2) for the span \(v_1-v_m\). Reverse voltage sign and ranks for the other end. The two covered ranges meet or overlap, including for even \(n\), so their sum bounds \(R_{\mathrm{eff}}(x,y)=v_1-v_n\). For \(d=1\), a single gap \(v_i-v_{i+1}\) is at most \(1/|\partial_E A_i|\), since all crossing edges have at least that drop. Sum and apply (1) to the smaller side. This completes (2) also in that case.

For reference the commute identity in discrete time is \(T_{\mathrm{comm}}(x,y)=2|E|R_{\mathrm{eff}}(x,y)\). Indeed, the unnormalized graph Laplacian of the mean hitting-time function \(H_y(z)=\mathbb E_z T_y\) equals the degree vector minus \(2|E|\mathbf1_y\): first-step conditioning gives the equation off \(y\), and zero total Laplacian gives its value at \(y\). Subtract the equation for \(H_x\); \(H_y-H_x\) then equals \(2|E|v\) up to an additive constant. This proves the identity. On regular graphs \(2|E|=nd\), so (2) yields the two advertised upper bounds.

For comparison, Benjamini–Kozma's resistance bound uses a dyadic sum of \(|A|/|\partial_V A|^2+1/|\partial_V A|\) in terms of the *external vertex* boundary of connected rank sets. Substitution of \(|\partial_V A|\ge|\partial_E A|/d\) directly yields \(O_{\delta,\gamma}(d^2+d)\) for resistance when \(\gamma>1/2\), which suffices at fixed degree but does not give a degree-uniform commute bound. The gain in (3) comes from using *both* bounding rank cuts and a lower bound on a vertex's degree relative to the number of intermediate ranks, rather than replacing the entire edge boundary by a vertex boundary.

## 2. Matching lower bound for \(0<\gamma<1\) at every large order

Let \(m=\lfloor n/2\rfloor\), with blocks of sizes \(m\) and \(n-m\), and use initial degree \(d=2\lfloor(m-1)/2\rfloor\) on both blocks. Such near-cliques are obtained from complete graphs by deleting a regular graph of degree \(0,1,\) or \(2\), as needed. The degree-one deletion is required only in an even-sized block, so use a perfect matching; the degree-two deletion can be a cycle. Put \(r=\lceil\delta m^\gamma/2\rceil\). Select a matching of \(r\) edges in each block, remove them, and for each paired edge from the two blocks add the two edges joining corresponding endpoints across the blocks. The initial matchings exist by greedily removing matched vertices: \(r=o(m)\) and each vertex initially has at most two nonneighbors in its own block. The resulting graph is simple and still \(d\)-regular; its cross-block edge set is a matching of size \(2r\).

Any nonempty \(A\) with \(|A|\le m\) that meets a block partially has at least \(m/2-3\) internal crossing edges in that block alone: if its smaller side there has size \(s\ge1\), the cut in a complete block has at least \(s m/2\) edges, and at most \(3s\) are deleted (including the swap). Since \(m/2-3\ge\delta m^\gamma\) eventually, (1) follows in this case. For a set consisting of a whole block it follows from the \(2r\) cross edges. Any unit current between vertices in distinct blocks has flux one across that cut, so the energy on those edges is at least \(1/(2r)\) by Cauchy–Schwarz. Thus the commute time of these vertices is at least \(nd/(2r)\), of order \(n^{2-\gamma}\). For the general construction strategy of swapping clique edges to preserve regularity see already [Aldous–Fill Example 6.5](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=211), with a different choice of cross-edge counts.

## 3. Matching logarithmic loss at \(\gamma=1\)

Take \(m\) blocks of common even size \(D\), with \(D\) of order \(m\) for fixed \(\delta>0\), chosen so that \(\delta m+2\le D/8\) and \(\delta\le D/4\). Put
\[
 r_0=r_m=0,\qquad r_i=\lceil\delta\min(i,m-i)\rceil\quad(1\le i<m).
\]
Start from the disjoint \(D\)-cliques. In block \(i\) remove \(r_{i-1}+r_i\) disjoint perfect matching factors of its complete graph, and between consecutive blocks \(i,i+1\) add \(r_i\) disjoint bipartite perfect matchings. The removed factors exist by the usual round-robin decomposition: label a clique by \(\mathbb Z_{D-1}\cup\{\infty\}\); the factor indexed by \(a\) pairs \(\infty\) with \(a\) and \(a+u\) with \(a-u\) for one representative of each nonzero pair \(\pm u\). For bipartite factors use distinct cyclic shifts on \(D\) labels. The maximum number of removed internal or added external neighbors at each vertex is at most \(D/8\). The graph is simple \((D-1)\)-regular and has \(n=mD\) vertices.

On the block path, the sum of the weights \(\min(i,m-i)\) on edges separating a block subset \(J\) from its complement is at least \(\min(|J|,m-|J|)\). To see this, use the smaller set and split it into consecutive runs \([a,b]\) of length \(\ell\le m/2\). If the run is wholly left of the middle, its right boundary weight is at least \(\ell\); if wholly right, use the left boundary. Otherwise the two boundary weights sum to \(m-\ell\ge\ell\). Summing over the runs counts each boundary once. Consequently for a union \(B\) of entire blocks the edge boundary in the constructed graph has at least \(\delta\min(|B|,n-|B|)\) edges.

For a general \(A\), round each block to the nearer of full and empty, making a whole-block union \(B\), and let \(s=|A\triangle B|\). Internal crossing edges contribute at least \((D/2-D/8)s\), since the minority side in each block has at least \(D/2\) possible neighbors on its majority side before the matching deletions. Compared with \(B\), at most \((D/8)s\) external crossing edges are lost. Using \(\min(|B|,n-|B|)\ge |A|-s\) for \(|A|\le n/2\), we obtain
\[
 |\partial_E A|\ge\delta(|A|-s)+(D/4)s\ge\delta |A|.
\]
For a pair in the first and last blocks, each interblock cut carries unit flux and its \(D r_i\) edges are disjoint from those of the other cuts. Their energies add, giving \(R_{\mathrm{eff}}\ge D^{-1}\sum_{i=1}^{m-1}r_i^{-1}\ge c_\delta D^{-1}\log m\). The commute identity and \(D\asymp_\delta m\) yield the lower bound of order \(n\log n\) on this infinite sequence, as asserted.
