# A linear zero-forcing / maximum-nullity gap in connected circulants

Research manuscript, 18 December 2026. All orders, not merely disjoint unions, and a separate explicit bipartite family.

**Theorem.** For every sufficiently large \(n\), there is a connected simple circulant \(G_n\) on \(n\) vertices with degree \(2\lceil(\log n)^2\rceil\) such that
\[
 Z(G_n)=n-o(n),\qquad M(G_n)\le(4/5+o(1))n .
\]
The construction by independent random generators has these properties with probability \(1-o(1)\). There are also connected circulants of degree \(O(\log n)\) with \(Z-M\ge n/10\) for every sufficiently large \(n\). Separately, for every prime power \(q\ge4096\) an explicit Singer-set construction gives a connected bipartite circulant of order \(2(q^2+q+1)\) with \(Z-M\ge(q^2+q+1)/14\).

Here \(M(G)\) is the maximum nullity of a real symmetric matrix whose off-diagonal nonzero pattern is exactly the edge set (diagonal entries arbitrary), and \(Z(G)\) is the ordinary zero-forcing number. In a zero-forcing process each blue vertex with exactly one white neighbor may color that neighbor blue.

**Priority and exact old question.** [Duong–Kroschel–Riddell–Vander Meulen–Van Tuyl, *Maximum nullity and zero forcing of circulant graphs*, Special Matrices 8 (2020), p. 221](https://www.degruyterbrill.com/document/doi/10.1515/spma-2020-0106/pdf#page=1) ask whether \(M=Z\) for all circulants. A qualitative negative answer was announced by H. Tracy Hall in [*Inverse eigenvalues via computer algebra*, WCLAM 2021 program, p. 10](https://www.brandonu.ca/wclam/files/WCLAM_2021_Program.pdf#page=10), using SageMath. No first counterexample is claimed here. That abstract supplies no construction or gap scale; targeted literature and direct Cinna/Kiwi searches did not locate an overlapping connected linear-gap family. The components of the proof are classical: the bipartite-hole bound for \(Z\) is explicitly credited to [Kalinowski–Kamčev–Sudakov](https://arxiv.org/abs/1705.10391) in [Bal–Bennett–English–MacRury–Prałat, §4](https://arxiv.org/pdf/1812.06477#page=15); the scaling/Gram rank technique is that of [Dvir–Saraf–Wigderson, Theorem 1.3](https://arxiv.org/pdf/1211.0330#page=2). We give elementary proofs of the needed estimates to make the assembly self-contained. The prospective new scope is the all-order sparse connected circulant gap and explicit connected family, not either standard inequality by itself. No claim is made for bounded degree.

## 1. A zero-forcing bound from empty rectangles

Let \(G\) be \(d\)-regular on \(n\) vertices, \(d>0\), and \(\lambda\) the operator norm of its adjacency matrix on \(\mathbf1^\perp\). If sets \(A,B\) have no edges between them, decompose their indicators along \(\mathbf1\) and its orthogonal complement. This gives
\[
 \frac d n |A|\,|B|
 \le \lambda\sqrt{|A|\,|B|}.
\]
Any chronological list of \(b\) successful forces has distinct sources and distinct targets: once it forces, a vertex has no white neighbors, and a target is colored only once. Its first \(\lfloor b/2\rfloor\) sources have no edges to its last \(\lceil b/2\rceil\) targets, since those targets were still white and different from each source's unique current white neighbor. They are also disjoint, since these sources were already blue. Thus \((b-1)/2\le n\lambda/d\), also immediate for \(b\le1\). Applying this to a minimum zero-forcing set gives
\[
 Z(G)\ \ge\ n-2n\lambda/d-1. \tag{1}
\]
For a balanced bipartite \(d\)-regular graph with \(N\) vertices per side, the same estimate for empty rectangles between sides uses the norm \(\lambda_{\rm bi}\) of the biadjacency matrix between the centered subspaces, and \(N\) in place of \(n\). Apply the chronological argument separately to the subsequence of forces in each of the two directions, obtaining
\[
 Z(G)\ \ge\ 2N-4N\lambda_{\rm bi}/d-2. \tag{2}
\]
No use is made of the full bipartite graph's negative trivial eigenvalue.

## 2. A rank bound from bounded codegree

Suppose \(A\) is a real matrix with prescribed support \(E\), and \(w_{ij}=|A_{ij}|^2>0\) on \(E\). Rescale its rows and columns by positive factors so that its new row and column square-norms are their support degrees divided by \(d\), for any fixed \(d>0\). Indeed, minimize
\[
 \sum_{(i,j)\in E}\bigl[w_{ij}e^{s_{ij}}-s_{ij}/d\bigr]
 \quad\text{on the linear space }s_{ij}=\alpha_i+\beta_j .
\]
Each summand is continuous, bounded below and coercive on the line, so there is a minimum on this closed linear space. Stationarity in every \(\alpha_i,\beta_j\) gives the target norms after multiplying the actual rows and columns by \(e^{\alpha_i/2},e^{\beta_j/2}\). Rank is unchanged. This argument permits an arbitrary pattern of present diagonals when we apply it to a symmetric matrix; the resulting matrix \(D\) need not be symmetric.

For distinct rows of \(D\) assume the common support has at most \(c'\) entries. If \(u_i,v_j\) are its row and column square-norms, then
\[
 \|DD^T\|_F^2
 \le \sum_i u_i^2+c'\sum_j v_j^2.
\]
In fact the diagonal terms are \(u_i^2\); Cauchy–Schwarz bounds each off-diagonal square by \(c'\sum_j D_{ij}^2 D_{i'j}^2\), whose ordered off-diagonal sum is at most \(c'\sum_jv_j^2\). Since \(\operatorname{tr}(DD^T)=\sum_i u_i\), Cauchy–Schwarz on the nonzero eigenvalues bounds the rank from below by \((\sum_i u_i)^2/\|DD^T\|_F^2\).

Now let \(G\) be \(d\)-regular with pairwise common-neighbor counts at most \(c\). For an admissible symmetric matrix the arbitrary diagonals add at most two common-support positions per distinct row pair: the positions of these two row indices. All normalized square-norms lie in \([1,1+1/d]\). Thus
\[
 M(G)\le n-\frac{n}{(c+3)(1+1/d)^2}. \tag{3}
\]
For a balanced bipartite \(d\)-regular graph, apply the argument to the \(N\times N\) off-diagonal block in any admissible symmetric matrix. This alone is a lower bound on the rank of the full matrix. The block has no diagonal perturbations of its edge pattern, so with codegree at most \(c\) on the row side,
\[
 M(G)\le 2N-\frac{N}{1+c}. \tag{4}
\]

## 3. Sparse connected circulants at every large order

In \(\mathbb Z_n\), choose independent uniform \(a_1,\ldots,a_k\), \(k=\lceil(\log n)^2\rceil\), and take the Cayley graph with generators \(S=\{\pm a_i:1\le i\le k\}\). With probability \(1-O(k^4/n)\), no nonzero formal linear combination of at most four signed terms \(a_i\) evaluates to zero. There are \(O(k^4)\) such formal combinations; conditional on all variables except one with nonzero coefficient \(h\), the probability of zero is at most \(\gcd(n,h)/n\le4/n\). This argument works for composite and even \(n\) as well.

On this event all \(2k\) signed labels are distinct and nonzero, so the graph is simple and \(2k\)-regular. For a fixed nonzero value \(x\), if two ordered signed-label differences evaluate to \(x\), their formal coefficient vectors must agree. A vector \(\epsilon e_i-\delta e_j\) with \(i\ne j\) has at most two such representations (choose which index comes first); a vector \(\pm2e_i\) only one. Consequently \(|S\cap(S+x)|\le2\) for nonzero \(x\), which is exactly the common-neighbor bound \(c=2\).

For a nontrivial character \(\chi\) the adjacency eigenvalue, on the distinct-label event, is \(2\sum_i \operatorname{Re}\chi(a_i)\). Each summand before the factor 2 has mean zero and lies in \([-1,1]\). Hoeffding's inequality and a union bound over the nontrivial characters show
\[
 \lambda\le2\sqrt{8k\log n}
\]
with probability \(1-O(n^{-3})\), in addition to the signed-label event. For large \(n\), \(\lambda<2k\), so the degree eigenvalue is simple and the graph is connected. Applying (1) and (3) gives \(Z=n-O(n/\sqrt{\log n})\) (the upper bound \(Z\le n\) being immediate), and \(M\le(4/5+o(1))n\). The same construction with \(k=\lceil12800\log n\rceil\) has \(\lambda/(2k)\le1/40\) and \(M\le(4/5+o(1))n\), hence gives \(Z-M\ge n/10\) for all sufficiently large \(n\) with logarithmic degree. The high-probability claims refer to these explicit generation laws, not to uniform random regular graphs.

## 4. A deterministic bipartite construction

Let \(q\) be a prime power, \(N=q^2+q+1\). In the cyclic group \(\mathbb F_{q^3}^{\times}/\mathbb F_q^\times\cong\mathbb Z_N\), let \(D\) be the classes in the projectivization of the trace-zero plane of \(\mathbb F_{q^3}\) over \(\mathbb F_q\). The trace is nonzero (the nonzero trace polynomial has degree \(q^2<q^3\)), so this plane is two-dimensional. Multiplication by an element outside \(\mathbb F_q\) cannot preserve a nonzero proper \(\mathbb F_q\)-subspace, since its minimal polynomial has degree three and it generates the whole field. Hence every nontrivial translate of this plane meets it in dimension one, showing that \(|D|=q+1\) and each nonzero difference in \(\mathbb Z_N\) has exactly one ordered representation by \(D\). In particular two unordered pairs in \(D\) with the same sum coincide, even when repeats are allowed: otherwise arrange the equality as two representations of the same nonzero difference. Thus \(|D\cap(-D)|\le2\).

Put \(S=D\cup(-D)\). It is essential to symmetrize: a circulant biadjacency matrix with nonsymmetric steps does not on its own give an undirected Cayley graph on a cyclic group. Now form the Cayley graph on \(\mathbb Z_N\times\mathbb Z_2\) with generators \((s,1)\), \(s\in S\). It is an undirected simple bipartite graph, and it is a circulant because \(N\) is odd and the product group is cyclic. It is connected: \(S-S\) contains all of \(\mathbb Z_N\), and one generator reaches the other side. Its degree is at least \(2q\). For distinct vertices on one side, their common-neighbor count is \(|S\cap(S+x)|\) for nonzero \(x\). It is at most \(1+1+2+2=6\), by splitting possible ordered representations of \(x\) among \(D,D\), \(-D,-D\), and the two cross-sign classes (which use sums). The biadjacency operator is a convolution, up to the choice of row/column convention. For each nontrivial character \(\chi\), the difference property gives \(\left|\sum_{u\in D}\chi(u)\right|^2=q\); subtraction of the at-most-two overlap terms gives \(\lambda_{\rm bi}\le2\sqrt q+2\). From (2) and (4),
\[
 Z-M\ge N/7-4N(2\sqrt q+2)/(2q)-2\ \ge\ N/14\qquad(q\ge4096).
\]
The last inequality follows from \(4/\sqrt q+4/q+2/N<1/14\) at \(q=4096\), with all terms decreasing. This is a connected explicit linear-gap sequence, not a disjoint-copy amplification.
