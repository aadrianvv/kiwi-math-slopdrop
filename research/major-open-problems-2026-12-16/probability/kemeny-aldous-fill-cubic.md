# Sharp Kemeny asymptotics for all cubic graphs

Research draft, 17 December 2026. **Theorem.** Over simple connected cubic graphs on even order n, the maximum Kemeny constant of simple random walk is \(n^2/4+O(n)\). This proves the cubic case of the \(\tau_0\) part of [Aldous–Fill Open Problem 6.14, p. 217](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=217). The statement is not the unrestricted-degree regular case, not an exact maximizer result, and not the regular \(\tau_2\) problem. In fact for each such graph
\[
 K(G)\le \frac{n^2-1}{4}+\frac{3}{4n}\sum_i m_i(n-m_i),
 \tag{1}
\]
where the \(m_i\)'s are the orders of the components left after deleting all bridges.

## 1. Forest-rooted resistance bounds

For a connected simple graph \(H\), write \(S(H)=\sum_{\{u,v\}}R_H(u,v)\) over unordered distinct pairs and let \(\tau(H)\) be its number of spanning trees. The number of spanning two-forests separating \(u,v\), divided by \(\tau(H)\), equals \(R_H(u,v)\). This follows by adding a parallel new \(uv\)-edge of variable conductance \(t\): the coefficient of \(t\) in the weighted tree enumerator counts those two-forests, whereas by the matrix-tree theorem and the determinant lemma for a grounded Laplacian this enumerator is \(\tau(H)(1+tR_H(u,v))\). Each two-forest of shores \(A,B\) is obtained from exactly \(c(A)=|\partial_H A|\) pairs \((T,e)\), a spanning tree and one edge \(e\in T\), by deleting \(e\). Hence if \(H\) is bridgeless of order \(m\), all nontrivial cuts have \(c\ge2\), and
\[
 S(H)=\mathbb E_T\sum_{e\in T}\frac{|A_e||B_e|}{c(A_e)}
 \le \frac{m^3-m}{12}.
 \tag{2}
\]
Here \(\mathbb E_T\) is uniform spanning tree measure; the sum without \(c\) is the tree's sum of pairwise distances, which is at most \((m^3-m)/6\). Also for each fixed vertex \(a\),
\[
 \sum_v R_H(a,v)=\mathbb E_T\sum_{e\in T}\frac{|A_e(a)^c|}{c(A_e)}
 \le\frac{m(m-1)}4,
 \tag{3}
\]
where \(A_e(a)\) denotes the side containing \(a\). Indeed the sum without \(c\) is \(\sum_v d_T(a,v)\), at most \(m(m-1)/2\): the \(j\)-th ordered distance starting with the root at \(j=0\) is at most \(j\), since a path to any point of distance \(r\) passes through all lesser distances. The pairwise tree bound follows by induction deleting one leaf and using this same rooted bound. Both (2) and (3) include the one-vertex graph with both sides zero.

For every connected \(d\)-regular graph of edge connectivity \(\kappa\), the same proof with \(c\ge\kappa\) gives \(K(G)=(d/n)S(G)\le d(n^2-1)/(6\kappa)\), because the commute identity gives \(K(G)=(d/n)S(G)\). In particular the \(n^2/4\) upper bound holds whenever \(\kappa\ge2d/3\), independently of the cubic argument below.

## 2. A global bridge-tree triple count

Remove all bridges of a cubic \(G\). Each resulting block \(H_i\) is bridgeless: any edge not a bridge is in a cycle none of whose edges are bridges. Contract the blocks to obtain a tree \(T_0\). A nonsingleton \(H_i\) is 2-vertex-connected, because a cut vertex in a bridgeless graph must have at least two incident edges to each of two components and the maximum degree is three. Simplicity rules out two vertices in a nonsingleton bridgeless block. Thus any two distinct vertices of \(H_i\) are joined by two internally disjoint paths whose union is a cycle of length at most \(m_i\). Two resistors in parallel on this cycle give \(R_{H_i}(u,v)\le m_i/4\) by Rayleigh monotonicity. Write \(\rho_i=\max R_{H_i}(u,v)\), admitting repeated vertices; \(\rho_i=0\) for the singleton and \(\rho_i=2/3\) for a triangle.

Between two original vertices in different blocks, resistances add exactly along the unique block-tree path: every path bridge carries the full unit current, off-path branches carry zero current at their sole attachment, and the portions of the current in distinct visited blocks minimize energy independently between their portals (possibly the same portal). Within the same block the outside parts similarly do not affect resistance. In particular for each pair of distinct blocks \(j,k\), the bridge cost is one plus the number of internal blocks on their path. The endpoint-block contribution summed over all vertices in the other block is at most \(m_i(m_i-1)(n-m_i)/4\) when summed with \(i\) fixed, by (3) at the portal chosen for each direction. The intra-block sums are bounded by (2). We obtain
\[
 S(G)\le \sum_i\frac{m_i^3-m_i}{12}+
 \sum_i\frac{m_i(m_i-1)(n-m_i)}4+
 \sum_{j<k}m_jm_k+
 \sum_{i,j,k:\ i\text{ internal on }j\text{--}k,\ j<k}(1+\rho_i)m_jm_k.
 \tag{4}
\]
Only triples of *distinct* blocks occur in the last sum. In any triple, its tree median is the common vertex of its three pairwise paths, and either equals a unique middle block in the triple (collinear) or lies in none of the three (noncollinear).

For \(m_i\ge4\), \(1+\rho_i\le1+m_i/4\le m_i/2\), so a collinear triple uses at most half its mass product \(m_im_jm_k\). The other sizes are \(m_i=1,3\) and their quotient degree is three: a singleton has three bridges, while the three vertices of a triangle each have one. At such a node the deficit above the same half-product budget is at most \(\tfrac12 m_jm_k\) (the actual extra coefficient is \(1/2\) for a singleton and \(1/6\) for a triangle). With branch masses \(A,B,C\), the deficit summed across its three pairs of branches is at most \((AB+AC+BC)/2\). The noncollinear triples with this exact median, one block from each branch, have total mass product \(ABC\) and pay this deficit using half their budget. Indeed every component on either side of one bridge of a simple cubic graph has at least five vertices: all but the bridge endpoint have degree three internally, that endpoint degree two, and the size is odd by the degree-sum formula, excluding sizes one and three. Therefore \(1/A+1/B+1/C\le3/5\). No other middle block can charge the same noncollinear triple, because the median is unique.

Consequently the last sum in (4) is at most \(\tfrac12\sum_{i<j<k}m_im_jm_k\). Since \(\sum_i m_i=n\), the cubic expansion of \(n^3/12\) gives
\[
 S(G)\le (n^3-n)/12 + \sum_i m_i(n-m_i)/4.
\]
Multiplying by \(3/n\) proves (1).

## 3. Sharp lower bound and priority

Construct a linear chain of \(l\) diamond blocks \(K_4-e\) with unit bridge edges, using the two degree-two vertices as their outside portals. Close both ends by cubic caps, each with a single degree-two portal. Use the subdivision of one edge of \(K_4\) (five vertices) at one end and either that or the subdivision of one edge of \(K_{3,3}\) (seven vertices) at the other end. This covers both even residues with \(n=4l+10\) or \(4l+12\). The resistance between the two diamond portals is one, from the two length-two paths in parallel and their equipotential middle points. Thus a pair in distinct diamonds \(i<j\) has resistance at least \(2(j-i)-1\), summing every bridge and complete intervening diamond. There are sixteen vertex pairs per such pair of diamonds, so
\[
 S(G)\ge16\left(2\frac{l^3-l}{6}-\binom l2\right)=n^3/12-O(n^2).
\]
The lower family is the classical necklace mechanism, not a new construction. [Zhu, arXiv:2609.06818v1, Prop. 2.11](https://arxiv.org/html/2609.06818v1#S2.SS2) uses the same caps for the regular *relaxation time*; [Abdi–Ghorbani, arXiv:2609.26699v1](https://arxiv.org/html/2609.26699v1) proves the regular relaxation-time asymptotic and structural spectral-gap results, but neither addresses the trace of inverse Laplacian or the cubic Kemeny upper bound here. The original source explicitly conjectures the maximum regular \(\tau_0\sim n^2/4\) based on the necklace; [Breen et al. (2024), *Kemeny's constant for nonbacktracking random walks*](https://onlinelibrary.wiley.com/doi/10.1002/rsa.21144) still distinguish the regular Kemeny conjecture. Targeted searches for maximum Kirchhoff index in arbitrary cubic/trivalent graphs and for the cubic case of 6.14 found explicit chain/symmetry formulas and spectral-gap results, not this general upper bound. This is a bounded priority screen, not proof no prior exists.
