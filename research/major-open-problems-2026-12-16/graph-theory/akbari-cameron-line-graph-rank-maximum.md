# The exact largest order of a connected line graph of each real rank

Research draft, 18 December 2026, independently checked internally; not externally refereed. Graphs and their roots are finite simple graphs. A connected line graph of positive real adjacency rank \(r\) has maximum order
\[
\boxed{
M(2)=4,\qquad M(3)=6,\qquad M(r)=2r-2\ \ (r\ge4).
}
\]
Rank one is impossible and rank zero permits the singleton. The two small maxima are attained by \(L(C_4)=C_4\) and \(L(K_4)\), respectively. For \(r\ge4\) the extremal example \(L(K_{2,r-1})=K_2\square K_{r-1}\) was already identified as a lower bound in the original question; the sharp upper is the new part.

This is the exact line-graph question in [Akbari–Cameron–Khosrovshahi, *Ranks and signatures of adjacency matrices*, 2004 preprint, §10, p. 21](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/ranksign.pdf#page=21). Their §8.1 gives a quadratic upper and the root-order inequality \(r\ge n-2\); §10 asks the sharp order. This does not address their distinct conjecture for general reduced graphs. The classical binary rank formula used below is attributed to Kishi–Uetake and independently [Doob 1973](https://doi.org/10.1016/0095-8956(73)90030-0), with attribution and exact formula in [Oum, *Excluding a bipartite circle graph*, §3, Theorem 1](https://sangiloum.github.io/pdf/2006line.pdf#page=6). Known bounds of [Zhao–Yu 2025](https://doi.org/10.1016/j.dam.2024.11.003) and [Li–Guo–Tian–Wang 2026](https://doi.org/10.1016/j.laa.2025.09.012) on the signless Laplacian eigenvalue two are in terms of the cyclomatic or even cyclomatic number; they are not the classification of the few small shifted ranks needed here. Targeted exact searches, including Cinna and Kiwi indexes, found no prior value of this line-graph maximum.

## 1. The two rank inequalities leave only three shifted ranks

Let \(G\) be a connected simple root with \(n\ge2\) vertices and \(m\) edges. Write \(B\) for its zero-one vertex-edge incidence matrix and \(Q(G)=D(G)+A(G)\). Over \(\mathbb R\),
\[
 B^{\mathsf T}B=A(L(G))+2I_m,\qquad BB^{\mathsf T}=Q(G).
\]
The positive squared singular values on the two sides agree with multiplicities; thus if \(k=\operatorname{rank}_{\mathbb R}(Q(G)-2I_n)\),
\[
r=m-n+k. \tag{1}
\]
Over \(\mathbb F_2\), \(A(L(G))=B^{\mathsf T}B\). The image of \(B\) is the even-sum subspace (span the differences via paths), and the kernel of \(B^{\mathsf T}\) is the constants by connectedness. It follows that the binary rank is \(n-1-\mathbf1_{\{n\ {\rm even}\}}\). In particular the real rank satisfies \(r\ge n-2\), since an odd integer minor is nonzero over \(\mathbb R\). Hence
\[
 m=r+n-k\le 2r+2-k. \tag{2}
\]
This already gives the required \(2r-2\) whenever \(k\ge4\). It remains to handle \(k=1,2,3\); \(k=0\) is impossible when \(G\) has an edge.

For \(k=1\), the matrix \(Q-2I\) is a signed rank-one Gram matrix. All rows are nonzero by connectedness, so all its off-diagonal entries are nonzero, which forces \(G=K_n\). For \(n\ge3\) all off-diagonal entries one force all vector entries of the rank-one factor to be the same up to a single global sign, with positive Gram sign. The diagonal is one, so \(n-3=1\) and \(G=K_4\). Also \(K_2\) gives rank-one \(Q-2I\) and \(r=0\).

## 2. A large degree-two twin class forces the entire graph

Write \(M=Q-2I\). Two identical distinct rows correspond either to nonadjacent degree-two vertices or to adjacent degree-three vertices. Indeed comparison in the two diagonal positions gives \(d_i-2=d_j-2=A_{ij}\), and the remaining row entries are the common adjacencies.

Suppose there are at least four nonadjacent degree-two vertices with common neighbors \(u,v\), and \(k\le3\). Choose a representative \(w\) of these twins. The principal matrix on \(u,v,w\) is
\[
 C=\begin{pmatrix}d_u-2&e&1\\e&d_v-2&1\\1&1&0\end{pmatrix},
 \qquad e=\mathbf1_{\{uv\in E(G)\}}.
\]
Its determinant is \(-D_0\), where \(D_0=d_u+d_v-4-2e>1\), since each hub meets all four twins, independently of their own edge. Thus \(k=3\), and \(M\) has zero Schur complement over \(C\). Every other vertex has restriction \((a,b,0)\) to this basis, with \(a,b\in\{0,1\}\), since it cannot meet \(w\). Its required diagonal entry is
\[
 (a,b,0)C^{-1}(a,b,0)^{\mathsf T}=(a-b)^2/D_0.
\]
For instance, in solving \(Cx=(a,b,0)^{\mathsf T}\) the last equation gives \(x_2=-x_1\), and subtracting the first two gives \(x_1=(a-b)/D_0\). The diagonal must be integral, so \(a=b\). The zero restriction would give a whole zero row, impossible. The restriction \((1,1,0)\) agrees with the row of \(w\) on a column basis, hence also globally. Consequently \(G=K_{2,\ell}\) with or without the hub edge \(uv\). For this family \(m=2\ell+e\), \(n=\ell+2\), \(k=3\), so \(m=2r-2-e\). The same formula for \(K_{2,\ell}\) holds at \(\ell=3\) because its basis above still has \(D_0>0\), and its two hubs and identical degree-two rows give rank exactly three. This yields the sharp example for every \(r=\ell+1\ge4\).

## 3. Small exact replay (seven possible exterior row types)

For \(k=2,3\) assume the graph does not have the large degree-two twin class just handled. Any real symmetric rank-\(k\) matrix has an invertible principal \(k\) by \(k\) matrix \(C\): the sum of the principal minors of order \(k\) equals the product of its nonzero eigenvalues. Fix such a basis. The restrictions of exterior rows to it are patterns \(b\in\{0,1\}^k\setminus\{0\}\); a zero restriction would give a zero row. The Schur complement is zero, so exterior diagonal and off-diagonal values are forced:
\[
 q_b=b^{\mathsf T}C^{-1}b,\qquad a_{b,c}=b^{\mathsf T}C^{-1}c. \tag{3}
\]
For a used pattern, \(q_b\) is integral and equals the vertex degree minus two. Two different exterior vertices with the same pattern are identical rows. Thus for \(q_b=0\) its multiplicity is at most three by assumption. For \(q_b=1\) the type forms a degree-three clique and already meets at least one basis vertex, so again multiplicity is at most three. For any other \(q_b\) the multiplicity is at most one, since an off-diagonal in the same type must be zero or one. The basis gives the absolute cap
\[
 n\le N_k:=k+3(2^k-1)
\]
(\(N_2=11\), \(N_3=24\)), regardless of whether some larger graph with a big twin class might also appear in the bounded search.

The standalone finite verifier is **[akbari-cameron-line-graph-rank-replay.js](akbari-cameron-line-graph-rank-replay.js)**. It iterates all symmetric \(C\) with diagonal entries \(-1,\ldots,N_k-3\), off-diagonal entries 0 or 1, skipping singular \(C\). For each nonzero exterior pattern \(b\), it computes (3) by cofactors, demanding the integrality and degree range of \(q_b\). Cross-pattern adjacencies in (3) are compared by exact integer numerators to zero or \(\det C\). It chooses each multiplicity from zero to the caps above (one if \(q_b\not\in\{0,1\}\)); the elementary pruning only rejects an invalid cross adjacency on two used patterns or failure of the basis-degree budget. It then checks all vertex degrees by the exact rule
\[
 |b|+(m_b-1)q_b+\sum_{c\ne b}m_c a_{b,c}=q_b+2
\]
for used exterior types, and \( \sum_{j\ne i}C_{ij}+\sum_b m_b b_i=C_{ii}+2\) for each basis vertex. Finally it checks connectedness and reads \(n,m\) and \(r\) by the degree sum and (1). The cover argument above maps *every* unhandled \(G\) to one searched candidate. All arithmetic before the edge-count division is integral and tiny relative to \(2^{53}\). Repeat counts are permitted (a graph can choose different ordered basis).

The fixed replay output columns are \(k,N_k\), invertible bases, locally viable bases, degree-consistent tuples, connected tuples, largest connected order found, and the triples \((n,m,r)\) that do not satisfy \(m\le2r-2\):
\[
\begin{array}{c|r|r|r|r|r|r|l}
2&11&179&13&7&3&4&(4,4,2),(4,5,3)\\
3&24&93941&212&129&103&8&(4,3,2)
\end{array}
\]
The largest connected order in a bounded pass is only a diagnostic; the proof of coverage uses the a priori \(N_k\) cap, not this observation.

Combining the replay, (2), and the big-twin structural theorem proves the bound for \(r\ge4\). At \(r=2,3\), (2) and the classification at \(k=1\) give \(m\le2r\), attained as stated. A line graph with no edges can be connected only when it is a singleton, of rank zero; any edge gives an invertible \(2\) by \(2\) principal matrix, precluding rank one.
