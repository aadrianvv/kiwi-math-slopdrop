# Thirteen minimal forbidden induced subgraphs suffice: DJP Open Problem 6.8

All graphs here are finite and simple. An induced embedding preserves both edges and nonedges. A class is WQO for induced embeddings if every infinite sequence contains an earlier graph embedding into a later one; 2-WQO imposes the same condition with arbitrary two-colourings and colour-preserving embeddings.

**Theorem.** There is a hereditary class that is WQO, is not even 2-WQO, and has exactly thirteen minimal forbidden induced subgraphs. This answers [Dabrowski–Johnson–Paulusma, *Clique-Width for Hereditary Graph Classes* (2019), Open Problem 6.8](https://arxiv.org/pdf/1901.00335#page=47) affirmatively. No minimal possible basis size is asserted.

## 1. A pseudo-split transfer

We first show a broader statement: if a hereditary subclass of the \((2K_2,C_4)\)-free graphs has WQO \(C_5\)-free members, then the whole subclass is WQO. The point is to recover the necessary split partition without assuming WQO after arbitrary vertex colouring.

Let \(G\) be a \((2K_2,C_4)\)-free graph containing an induced cycle \(Q=C_5\), with cyclically numbered vertices \(0,\ldots,4\). Every outside vertex is complete or anticomplete to \(Q\). Indeed, an outside vertex with one neighbour, say \(0\), gives \(2K_2\) on itself and \(0,2,3\); the same is true with two adjacent neighbours \(0,1\). With two nonadjacent neighbours \(0,2\), the outside vertex and \(0,1,2\) induce \(C_4\). Three and four neighbours are excluded by complementation: the forbidden pair \(2K_2,C_4\) is interchanged and the complement of \(Q\) is again \(C_5\). Write \(K\) for the vertices complete to \(Q\) and \(I\) for those anticomplete. Then \(K\) is a clique (a nonedge in \(K\) and a nonedge in \(Q\) give \(C_4\)); \(I\) is independent (an edge in \(I\) and an edge in \(Q\) give \(2K_2\)). This is the nonsplit case of [Blázsik–Hujter–Pluhár–Tuza (1993), Theorem 1.1](https://www.sciencedirect.com/science/article/pii/0012365X9390477B).

Delete any one vertex from \(Q\) to produce \(G^-\) with a distinguished \(P_4\), say \(p_1p_2p_3p_4\). Now \(G^-\) is split, with clique \(K\cup\{p_2,p_3\}\) and independent set \(I\cup\{p_1,p_4\}\); in particular it has no induced \(C_5\).

Suppose \(G,H\) both contain the cycle and \(f:G^-\to H^-\) is an induced embedding. In the indicated split partition of \(H^-\), the image of the source \(P_4\) has its two middle vertices in the clique and its two endpoints in the independent set: these are the only possible roles in a split partition of \(P_4\). Every vertex of \(K_G\) is adjacent to both source endpoints. Its image is therefore in the target clique, but is not either distinguished target middle vertex, since each such vertex has only one neighbour in the entire target independent set. Similarly, every vertex of \(I_G\) misses both source middle vertices, so its image is in the target independent set; it is not either distinguished target endpoint, each of which has only one nonneighbour in the entire target clique. Thus \(f\) maps \(K_G\) into \(K_H\) and \(I_G\) into \(I_H\). Restrict \(f\) to the vertices outside \(Q_G\), and add any isomorphism \(Q_G\to Q_H\). This is an induced embedding \(G\to H\) because all incidence to a cycle is fixed by the two roles. It does not matter where \(f\) sent the distinguished source \(P_4\).

For any infinite sequence in the subclass, pass to an infinite subsequence either containing \(C_5\) throughout or avoiding it throughout. The latter is WQO by hypothesis. In the former, the deletion just described produces a sequence in the \(C_5\)-free members by heredity, so some earlier \(G^-\) embeds into a later \(H^-\) and the embedding lifts as above. This proves the transfer.

## 2. The thirteen-obstruction class

Let \(\mathcal{B}\) be the fourteen-element antichain in [Brignall–Engen–Vatter, *A counterexample regarding labelled well-quasi-ordering* (2018), Proposition 4.3 and Figures 7–8](https://arxiv.org/pdf/1709.10042#page=10). In their notation the entries are
\[
 2K_2,\ C_4,\ C_5,\ \mathrm{net},\ \overline{\mathrm{net}},\
 \mathrm{rising\ sun},\ \overline{\mathrm{rising\ sun}},\
 H,\ \overline H,\ \mathrm{cross},\ \overline{\mathrm{cross}},\
 X_{168},\ \overline{X_{168}},\ X_{160}.
\]
Define \(\mathcal{C}=\operatorname{Forb}(\mathcal{B}\setminus\{C_5\})\), where \(\operatorname{Forb}\) means induced exclusion. This leaves exactly thirteen minimal forbidden induced subgraphs because the original basis is an antichain. The \(C_5\)-free members are precisely the original class \(\mathcal{G}_{\mathcal W}=\operatorname{Forb}(\mathcal B)\), which is WQO by Brignall–Engen–Vatter Proposition 3.3 and the order-preserving passage from permutation containment to induced embeddings (their Figure 2). The transfer of Section 1 proves that \(\mathcal C\) is WQO. It is not 2-WQO: it still contains the original class and therefore the same two-colour widdershins antichain from [their Proposition 4.4](https://arxiv.org/pdf/1709.10042#page=12).

The older fourteen-obstruction counterexample and its labelled antichain are not new here. The new step is allowing the previously forbidden \(C_5\) while retaining WQO, which reaches the exact threshold asked in Open Problem 6.8. The 2022 Brignall–Vatter survey [Proposition 2.5 and accompanying text](https://www.rbrignall.org.uk/papers/lwqo-for-pp.pdf#page=17) still uses the widdershins construction and cites the 2018 result; its nearby number 13 concerns the permutation basis, not a basis of graphs. Focused searches for later solutions to the exact 2019 question and reductions using pseudo-split graphs did not uncover the thirteen-obstruction construction.
