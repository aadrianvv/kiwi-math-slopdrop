# Deterministic hook and rank-three two-row sectors in the Aldous–Caputo problem

This is a short sector-wise companion to the random theorem, not the full rank-three or full weighted conjecture. Use the uniform-subgroup shuffle convention of [Alon–Kozma–Puder, Conjecture 1.2](https://arxiv.org/pdf/2311.02505#page=3). Let \(w_B\ge0\) be arbitrary deterministic hyperedge weights on \([n]\), \(n\ge2\), with hyperedges \(B\) of size at least two. In the unitary irreducible representation \(\rho_\lambda\) of \(S_n\), denote the generator by \(L_\lambda=\sum_B w_B(I-P_B^\lambda)\), with \(P_B^\lambda=|S_B|^{-1}\sum_{\sigma\in S_B}\rho_\lambda(\sigma)\). Let \(V=S^{(n-1,1)}\) be the standard representation, \(Q_B=P_B^{(n-1,1)}\), and \(\eta_1\le\cdots\le\eta_{n-1}\) the eigenvalues of \(L_{(n-1,1)}\), counted with multiplicity. One may assume connected positive-weight hyperedges to identify \(\eta_1\) with the one-particle spectral gap; the block inequalities hold without connectedness.

**1. All hooks (all hyperedge sizes).** The bottom energies \(b_k=\lambda_{\min}(L_{(n-k,1^k)})\) are nondecreasing in \(1\le k\le n-1\); in particular \(b_k\ge\eta_1\). If all edge sizes are \(\le R\), \(R\ge2\), then also
\[
 b_k\ge\frac{\eta_1+\cdots+\eta_k}{\min(k,R-1)} .
\]
Identify \(S^{(n-k,1^k)}=\bigwedge^k V\). On restriction to \(S_B\), \(V=V^{S_B}\oplus W_B\), where \(W_B\) is the \((|B|-1)\)-dimensional standard representation of \(S_B\). Each nonzero positive exterior power of \(W_B\) is a nontrivial hook (including the top sign line), so the only invariant summand of the exterior-power decomposition is \(\bigwedge^k V^{S_B}\). Thus \(P_B^{(n-k,1^k)}=\bigwedge^k Q_B\).

For \(k\ge2\) the natural alternating embedding \(J_k:\bigwedge^k V\to V\otimes\bigwedge^{k-1}V\) is isometric, with
\(v_1\wedge\cdots\wedge v_k\mapsto k^{-1/2}\sum_{i=1}^k(-1)^{i-1}v_i\otimes \bigwedge_{j\ne i}v_j\) on orthonormal decomposable wedges. It intertwines \(\bigwedge^k Q_B\) with \(Q_B\otimes\bigwedge^{k-1}Q_B\) on its image. Since \(Q_B\otimes\bigwedge^{k-1}Q_B\preceq I\otimes\bigwedge^{k-1}Q_B\), summing shows
\(L_{(n-k,1^k)}\succeq J_k^*(I\otimes L_{(n-k+1,1^{k-1})})J_k\).
This proves monotonicity.

Alternatively, the additive exterior action \(d\Gamma_k(I-Q_B)\) (sum of \(I-Q_B\) over wedge factors) counts the number \(j\) of factors in \(W_B\). On its \(j\)-eigenspace the hyperedge term \(I-\bigwedge^k Q_B\) is \(1_{\{j>0\}}\), and \(j\le\min(k,R-1)\). Hence \(L_{(n-k,1^k)}\succeq d\Gamma_k(L_{(n-1,1)})/\min(k,R-1)\). Its smallest additive eigenvalue is the sum of the \(k\) smallest \(\eta_i\). For ordinary graph edges \(R=2\) each comparison here is equality in the additive formula; this familiar case should not be read as a new graph theorem.

**2. All two-row sectors for rank at most three.** If \(|B|\le3\) for all \(B\) and \(\lambda\ne(n)\) has at most two rows, then \(\lambda_{\min}(L_\lambda)\ge\eta_1\). For \(B\) a triple, the identity on all \(S_B\)-representations is
\[
 I-P_B^\lambda
    =\tfrac13 \sum_{\tau\text{ transposition in }S_B}(I-\rho_\lambda(\tau))
        -P_{B,\mathrm{sgn}}^\lambda.
\]
This is immediate on the three irreps trivial, standard and sign (the transposition-Laplacian scalars are \(0,3,6\)). Branching from \(S_n\) to \(S_B\) excludes the three-row shape \((1,1,1)\) if \(\lambda\) has at most two rows. For pairs the identity is \(I-P_B^\lambda=(I-\rho_\lambda(\tau))/2\) in every representation. Thus on all these two-row blocks, including the standard block, the full operator exactly equals the transposition generator on the associated graph where pair \(\{i,j\}\) has weight \(w_{\{i,j\}}/2 + \frac13\sum_{B\ni i,j,\ |B|=3}w_B\). Now apply [Caputo–Liggett–Richthammer](https://arxiv.org/abs/0906.1238) to that weighted graph.

These two mechanisms leave nonhook shapes with at least three rows (already \((3,2,1)\) in degree six) in deterministic rank three. They do not follow from a bound for one set of complete hyperedge rates or the random concentration theorem. We checked the exact hypotheses of the deterministic hypergraph families in [Alon–Kozma–Puder](https://arxiv.org/abs/2311.02505); those papers concern particular hypergraph families in every irrep, not arbitrary weighted hypergraphs sector-by-sector. [Alon–Puder](https://arxiv.org/abs/2603.00353) and [Levhari–Puder](https://arxiv.org/abs/2605.22101) develop different extensions to unitary and generalized symmetric groups. A targeted search did not find the all-hook monotonicity or rank-three all-two-row assertion stated explicitly; both are direct representation-theoretic consequences and are included only as structural context, not separate rankings.