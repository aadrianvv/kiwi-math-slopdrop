# Belardo's signed polynomial-deck problem: counterexamples with different underlying graphs

**Theorem.** For every integer \(r\ge3\), there are two connected signed simple bipartite graphs on \(28r\) vertices, both \(8\)-regular, whose vertex-deleted adjacency characteristic polynomials are all identical (even across the two graphs), but whose full characteristic polynomials differ. Their underlying unsigned graphs are not isomorphic. In fact, putting \(n=14r\) and writing \(\chi_\pm\) for their characteristic polynomials with the signs specified below,
\[
                       \chi_+(x)-\chi_-(x)=-4^{n+1}.
\]

**Exact question and prior.** [Simić–Stanić, *Polynomial reconstruction of signed graphs*, LAA 501 (2016), 390–408](https://doi.org/10.1016/j.laa.2016.03.036) introduced the signed polynomial-deck problem and gave balanced/unbalanced signings of the **same** cycle as counterexamples. [Francesco Belardo, *Signed Graphs and Their Eigenvalues*, in *Mathematical Achievements of Slobodan Simić*, Akademska misao, Belgrade, 2019, p. 121](https://www.mi.sanu.ac.rs/novi_sajt/research/projects/Matematicka_dostignuca_S_Simica_print_fajl.pdf#page=131) explicitly asked for a counterexample in which the signed graphs do not share the underlying graph, a direction also stated by [Simić–Stanić, ELA 31 (2016), p. 742](https://journals.uwyo.edu/index.php/ela/article/download/1723/1723#page=3). Stanić's [2026 Cambridge monograph, Chapter 8, pp. 169–182](https://doi.org/10.1017/9781009853316.009) still reports no counterexamples beyond the same-cycle pair. The theorem answers Belardo's signed question, not the unsigned polynomial reconstruction conjecture. Searches by exact question, author, weighing matrix, polynomial deck and signed circulant did not locate an intervening example; direct Cinna/Kiwi code searches found ordinary-deck/edge-deck works but no overlap. The individual cyclic weighing filters are classical; compare [Arasu–Gordon–Zhang, *New nonexistence results on circulant weighing matrices*, §6](https://www.riversideresearch.org/uploads/2021ArasuGordonZhang-Reprint-CWPaper.pdf#page=13) for the same weight-four filters. We use them to realize two different simple graph supports with the required two-sided signed Gram matrices.

## 1. Two signed bipartite graphs with different supports

On the standard basis \(e_0,\dots,e_{n-1}\) let \(P_\pm e_j=e_{j+1}\) for \(j<n-1\), and \(P_\pm e_{n-1}=\pm e_0\). Thus \(P_\pm\) is orthogonal and \(P_\pm^n=\pm I\). Set
\[
\begin{split}
 U &=P_+^r,\qquad H=P_+^{7r},\qquad Q_+=(U-I)+H(I+U),\\
 S &=-P_-^{2r},\qquad q(s)=-1+s+s^2+s^4,\qquad Q_-=q(S),\\
 B_\pm&=Q_\pm(I+P_\pm),\qquad
 A_\pm=\begin{pmatrix}0&B_\pm\\ B_\pm^{\mathsf T}&0\end{pmatrix}.
\end{split}
\]
The involution \(H=H^{\mathsf T}\) commutes with \(U\); its \(+1\) and \(-1\) eigenspaces are \(U\)-invariant, and \(Q_+\) acts on them as \(2U\) and \(-2I\) respectively. Consequently \(Q_+Q_+^{\mathsf T}=4I\). Also \(S^7=I\) and \(S\) is orthogonal. In the group algebra of the cyclic group of order \(7\), \(q(s)q(s^{-1})=4\): the six nonzero ordered differences among \(1,2,4\) give every nonzero residue once, and so do the six ordered differences between \(0\) and \(1,2,4\), with opposite signs. Thus \(Q_-Q_-^{\mathsf T}=4I\).

As sums of signed shifts, \(Q_+\) has four supports at exponents \(T_+=r\{0,1,7,8\}\), while \(Q_-\) has four at \(T_-=r\{0,2,4,8\}\). In each case \(R_\pm=T_\pm+\{0,1\}\) has eight distinct residues modulo \(n\), because \(r\ge3\) and the four multiples of \(r\) are distinct modulo \(14r\). Therefore \(A_\pm\) is the signed adjacency matrix of a simple bipartite graph: every row and column in \(B_\pm\) has exactly eight nonzero entries, each \(+1\) or \(-1\). Both graphs are connected: the two shift exponents 0 and 1 alone give a spanning even cycle on the two parts.

The underlying graphs are not isomorphic. On each bipartition side, two distinct vertices have a common neighbor precisely when their difference in \(\mathbb Z/n\mathbb Z\) belongs to
\[
 R_\pm-R_\pm=(T_\pm-T_\pm)+\{-1,0,1\}.
\]
This holds for either side by negating differences, and opposite-side vertices never have a common neighbor. The three translates are in distinct classes modulo \(r\). After dividing by \(r\), \(T_+-T_+\) gives the six residues \(0,\pm1,\pm6,7\bmod14\), whereas \(T_--T_-\) gives all seven even residues. Thus the number of other vertices having a common neighbor with a vertex is 17 in the first graph and 20 in the second. This is an unsigned isomorphism invariant.

## 2. Identical vertex-deleted characteristic polynomials, different full ones

Each \(Q_\pm\) commutes with \(P_\pm\), its transpose also commutes, and \(Q_\pm^{\mathsf T}Q_\pm=Q_\pm Q_\pm^{\mathsf T}=4I\). Therefore
\[
 G_\pm:=B_\pm B_\pm^{\mathsf T}=B_\pm^{\mathsf T}B_\pm
               =4(2I+P_\pm+P_\pm^{\mathsf T}).
\]
Let \(C_\pm=P_\pm+P_\pm^{\mathsf T}\), the signed adjacency matrices of the length-\(n\) cycles with positive and negative total sign. The equal-block determinant identity (or singular values) gives
\[
 \chi_\pm(x)=\det(x^2 I_n-G_\pm)
            =4^n\det\!\left(\frac{x^2-8}{4} I_n-C_\pm\right).
\]
The two cycle characteristic polynomials differ by \(-4\) (positive cycle minus negative cycle): the only terms in the determinant sensitive to the signs are the two directed permutations traversing the full cycle, each contributing minus the total sign. All remaining terms use only fixed points and edge transpositions. This proves the displayed full-polynomial difference.

Deleting a vertex from the first part of \(A_\pm\) deletes a row in \(B_\pm\). If the resulting rectangular matrix is \(M\) of size \((n-1)\times n\), the new adjacency polynomial is
\[
 x\det(x^2 I_{n-1}-MM^{\mathsf T}).
\]
Here \(MM^{\mathsf T}\) is the corresponding principal deletion of \(G_\pm\); if the vertex is deleted in the other part, use \(M^{\mathsf T}M\) for the new \(n\times(n-1)\) block. In either case the principal deletion of \(C_\pm\) is a signed path on \(n-1\) vertices. Switching on a path makes every edge positive (choose signs successively along it). Hence all these polynomials, for all deleted vertices in both graphs, are exactly
\[
 x\,4^{n-1}\chi_{\mathrm{path}_{n-1}}\!\left(\frac{x^2-8}{4}\right).
\]

The construction uses a single general mechanism: any cyclic/negacyclic polynomial filters of the same weight, with no support collisions after multiplying by \(I+P_\pm\), preserve these deck and full-polynomial formulas with \(4\) replaced by their common weight. For example, taking \(n=7r\), \(r\ge2\), and filters \(q(P_+^r)\) and \(q(-P_-^r)\) instead gives further counterexamples with the *same* underlying \(8\)-regular graph, not a cycle. The different-support pair in the theorem is what settles the exact printed question.