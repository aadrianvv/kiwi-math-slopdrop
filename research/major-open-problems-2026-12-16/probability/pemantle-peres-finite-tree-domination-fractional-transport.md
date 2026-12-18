# A polynomial-size fractional transport criterion for finite-tree domination

Research manuscript; internally proof-checked, not externally refereed. This strengthens the [recursive cone theorem](pemantle-peres-finite-tree-domination-linear-program.md), in the setting of Pemantle–Peres (1994) and Pemantle (1995). At any fixed terminal height \(H\), discard all vertices not lying on a root-to-level-\(H\) path of their own tree. If \(T'\) has no such path, \(T\) dominates \(T'\) automatically; if only \(T\) has no such path, domination fails. With both trees nonempty after pruning, write \(T_\ell,T'_\ell\) for their level-\(\ell\) vertices, \(x^+\) for the children of \(x\), and \(\operatorname{par}(y')\) for the parent of \(y'\). Then \(T\) dominates \(T'\) at height \(H\) **if and only if** there exist nonnegative weights \(w_{xy}\) for pairs at equal depth, satisfying
\[
\begin{split}
w_{\rho,\rho'}&=1,\\
\sum_{y\in T'_\ell}w_{xy}&\le1\qquad(x\in T_\ell),\\
\sum_{x'\in x^+}w_{x'y'}&=w_{x,\operatorname{par}(y')}
 \qquad(x\in T_\ell,\ y'\in T'_{\ell+1},\ \ell<H).
\end{split}
\tag{1}
\]
Column sums are automatically one, by induction from the root. Equivalently this is a nonnegative level-preserving matrix with root weight one, row sums at most one, and \(A_T w=w A_{T'}\) for the directed parent-to-child adjacency matrices. The coefficient matrices of (1) have entries in \(\{0,1,-1\}\) and \(O(|T||T'|)\) scalar variables and constraints; this is polynomial time in the full finite-tree input with **no height bound**. The literal 1994 convention quantifies all truncations and is decided by running (1) at each terminal depth, pruning separately each time. No infinite-input decision claim is made.

## 1. A weighted dual of the support-plane cone

Let \(C\subseteq\mathbb R_{\ge0}^m\) be a closed convex cone with one strictly positive vector. Let \(D(C)\) be the cone of minima from (1) of the recursive note: its elements are coordinatewise minima of finitely many vectors \(a_i\mathbf1+u^{(i)}\), \(u^{(i)}\in C\), all offsets nonnegative and at least one offset zero. Give positive-side occurrences \(i\in I\) coordinate indices \(p(i)\in[m]\) and weights \(\alpha_i\ge0\), and negative-side occurrences \(j\in J\) coordinate indices \(n(j)\in[m]\) and weights \(\beta_j\ge0\); indices may repeat. Then
\[
\sum_i\alpha_i v_{p(i)}\ge\sum_j\beta_j v_{n(j)}
\quad\text{for all }v\in D(C)
\tag{2}
\]
is equivalent to existence of \(\pi_{ij}\ge0\) with
\[
\sum_i\pi_{ij}=\beta_j,\qquad
\sum_j\pi_{ij}\le\alpha_i,\qquad
\alpha_i e_{p(i)}-\sum_j\pi_{ij}e_{n(j)}\in C^*\quad(i\in I),
\tag{3}
\]
where \(C^*=\{z:\langle z,u\rangle\ge0\text{ for all }u\in C\}\).

For sufficiency choose a touching plane \(a_i+u^{(i)}\) for each positive coordinate \(v_{p(i)}\), with \(v_{n(j)}\le a_i+u^{(i)}_{n(j)}\). Each row of (3) gives \(\alpha_i v_{p(i)}-\sum_j\pi_{ij}v_{n(j)}\ge0\), and summing uses the column sums.

For necessity introduce a dummy row \(0\) with \(a_0=0\) and \(u^{(0)}\in C\). Consider arbitrary planes \(a_i+u^{(i)}\), \(i\in I\), with \(a_i\ge0\) and \(u^{(i)}\in C\). Their minimum together with the dummy plane is in \(D(C)\). By (2), inflating each positive contribution to its own arbitrary plane still gives
\[
\sum_i\alpha_i(a_i+u^{(i)}_{p(i)})
\ \ge\ \sum_j\beta_j\min_{i\in I\cup\{0\}}
                      (a_i+u^{(i)}_{n(j)}).
\tag{4}
\]
Write the right side as a minimum over the compact product \(\mathcal S\) of column simplices: all nonnegative matrices on \((I\cup\{0\})\times J\) with column sums \(\beta_j\). Thus (4) says that for every plane parameter in the closed convex cone \(K=\mathbb R_+^{I}\times C^{I\cup\{0\}}\), the maximum over \(\pi\in\mathcal S\) of its pairing with the coefficient tuple
\[
 \left(
   \big(\alpha_i-\textstyle\sum_j\pi_{ij}\big)_{i\in I},\
   \big(\alpha_i e_{p(i)}-\textstyle\sum_j\pi_{ij}e_{n(j)}\big)_{i\in I},\
   -\textstyle\sum_j\pi_{0j}e_{n(j)}
 \right)
\tag{5}
\]
is nonnegative. The set of tuples (5) is compact and convex. If disjoint from the closed convex cone \(K^*\), strict separation gives a linear functional with its supremum over the tuple set strictly below its infimum over \(K^*\). Finiteness of the infimum forces the functional to belong to \((K^*)^*=K\), and then the infimum is zero. This contradicts (4). Hence some tuple is in \(K^*\). Its final component belongs to \(C^*\), so by testing the one strictly positive vector of \(C\), each \(\pi_{0j}=0\). The other components are exactly (3). This proves the weighted equivalence without requiring any distinctness of the coordinate indices.

## 2. Unrolling one transport per actual positive vertex

For a vertex \(x\) of \(T\) at depth \(\ell\), compare its rooted continuation with a weighted combination of the continuations at the current \(T'\) vertices. In the log-failure variables, the test for given current row \(w_{xy}\) is
\[
                  u_x-\sum_{y\in T'_\ell} w_{xy}u_y\ge0
\tag{6}
\]
on the height-\(H-\ell\) cone for those rooted shapes. If there is more than one level remaining, use \(C_h=M_hD(C_{h-1})\). Then testing (6) is exactly (2) with one positive occurrence of weight one for each actual child \(x'\) of \(x\), and one negative occurrence of weight \(w_{x,\operatorname{par}(y')}\) for each actual \(y'\in T'_{\ell+1}\). Repeated shapes just repeat a coordinate index; this is allowed in §1. The cone \(C_{h-1}\) has one all-positive vector, because all its tested subtrees have a full remaining path after pruning: take, for instance, a target accepting a fixed first-label event of probability strictly between zero and one, with no further restrictions. Applying (3), with \(\pi_{x'y'}=w_{x'y'}\), gives the row and column constraints in (1) and, separately for each child \(x'\), its own next test (6). Although several modules may refer to the same negative-side shape or actual vertex, their coefficients are separate; their only designated coupling is the flow equation from their own parent in (1). The positive continuation trees are literally disjoint under their respective parent, so no row is defined by two modules.

When one level remains, the cone is the degree ray, so (6) is precisely \(\deg(x)\ge\sum_y w_{xy}\deg(y)\). This is equivalent to distributing the prescribed column masses \(w_{x,\operatorname{par}(y')}\) among the \(\deg(x)\) child rows with capacities one: there are no lower shape constraints at terminal vertices, and only total capacity matters. Starting with \(w_{\rho,\rho'}=1\), recursively applying the equivalences proves (1) in both directions. If \(H=0\), there are no continuation checks and comparison is trivial.

This gives an elementary fractional parent-transport characterization, including all repeated multiplicities, not just a comparison of level sizes. The independent finite-label witnesses from the recursive theorem still certify failure. No further statement about graded graphs with merging paths is implied.