# Kalai bounds for symmetric edge polytopes: dense graphs and retained-edge gluing

Let \(G\) be a connected simple graph on \(n\ge2\) vertices. Its symmetric edge polytope \(\operatorname{conv}\{\pm(e_i-e_j):ij\in E(G)\}\) and its polar, the polytope \(L_G\) of Lipschitz potentials modulo additive constants, both have dimension \(d=n-1\). Write \(s(P)\) for the number of nonempty faces including \(P\). Polarity preserves \(s\) by exchanging the proper nonempty faces.

## 1. Dense graphs, with no bipartiteness restriction

For a map \(\ell:V\to\{-1,0,1\}\), put \(x_i=\ell(i)/2\) modulo constants. These are Lipschitz potentials. The oriented tight edges at \(x\) are exactly the edges from a vertex labelled \(-1\) to one labelled \(1\), oriented by increasing potential. Require every nonzero label to be incident with such an edge. Then the oriented tight-edge set recovers all nonzero labels and hence the whole labelling (the zero labelling gives the empty tight set). Since the equality set of the inequalities at a point identifies its unique relative-interior face, these labellings give different faces. For independent uniform ternary labels, the probability of a nonzero label at \(v\) with no opposite neighbour is \(\frac23(\frac23)^{\deg v}\). By a union bound,
\[
s(L_G)\ \ge\ 3^n\left(1-\frac23\sum_{v\in V}(2/3)^{\deg v}\right).
\]
Thus Kalai's bound holds whenever \(\sum_v(2/3)^{\deg v}\le1\), in particular when minimum degree is at least \(\log_{3/2}n\). This only uses a subset of the faces; no bipartiteness, lattice enumeration or shortest-path assumption is needed.

## 2. A sharp product inequality for gluing on a retained edge

An edge \(e=uv\) is tight at every vertex of \(L_G\) if and only if it belongs to no odd cycle. To see the vertex criterion, active equations of the form \(x_j-x_i=\pm1\) have a one-dimensional common translation for each tight-graph component. With the common translation removed, their affine rank is full exactly if that graph is connected. If \(e\) is slack at a vertex, a simple tight path connects \(u\) and \(v\); the prescribed increments are in \(\{\pm1\}\). A slack endpoint difference is therefore zero and the path length is even, giving an odd cycle with \(e\). Conversely, extend the even path obtained from an odd cycle by removing \(e\) to a spanning tree and use its two-colour \(\{0,1\}\) labelling. It is feasible on the whole graph and tight on the tree, hence a vertex, with \(e\) slack.

Let \(G_1,G_2\) meet in a common edge \(e\) and its endpoints only; keep \(e\) in the glued graph. Suppose \(e\) belongs to no odd cycle in either, true for all choices in bipartite graphs. With \(x_u=0\) and \(t=x_v\), each \(L_{G_i}\) is the twisted prism over its \(t=1\) fibre \(A_i\): the \(t=-1\) fibre is \(-A_i\) in the remaining coordinates, and every vertex is in one of these fibres. Because the interpolation coefficient \((1+t)/2\) is common to both factors, the glued Lipschitz polytope is exactly the twisted prism over \(A_1\times A_2\). The fibre \(A_i\) is full-dimensional in its hyperplane: use \(t=1\) and set every other potential to \(1/2\), making all other edge inequalities strict.

For any polytope \(A\), the nonempty face count of its twisted prism is
\[
2s(A)+s(A-A).
\]
Indeed each top or bottom face is any face of \(A\) or \(-A\) (including the entire top/bottom). For a lateral face a linear objective on the horizontal coordinates exposes faces of \(A\) and \(-A\), and the vertical coefficient is uniquely chosen so these two supporting levels tie. Distinct ordered pairs of exposed faces correspond to distinct proper nonempty faces in the Minkowski sum, because an exposed face of \(A-A\) determines its summand faces: fixing one exposed decomposition, any other exposing direction has both summand inequalities at equality on the fixed summand faces, then the reverse inclusion follows symmetrically. The full face corresponds to the full difference body.

Write \(a_i=s(A_i)\) and \(b_i=s(A_i-A_i)\). The normal fan of the difference body refines that of \(A_i\), hence \(b_i\ge a_i\): pick a full-dimensional subcone inside the relative interior of each normal cone, of the same relative dimension. Face counts multiply under Cartesian products. Consequently the glued count is
\[
b_1b_2+2a_1a_2
=\frac{(b_1+2a_1)(b_2+2a_2)}3+\frac23(b_1-a_1)(b_2-a_2).
\]
Thus the Kalai bound is closed under retained-edge clique sums in the stated situation; the dimension is \(d_1+d_2-1\). It is also closed under gluing at a single vertex, because this is an ordinary Cartesian product of the potential polytopes. Neither assertion requires any facial inequality outside the constituent graphs. The formula requests no extra term if at least one fibre has the same face count as its difference body.

## 3. Even cycles, and edge addition is not monotone

For a cycle of length \(2m\), \(m\ge2\), edge increments identify \(L_G\) with the cube section \([-1,1]^{2m}\cap\{\sum y_i=0\}\). A relative-interior face is a ternary assignment of fixed \(+1\), fixed \(-1\), and free entries. It is feasible exactly when both fixed sign counts are \(<m\), or both equal \(m\) (vertices). This is because the free-coordinate sum can realize precisely the open interval \((-r,r)\) when \(r>0\). Thus the ratio \(s(L_G)/3^{2m}\) is
\[
1-2p_m+2c_m,\qquad
p_m=\Pr\{\operatorname{Bin}(2m,1/3)\ge m\},\quad
c_m=\binom{2m}{m}/3^{2m}.
\]
It is \(1/3\) at \(m=2\) and increases strictly. Let \(a_m=2^m c_m\) be the mass at \(m\) in that binomial law; the mass at \(m-1\) is \(2m a_m/(m+1)\). Adding two Bernoulli trials gives \(p_m-p_{m+1}=[4-2m/(m+1)]a_m/9\), whereas \(c_m-c_{m+1}=[5+2/(m+1)]c_m/9\). The former is larger for \(m\ge2\). Therefore all graphs obtained by vertex gluing and retained-edge gluing from even cycles and single edges satisfy the \(3^d\) inequality.

Edge addition itself is not monotone. Start with \(C_6\) in \(K_{3,3}\) by removing the three matching edges \((0,3),(1,4),(2,5)\); add back \((0,3)\). The f-vectors of the potential polytopes, including the full polytope, are respectively
\[
(20,90,120,60,12,1),\qquad (18,72,102,60,14,1).
\]
Their totals are 303 and 267, both above \(3^5=243\). These counts can be replayed by enumerating the \(\{\pm1\}\) increments on a spanning tree rooted at 0, keeping exactly the potentials with increments of absolute value 1 on every edge (the bipartite vertex criterion in §2), and closing their active signed-edge masks under intersections. An active mask with \(c\) connected components of its underlying spanning graph has dimension \(c-1\).

The [standalone exact replay](kalai-symmetric-edge-glue-replay.py) checks both displayed vectors directly.

## Literature boundary

[Mori–Mori–Ohsugi, Extremal facet counts for symmetric edge polytopes, arXiv:2612.21463, §§3.2–3.3 and Proposition 3.4](https://arxiv.org/abs/2612.21463) give exact retained-edge formulas for facet labelings and cite the bipartite tightness observation. [D'Alì–Delucchi–Michałek, Many faces of symmetric edge polytopes](https://arxiv.org/abs/1910.05193), Lemma 32, also gives the bipartite parity fact. [Chen–Davis–Korchevskaia, Facets and facet subgraphs](https://arxiv.org/abs/2107.12315) develop the tight-subgraph description. The cited retained-edge counts are single-face-dimension results; the formula above is for all dimensions together. The even-cycle case is also a central cube section; [Central hyperplane sections of Hanner polytopes and Kalai’s 3^d conjecture](https://aixiv.online/abs/2611.03505) treats that geometric route more generally. The result here is the closure statement and the elementary sufficient degree criterion, not unrestricted Kalai or the full graphical case. Priority screening remains provisional.
