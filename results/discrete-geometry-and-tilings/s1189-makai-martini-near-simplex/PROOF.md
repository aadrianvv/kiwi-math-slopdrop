# The exact minimum of strictly antipodal pairs near a simplex

**Source and scope.** Makai–Martini–Nguyên–Soltan–Talata, [*On the number of antipodal or strictly antipodal pairs ... III* (2021), printed p. 9](https://arxiv.org/pdf/2103.13182#page=9), ask to determine \(\underline{sa}^{\,s}_d(n)\) exactly for \(d+2\le n\le 2d-2\). This is the minimum number of unordered strictly antipodal pairs on an \(n\)-element set \(X=\operatorname{vert}P\) of a full-dimensional \(d\)-polytope \(P\). A pair is **strictly antipodal** when the two points are the unique minimum and maximum of one affine functional, equivalently the opposite parallel supporting hyperplanes meet \(P\) in those singleton vertices. The question concerns the number of such pairs, not the size of a fully antipodal family of positive-dimensional sets. Their Theorem 2.18 gives the general lower bound \(\binom{d+1}{2}-\binom{k}{2}\) for \(n=d+k\); Theorem 2.3(1) gives the upper bound \(\binom{d+1}{2}+k-1\) when \(2\le k\le\lfloor(2d-2)/3\rfloor\). The new lower bound here meets that upper bound throughout a uniform square-root-sized strip. It does not determine the remaining strip. Targeted searches by the exact 2021 problem, the few-vertex case and Gale methods, and the campaign's main rank and dot-research index found no exact prior, apart from the small cases credited in §5.

**Theorem.** For integers \(\ell\ge1\) and \(d\ge40\ell^2\),
\[
 \boxed{\ \underline{sa}^{\,s}_d(d+\ell+1)=\binom{d+1}{2}+\ell.\ }
\]
Moreover, in this range the strict-antipodality graph of every minimizing configuration contains a \(d+1\)-vertex simplex clique. Contracting that clique gives a tree on \(\ell+1\) vertices, retaining all edges with at least one endpoint outside the clique, including their multiplicities. For \(\ell=1\) the exact number in every dimension \(d\ge2\), and a full equality criterion in Gale coordinates, are given in §5.

## 1. The Gale test and coordinate leverage

Index the vertices \(x_i\), \(1\le i\le n=d+\ell+1\), and let
\[
 \mathcal G=\left\{g\in\mathbb R^n:\ \sum_i g_i=0,\quad \sum_i g_i x_i=0\right\}
\]
be the \(\ell\)-dimensional space of affine dependences. Every nonzero \(g\in\mathcal G\) has at least two positive and two negative coordinates: otherwise one vertex is a convex combination of the others. In particular, \(p(g)=\|g\|_1/2\) is strictly greater than each \(|g_i|\) for \(g\ne0\). Zero coordinate functionals are allowed.

Call a pair *bad* if it is not strictly antipodal. Then
\[
 \{i,j\}\text{ bad}\quad\Longleftrightarrow\quad
 \exists g\in\mathcal G\setminus\{0\},\quad |g_i-g_j|\ge p(g).
 \tag{1}
\]
To see this, the vectors of affine-functional values are precisely \(\mathcal G^\perp\). Prescribe \(-1\) at \(i\), \(1\) at \(j\), and strict values in \((-1,1)\) elsewhere. If \(v_h\in\mathcal G^*\) is the \(h\)-th coordinate functional, feasibility is \(v_i-v_j\in\sum_{h\ne i,j}(-1,1)v_h\). The other coordinates span \(\mathcal G^*\) because no nonzero dependence is supported on two indices. Thus the open zonotope is the interior of its closed analog, and its support function is \(\sum_{h\ne i,j}|g_h|\). Indeed the surjective linear image of the open cube is open, and any interior point can be dilated slightly while remaining in the closed image and then contracted back to the open cube. By supporting-hyperplane separation, failure means \(|g_i-g_j|\ge\sum_{h\ne i,j}|g_h|\) for some \(g\ne0\). The same-sign and zero cases cannot witness either test, since then \(|g_i-g_j|+|g_i|+|g_j|=2\max(|g_i|,|g_j|)<2p(g)\). For opposite signs the tests coincide. Orienting a witness by \(g_i>0>g_j\), (1) gives
\[
                    p(g)-g_i\le |g_j|.
 \tag{2}
\]

For any \(A\subseteq[n]\), put \(L_A(g)=\sum_{h\in A}|g_h|\). The coordinate leverages \(\lambda_{h,A}=\sup_{g:L_A(g)>0}|g_h|/L_A(g)\), \(h\in A\), obey
\[
                         \sum_{h\in A}\lambda_{h,A}\le\ell .
 \tag{3}
\]
If \(L_A\equiv0\) use zero leverages. Otherwise consider the restricted subspace \(\{g|_A:g\in\mathcal G\}\) with its \(\ell^1\) norm and choose a basis \(u_1,\ldots,u_r\) in the unit ball maximizing absolute determinant in any fixed coordinates; it has nonzero determinant. Replacing one vector by another point of the unit ball shows that every expansion coefficient of a unit-ball point has modulus at most 1. Therefore each coordinate leverage is bounded by \(\sum_s|u_s(h)|\); summing gives at most \(r\le\ell\). This uses the restricted space, so no nondegeneracy of the seminorm on \(\mathcal G\) is needed.

## 2. Many bad pairs force exactly \(\ell\) hubs and a simplex clique

Write
\[
 B_*=\binom n2-\binom{d+1}{2}-\ell=\ell n-\ell(\ell+3)/2.
\]
It suffices to analyze configurations with at least \(B_*\) bad pairs. Use (3) first on all coordinates, and let \(H\) be those with \(\lambda_{h,[n]}\ge1/4\), so \(|H|\le4\ell\). By (1) no pair outside \(H\) is bad. Put \(A=[n]\setminus H\), \(T=H\cup\{j\in A:\lambda_{j,A}>1/3\}\), so \(|T|\le7\ell\). Let \(I\subseteq H\) be the hubs that have some bad neighbor outside \(T\). Every bad pair not entirely inside \(T\) joins \(I\) to \([n]\setminus T\).

For every \(i\in I\) select one such neighbor \(j\) and one witness \(g^{(i)}\) positive at \(i\). Then (2) bounds the total positive mass outside \(i\) by \(L_A(g^{(i)})/3\); here \(L_A(g^{(i)})>0\) since \(g^{(i)}_j<0\). The row with the coordinates of \(g^{(i)}\) restricted to \(I\) has
\[
 g^{(i)}_i-\sum_{h\in I\setminus\{i\}}|g^{(i)}_h|
   = L_{[n]\setminus I}(g^{(i)})-2(p(g^{(i)})-g^{(i)}_i)
   \ \ge\ L_A(g^{(i)})/3>0. \tag{4}
\]
The row matrix is strictly diagonally dominant and invertible: applying it to a nonzero vector and selecting a largest-modulus coordinate shows that the corresponding result coordinate is nonzero. Hence the witness vectors are independent and \(|I|\le\ell\).

If \(|I|\le\ell-1\), the bad-edge count is at most
\((\ell-1)n+\binom{7\ell}{2}<B_*\) since \(n\ge40\ell^2+\ell+1\) and \(\binom{7\ell}{2}+\ell(\ell+3)/2=25\ell^2-2\ell\). Thus \(|I|=\ell\). Writing \(D\) for the number of missing bad edges from \(I\) to \([n]\setminus T\), the count is at most \(\ell(n-|T|)-D+\binom{|T|}{2}\). Consequently \(D\le25\ell^2-2\ell\). At least
\[
 n-|T|-D\ \ge\ 15\ell^2-4\ell+1\ >\ 3\ell+2
 \tag{5}
\]
vertices outside \(T\) are bad neighbors of every member of \(I\).

We now prove all pairs in \(J=[n]\setminus I\) are strictly antipodal. Fix different \(h,k\in J\). Apply (3) again, this time to \(A'=J\setminus\{h,k\}\). By (5), after excluding \(h,k\) and at most \(3\ell\) coordinates of leverage \(>1/3\) for \(A'\), some common bad neighbor \(j\in A'\) remains. Fix this one \(j\) for the new witnesses \(g^{(i)}\) to the pairs \(i,j\), \(i\in I\). As before \(p(g^{(i)})-g^{(i)}_i\le L_{A'}(g^{(i)})/3\), and \(L_{A'}(g^{(i)})>0\). Therefore the left side of (4) is now at least
\[
 |g^{(i)}_h|+|g^{(i)}_k|+L_{A'}(g^{(i)})/3.
 \tag{6}
\]
The witnesses form a basis of \(\mathcal G\) by strict dominance and \(|I|=\ell\). For a nonzero \(g=\sum_{i\in I} t_i g^{(i)}\), the triangle inequality applied with the diagonal term separated in each column gives
\[
 L_I(g)
 \ \ge\ \sum_{i\in I}|t_i|\left(g^{(i)}_i-\sum_{v\in I\setminus\{i\}}|g^{(i)}_v|\right)
 \ >\ |g_h|+|g_k|.
\]
The last inequality uses (6) and at least one \(t_i\ne0\). Thus \(\|g\|_1>2(|g_h|+|g_k|)\), excluding (1) for the pair. In addition, invertibility in (4) implies the map \(\mathcal G\to\mathbb R^I\) has zero kernel, so no nonzero affine dependence is supported on \(J\). Its \(d+1\) points form a simplex and a clique in the strict graph.

## 3. This simplex clique lies in a connected strict graph

The following elementary observation uses arbitrary polytopes. If a polytope edge \([x_i,x_j]\) joins two different components of the strict-antipodality graph, there is a disjoint parallel polytope edge \([x_{i'},x_{j'}]\) with \(i'\) in the component of \(i\) and \(j'\) in the component of \(j\). To see this, choose a normal \(u\) in the relative interior of the edge normal cone, avoiding all difference-orthogonality hyperplanes not containing the entire edge-normal hyperplane. This is possible since the cone has dimension \(d-1\). The maximizing face is exactly the chosen edge. Every tied pair at the minimum has a difference parallel to that edge by genericity. Hence the minimum is either a vertex or a parallel edge: three collinear vertices are impossible in convex position. Perturb \(u\) by small vectors of opposite sign along the edge, preserving strict gaps to vertices outside the two extremal faces. The two perturbations pick the two endpoints of the first edge as distinct unique maxima. If the minimum were a singleton it would connect them to one component. Thus it is an edge, and each perturbation gives one of the stated partner vertices as the unique minimum. The two exposed faces are disjoint because \(P\) is full-dimensional and \(u\ne0\).

Suppose there is a strict-graph component \(C\) disjoint from the clique \(J\), and fix \(i\in C\). The polytope edge degree at \(i\) is at least \(d\) (the full-dimensional vertex tangent cone has at least \(d\) extreme rays). Thus at least \(d-\ell+1\) polytope edges join \(i\) to vertices \(j\in J\). For each choose a parallel partner as above with \(i'\in C\setminus\{i\}\). We bound how many different \(j\) can occur.

* If \(j'\in J\), fix \(i'\) and write \(a,b\in\mathbb R^J\) for the simplex affine coordinate vectors of \(x_i,x_{i'}\). Parallelism has the form \(a-tb=e_j-te_{j'}\) with \(t\ne0\). The left side is never zero (its coordinate sum is \(1-t\), and \(a\ne b\)). Thus \(j\) belongs to its support, even when \(j=j'\). If only one \(t\) occurs there are at most two possible \(j\). If two distinct \(t\) occur, the supports of both \(a,b\) lie in the union of the two resulting supports of \(a-tb\), a set of at most four coordinates, by subtracting the equations off this union. All possible \(j\) lie there, even for other \(t\). So there are at most four \(j\) per \(i'\).
* If \(j'\notin J\), there are at most \((\ell-1)\ell\) pairs \((i',j')\) with both endpoints outside \(J\). For each fixed partner edge there is at most one \(j\) on the line through \(x_i\) parallel to it, since three collinear vertices are impossible.

In total there are at most \((\ell-1)(4+\ell)<d-\ell+1\) such \(j\), a contradiction. Hence the strict graph is connected. After contracting the simplex clique it has \(\ell+1\) vertices and at least \(\ell\) remaining edges. This proves the asserted lower bound. At equality there are exactly \(\ell\) remaining edges, so the contracted multigraph is a tree.

## 4. Upper construction (known mechanism)

For completeness, realize the simplex-facet construction of Makai et al., proof of Theorem 2.3, in Gale coordinates. Take \(d+1\) simplex vertices and, for each of \(\ell\) distinct indices \(i\) among them, add one point \(y_i\) with barycentric coordinate \(-\eta\) at \(i\) and \(a=(1+\eta)/d\) at every other simplex vertex. Choose \(\eta>0\) so small that \(a<1,\ \eta\le a,\ \eta+a<1\). Each old vertex uniquely maximizes its coordinate, and \(y_i\) uniquely minimizes coordinate \(i\); all are vertices. The dependence with value \(1\) on \(y_i\), \(+\eta\) at \(i\), \(-a\) at the other simplex vertices and zero on the other added points witnesses that \(y_i\) is bad with every old vertex except possibly \(i\), by (1). Subtracting two such dependences yields positive mass \(1+\eta+a<2\) and values \(1,-1\) on those two added points; they are bad. Thus there are at most \(\binom{d+1}{2}+\ell\) strict pairs. This completes the proof throughout the stated range.

## 5. One extra vertex in all dimensions, including equality

For \(n=d+2\), normalize the single dependence so that its positive coordinates and absolute negative coordinates each sum to 1. Denote these weight lists by \((a_i)\), \((b_j)\); each has length at least two. By (1) the bad edges are exactly opposite-sign pairs with \(a_i+b_j\ge1\).

If two bad edges are disjoint, their four weights already total at least 2, so the two sign classes each have size two and all other coordinates are zero. In this \((2,2)\) case the number of bad edges is at most four, with equality exactly for all four weights \(1/2\): the inequality for the two smallest weights forces both minima to equal \(1/2\). Otherwise the bad graph has no two disjoint edges and is bipartite, hence is a single star (possibly empty), with at most \(d\) edges. A star with \(d\) edges is possible exactly when the sign counts are \((d,2)\) up to exchange, with no zeros, and the larger of the two weights in the size-two class is at least \(1-\min_i a_i\) where \((a_i)\) are the \(d\) weights. Necessity follows from total vertex count \(d+2\) and degree \(d\); sufficiency follows from the edge criterion. For example the \(d\) weights can all be \(1/d\) and the other two \(1-1/(2d)\) and \(1/(2d)\). These signed data are realizable: choose a basis of the dependence's orthogonal space with the all-ones vector as one row and use the other \(d\) rows as point coordinates. The affine hull is full and every point is extreme, since a failure of distinctness or of extremality would produce a dependence with at most one positive or at most one negative coordinate, impossible in this one-dimensional space.

Thus for every \(d\ge2\),
\[
 \underline{sa}^{\,s}_d(d+2)=\binom{d+2}{2}-\max\{d,4\}.
\]
For \(d=2,3\) the only equality pattern is the balanced \((2,2)\) support plus zero coordinates, a (possibly iterated) pyramid over a parallelogram. For \(d=4\) that and the star pattern both occur. For \(d\ge5\) only the star pattern occurs. The small numerical cases \(d=2,3,4,5\) are known (for \(d=3,4,5\) see Makai et al. Proposition 2.5, Theorem 2.9 and Corollary 2.19); the first open diagonal starts at \(d=6\). Proposition 2.5 already gives the pyramid equality case for \(d=3\), and Theorem 2.9 lists both types of constructions for \(d=4\).