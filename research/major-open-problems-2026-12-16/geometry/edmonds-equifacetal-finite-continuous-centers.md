# Continuous simplex centers distinguish every non-equifacetal simplex

Allan L. Edmonds's [*The center conjecture for equifacetal simplices*, Adv. Geom. 9 (2009), 563–576](https://doi.org/10.1515/advgeom.2009.027), Definition 1 and §§3.2–3.3 (printed pp. 565–567; [author full-text copy](https://www.researchgate.net/publication/243105743_The_center_conjecture_for_equifacetal_simplices)), defines a center to lie in the affine span and to be continuous, invariant under vertex relabeling and equivariant under Euclidean isometry. Version 1 says a simplex with a unique center is equifacetal. Version 2 asks for a finite list of continuous centers, independent of the simplex, whose common coincidence characterizes equifacetality. Edmonds treats a concrete list in dimensions at most six. Prieto-Martínez [arXiv:2301.09945v2, §§4–5](https://arxiv.org/html/2301.09945v2#S5) proves a variant for centers not required to be continuous and explicitly leaves the original continuous problem. Here is an explicit finite rational-analytic list in every dimension, so both Versions 1 and 2 hold. The centers even lie in the relative interior and are equivariant under all similarities. Version 3 concerns a particular perimeter/incenter list, not the existence of a finite list; it is separate.

Let \(S=[v_1,\ldots,v_n]\) be a nondegenerate \(d\)-simplex, \(n=d+1\ge2\), in any Euclidean ambient dimension at least \(d\). Let \(E=\binom{[n]}2\) and put
\[
 a_{jk}=\frac{\|v_j-v_k\|^2}{\sum_{p<q}\|v_p-v_q\|^2}.
\]
Use formal variables \(T,(Z_e)_{e\in E}\). For each vertex \(i\) form the pointed distance-orbit polynomial
\[
 P_i(T,Z)=\prod_{\substack{\pi\in\mathfrak S_n\\ \pi(1)=i}}
 \left(T-\sum_{\{j,k\}\in E} Z_{\{j,k\}}\,a_{\pi(j)\pi(k)}\right).
 \tag{1}
\]
All products have exactly \((n-1)!\) factors. Relabeling the input simplex merely relabels the entire tuple \((P_i)_i\); the formal variables used inside each pointed polynomial do not change. Each \(P_i\) is unchanged by any spatial similarity.

**Pointed orbit separation.** If a distance-preserving vertex permutation \(\sigma\) sends \(i\) to \(j\), the map \(\pi\mapsto\sigma\pi\) identifies the factors of \(P_i\) and \(P_j\). Conversely suppose \(P_i=P_j\). Regard the products as polynomials in \(T\) over the field \(\mathbb R(Z_e:e\in E)\) of **rational functions** in the \(Z_e\) (equivalently use unique factorization over \(\mathbb R[T,(Z_e)]\)). Any factor belonging to a labeling \(\pi(1)=i\) is identical to one belonging to a labeling \(\tau(1)=j\), counted with multiplicity if needed. Equality of the \(Z_e\)-coefficients says \(a_{\pi(u)\pi(v)}=a_{\tau(u)\tau(v)}\) for every pair \(u,v\). Thus \(\tau\pi^{-1}\) preserves all distances and sends \(i\) to \(j\). Since the vertices are affinely independent, any such permutation is realized by an isometry of their span, and then of ambient space by fixing the orthogonal complement. Therefore
\[
 P_i=P_j \quad\Longleftrightarrow\quad i,j\text{ lie in one vertex orbit.}
 \tag{2}
\]
Edmonds [*The geometry of an equifacetal simplex*, Thm. 3.3](https://arxiv.org/abs/math/0408132) proves that equifacetality is exactly vertex-transitivity. The nontrivial direction can also be seen directly here: if two vertex-deleted colorings are isomorphic, the common total edge multiset forces the deleted vertices to have equal incident length multisets, and equifacetality makes this true for every pair. For a color-preserving isomorphism between the two remaining complete graphs, the color of each edge to the deleted vertex is then recovered by subtracting the remaining incident multiset from the common full incident multiset. So the isomorphism extends.

**Centers.** For each monomial \(M\) of degree \((n-1)!\) in \((T,Z)\), set \(c_i=[M]P_i\), \(\bar c=n^{-1}\sum_j c_j\), \(b_i=c_i-\bar c\), and define
\[
 \Phi_M(S)=\sum_{i=1}^n\left(\frac1n+
       \frac{b_i}{2n(1+\sum_j b_j^2)}\right)v_i .
 \tag{3}
\]
The barycentric weights sum to one and are strictly positive, since \(2|b_i|\le 1+b_i^2\). Their whole tuple relabels with the vertices, and the weights are similarity-invariant; this proves the required span, permutation and similarity properties. The weights are rational functions of the coordinate variables with only positive denominators on the domain, hence continuous and real analytic there. The affine independence of the \(v_i\) gives
\[
 \Phi_M(S)=\frac1n\sum_i v_i
 \quad\Longleftrightarrow\quad b_1=\cdots=b_n=0.
 \tag{4}
\]
Include the centroid as the first center. Equations (2)–(4) make coincidence of the entire finite list equivalent to vertex-transitivity and hence to equifacetality. For \(d=0\) the centroid by itself suffices.

Finally, any center in Edmonds's definition, whether from (3) or not, is fixed by every isometry of \(S\). Its barycentric coordinates must be constant along each vertex orbit. When the action is transitive this forces the centroid, proving the other direction of uniqueness. No extension to degenerate point tuples is needed by Definition 1, and this note does not rely on the discontinuous orbit choice in the 2023 paper.