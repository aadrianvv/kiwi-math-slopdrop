# The second projection upper inclusion for regular zonotopes, with outerplanar equality in projection volume

Research draft, 19 December 2026. [Saroglou 2015, Conjecture 1.3](https://www.sciencedirect.com/science/article/pii/S0196885815000354) asks whether every zonoid \(Z\subset\mathbb R^d\), \(d\ge3\), satisfies \(\Pi^2 Z\subseteq 2^d|Z|^{d-2}Z\), with equality of bodies precisely for the Weil products. Here \(\Pi\) is the ordinary hyperplane projection body, not its polar. We prove the conjecture on the full class of zonotopes with a regular generator matroid, equivalently all face-to-face translationally tiling zonotopes. The matroid class is strictly narrower than arbitrary zonotopes in dimensions at least four. We also classify equality in the different problem \(P_d(Z):=|\Pi Z|/|Z|^{d-1}\le2^d\) on this whole class.

**Theorem.** Suppose \(Z=\sum_i[-a_i v_i,a_i v_i]\), where \(a_i>0\), \(v_i\in\mathbb Z^d\) span, and every maximal minor of the \(v_i\) is \(0,1,\) or \(-1\). Then
\[
 \Pi^2 Z\ \subseteq\ 2^d|Z|^{d-2} Z,\qquad P_d(Z)\ \le\ 2^d. \tag{1}
\]
The following conditions are equivalent:
1. \(P_d(Z)=2^d\).
2. The signed primitive facet normals of \(Z\) are unimodular (all maximal minors \(0,\pm1\)).
3. The generator matroid has no \(M(K_4)\) or \(M(K_{2,3})\) minor.
4. After ignoring zero generators, the generator matroid is the cycle matroid of an outerplanar multigraph (parallel edges allowed).
5. \(\Pi Z\), as well as \(Z\), is a face-to-face translational tile.

The first inclusion in (1) is equality of bodies precisely for the affine products of segments and centrally symmetric hexagons in this class (two-dimensional parallelograms may be split into segments). In particular, pointwise support equality at **all facet normals** of \(Z\), equivalent here to \(P_d(Z)=2^d\), need not be equality of bodies.

A real representation of a regular matroid can be brought to the displayed unimodular form by rescaling its columns and using an invertible linear change of coordinates, and a zonotope tiles space face-to-face by translations iff its generator matroid is regular; see [Deza–Grishukhin, arXiv:math/0203124, pp. 2, 6–7 and Theorem 1](https://arxiv.org/pdf/math/0203124#page=6) (which credits the earlier White and Björner–Ziegler statements). The rescalings are absorbed into \(a_i\). Also \(\Pi(AZ)=|\det A|A^{-T}\Pi Z\), hence \(\Pi^2(AZ)=|\det A|^{d-2}A\Pi^2 Z\) and \(P_d(AZ)=P_d(Z)\), so (1) has the claimed affine scope.

## 1. Two adjugate identities and the inequality

Set \(M=\sum_i a_i v_i v_i^\top\), positive definite. The zonotope determinant formula, Cauchy–Binet, and \(|b|=b^2\) for \(b=0,\pm1\) give
\[
 |Z|=2^d\sum_{|B|=d}\left(\prod_{i\in B}a_i\right)|\det(v_i:i\in B)|=2^d\det M.
\]
For \(I\) a \((d-1)\)-subset in increasing index order, \(n_I=*(\bigwedge_{i\in I}v_i)\) is its integral cross product, and \(s_I=\prod_{i\in I}a_i\). Projection of a zonotope onto \(x^\perp\) in the zonotope determinant formula gives \(\Pi Z\) as the sum of centered segments with generators \(2^{d-1}s_I n_I\). In fact
\[
 N:=\sum_I s_I n_I n_I^\top=\operatorname{adj}M. \tag{2}
\]
For any \(x\), apply Cauchy–Binet to \(\det(M+t xx^\top)\) and compare the coefficient of \(t\), which is \(\sum_I s_I\det(v_I,x)^2=x^\top\operatorname{adj}(M)x\). Every nonzero \(n_I\) is a facet normal: the face in that direction is a translate of the Minkowski sum of all generator segments orthogonal to \(n_I\), and their span has dimension exactly \(d-1\). Conversely every facet normal is parallel to an \(n_I\). The nonzero \(n_I\)'s are primitive since \(I\) extends to a basis of determinant \(\pm1\).

Test (1) in a facet normal \(x=n_J\ne0\), using homogeneous support functions. Any determinant \(\det(n_{I_1},\ldots,n_{I_{d-1}},x)\) is an integer, so its absolute value is at most its square. The same coefficient-of-\(t\) argument applied to \(N\) yields
\[
\begin{aligned}
 h_{\Pi^2 Z}(x)
 &=2^{d(d-1)}\sum_{I_1<\cdots<I_{d-1}}
      s_{I_1}\cdots s_{I_{d-1}}|\det(n_{I_1},\ldots,n_{I_{d-1}},x)|\\
 &\le2^{d(d-1)}x^\top\operatorname{adj}(N)x\\
 &=2^{d(d-1)}(\det M)^{d-2}x^\top Mx
 = 2^d|Z|^{d-2}h_Z(x).
\end{aligned}
\]
The identity \(\operatorname{adj}(\operatorname{adj}M)=(\det M)^{d-2} M\) follows by inversion; the last step uses \(\langle v_i,n_J\rangle\in\{0,\pm1\}\) for each \(i\). Testing all facets suffices for containment. Repeated directions among the \(n_I\)'s cause no issue: determinants with collinear columns vanish.

For completeness the exact volume slack is
\[
 2^d-P_d(Z)=\frac{2^d}{(\det M)^{d-1}}
 \sum_{I_1<\cdots<I_d}s_{I_1}\cdots s_{I_d}
 \bigl(\det(n_{I_1},\ldots,n_{I_d})^2-|\det(n_{I_1},\ldots,n_{I_d})|\bigr).
 \tag{3}
\]
Indeed \(\det N=(\det M)^{d-1}\), and \(|\Pi Z|=2^{d^2}\) times the sum using absolute determinants. Thus the volume bound and equivalence 1–2 follow, because all weights are positive. The pointwise proof also shows that equality at every facet normal means exactly the vanishing of every summand of (3).

## 2. Passing from integer normals to the matroid

We use the following elementary uniqueness observation. Normalize a unimodular representation to \([I\mid A]\) using one basis; this is an integral determinant-\(\pm1\) change. All square minors of \(A\) are maximal minors of the whole matrix with identity columns completing them. In particular its entries are \(0,\pm1\). Two such normalized representations of the same regular matroid have the same entry support by the fundamental circuits of the basis. In a chordless cycle of the bipartite row-column support graph, the cycle submatrix has exactly two nonzero permutation monomials, each \(\pm1\); unimodularity forces them to cancel. Therefore the product of entry sign ratios from the two representations is 1 on each chordless cycle and hence on every cycle by splitting at chords. Assign row and column signs along spanning forests of the support graph to align both representations (and change the basis column signs to restore the normalized identity). The same proof works when only the first normalized representation is known to be unimodular and the second already has entries \(0,\pm1\): its cycle subdeterminant is zero because the corresponding maximal minor is zero in the first representation and both represent the same matroid. It is then also unimodular. In particular condition 2 is independent of the chosen unimodular generator representation, since normals transform by the inverse transpose up to sign.

The property in condition 2 is minor closed. For a rank-preserving deletion all new facet normals come from a subset of the original normals. If deleting a coloop, or contracting any nonloop, put the contracted column at \(e_d\) by choosing a unimodular basis containing it and use the first \(d-1\) coordinates for the contraction. The nonzero normals of the contraction lift to original normals of the form \((n'_I,0)\), by wedging with \(e_d\). Append the old normal \(e_d\), available from the other \(d-1\) basis columns, to their determinant tests to conclude unimodularity. Deleting a coloop is represented by the same restriction because the remaining columns are in the first \(d-1\) coordinates. A loop can be ignored. The property is also equivalent to its validity in each direct matroid summand: a combined basis is unimodular, in its coordinates the summands occupy complementary coordinate subspaces, and any rank-\((d-1)\) span is deficient in precisely one summand. Thus the normal system is the direct union of the summand normal systems. The rank-one convention uses the empty wedge as a primitive normal, giving the immediate interval case.

## 3. Outerplanarity

For a connected graph, use the standard incidence representation with one root row deleted. A nontrivial vertex bipartition \(S,S^c\) with both induced sides connected is a bond partition; orient \(S\) not to contain the root. Its primitive normal is the indicator of \(S\) in the remaining rows. To see the identification, edges with zero pairing are exactly those within the two sides, and have rank \((|S|-1)+(|S^c|-1)=d-1\); if a facet normal has rank-\((d-1)\) zero-edge support, that graph has exactly two connected components, on each of which the normal's vertex potential is constant. Normalization follows by pairing with a crossing edge.

The matroids \(M(K_4)\) and \(M(K_{2,3})\) fail condition 2. For \(K_4\), root at the fourth vertex, and use the normals of two-element sets \(\{1,2\},\{1,3\},\{2,3\}\); the determinant has absolute value 2. For \(K_{2,3}\), put color classes \(\{a,b\}\), \(\{x,y,z\}\) and root at \(b\). The sets \(\{a,x\},\{a,y\},\{a,z\},\{a,x,y,z\}\) all give bonds and their four indicator columns have absolute determinant 2 (subtract the sum of the first three columns from the fourth). Thus 2 implies 3 by minor closure.

Conversely, a regular matroid has no \(U_{2,4}\) minor. [Brylawski 1971, Theorem 7.6](https://doi.org/10.1090/S0002-9947-1971-0288039-7), also [Oxley, Theorem 2.1](https://www.math.lsu.edu/~oxley/Crapos-beta-invariant.pdf#page=3), says that a connected matroid with at least two elements and no \(U_{2,4}\) or \(M(K_4)\) minor is a series–parallel extension of a one-element rank-one matroid. In particular it is graphic (parallel extension duplicates an edge and series extension subdivides an edge). Account for one-element matroid components by edges and loops. If a representing graph were nonouterplanar, [Chartrand–Harary 1967, Theorem 1, p. 436](https://www.numdam.org/item/AIHPB_1967__3_4_433_0.pdf#page=5) gives a subdivision of \(K_4\) or \(K_{2,3}\) in its simplification; deleting other edges and contracting subdivision edges gives a corresponding cycle-matroid minor. This contradicts 3. Parallel copies and loops do not change the outerplanarity of the simplification, and give no normal-system difficulty.

For 4 implies 2, decompose the graph into blocks, which decompose its cycle matroid as above. Bridges give rank one. In a 2-connected simple outerplanar block the boundary is a Hamilton cycle. A bond side \(S\) is a cyclic interval: otherwise alternating pairs on the boundary from \(S\) and \(S^c\) could be joined by vertex-disjoint paths inside their respective connected sides, contrary to the disk separation of alternating boundary endpoints. Formally one may place the cyclic vertices on a convex polygon and draw the noncrossing chords inside; paths can be perturbed into the open disk except at their two endpoints since the two finite path traces are disjoint. With the root removed, all oriented bond indicators thus have consecutive ones in the linear order along the boundary. Applying the determinant-one first-difference row operator turns any interval \([i,j]\)'s indicator into \(e_i-e_{j+1}\), with \(e_{d+1}\) deleted. This reduced incidence matrix is unimodular (expand a square submatrix on a column with at most one nonzero entry; if every column has two opposite entries the rows sum to zero). This proves condition 2.

## 4. Geometric equality and priority

Normalize the original unimodular generator basis to \(I\). Then the \(n_I\)'s have entries \(0,\pm1\) (pair against the basis vectors) and they include a signed identity basis. If \(\Pi Z\) tiles face-to-face, its generator matroid, the matroid of the \(n_I\)'s, is regular. The uniqueness observation in §2, normalizing a unimodular representation of that matroid with the same basis, gives condition 2 for the actual integer normals. Conversely those normals being unimodular immediately makes \(\Pi Z\) a tile. This proves equivalence 5.

In a 2-connected outerplanar block, not only are all bond sides cyclic intervals, but every nonempty proper cyclic interval is a bond side, because the two sides are connected along the Hamilton cycle. The first-difference map therefore identifies its whole normal-direction family with the full graph \(K_{d+1}\), with weights that may depend on the block and the \(a_i\). By the equivalences just proved, for \(Z,\Pi Z,\Pi^2 Z\) all to tile it is necessary that each block dimension be at most two: the complete graph contains a \(K_4\) once the dimension is at least three. In dimension two, after deleting parallel generators the only possible 2-connected outerplanar block is a triangle, making its zonotope a symmetric hexagon. Thus equality of **bodies** in (1) implies an affine product of segments and symmetric hexagons. Conversely in dimensions one and two \(\Pi^2 L=2^j|L|^{j-2}L\) for symmetric \(L\) (\(\Pi_1 L=[-1,1]\), \(\Pi_2L=2JL\) with \(J\) a quarter-turn), and \(P_j(L)=2^j\). The product identity \(\Pi(K\times L)=|L|\Pi K\times|K|\Pi L\) follows by splitting the product facets and gives the equality of bodies for these products. This agrees with the prior Weil's 1971 classification (*Über die Projektionskörper konvexer Polytope*, Arch. Math. **22**, 664–672) of homothetic second projection bodies of polytopes, cited in [Saroglou 2015, §1, reference 39](https://www.sciencedirect.com/science/article/pii/S0196885815000354); it is not an unrestricted new equality theorem.

[Saroglou 2011](https://doi.org/10.1112/S0025579311001860) already proved the volume bound and analyzed equality for all three-dimensional zonoids, and [Saroglou 2015, Theorem 1.2](https://doi.org/10.1016/j.aam.2015.03.004) already proved the upper inclusion for all zonoids in dimension three. [Henk 2025](https://doi.org/10.1007/s10473-025-0107-9) explicitly gives \(P_d=2^d\) for every \(d\)-zonotope with \(d+1\) generators in the accessible abstract; this class corresponds to single circuits with independent remaining directions, and its volume equality is prior. The Henk full text was subscription restricted. Targeted searches did not locate the inclusion for all regular zonotopes or the outerplanar criterion for volume equality. The result is a scoped positive answer to the older second-projection conjecture, not a proof for nonregular zonotopes or all zonoids, and not a claim about Petty minimum, polar inequalities, or a computational tiling method.