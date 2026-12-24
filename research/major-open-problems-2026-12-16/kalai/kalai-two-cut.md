# Adjacent two-vertex cuts in minimal graphical counterexamples

Use the normalized terminal profiles \(X,Z,Y,U,C\) from §1 of the [all-series-parallel proof](kalai-sp-all.md). Let connected simple graphs \(H_1,H_2\) intersect exactly in one edge \(e=uv\) and its endpoints, and retain the edge in \(G=H_1\cup H_2\). Suppose the \(3^d\) inequality holds for the two pieces and their two edge contractions. **Then it holds for \(G\)**, with no bipartiteness or edge-parity hypothesis.

Indeed the hypotheses give \(X_i\ge1\) and \(X_i+2a_i+2U_i\ge3\), where \(a_i=Y_i-Z_i\ge0\). Define
\[
 \ell_i=\max(0,(3-X_i)/2),\qquad b_i=\min(a_i,\ell_i).
\]
Thus \(U_i\ge\ell_i-b_i\), and \(Y_i\ge X_i\ge\ell_i\). Since the expression \(a_1Y_2+a_2Y_1-a_1a_2\) is nondecreasing in each \(a_i\in[0,Y_i]\),
\[
 Y_1Y_2-Z_1Z_2\ge b_1X_2+b_2X_1-b_1b_2.
\]
Use the pointwise product identities and the retained-edge count \(C+2U\) in the glued graph. Then
\[
 \frac{s(L_G)}{3^{d_G-1}}
 =X_1 X_2+2(Y_1Y_2-Z_1Z_2)+2U_1U_2
 \ge X_1X_2+2\ell_1\ell_2+
 2b_1(X_2-\ell_2)+2b_2(X_1-\ell_1)\ge3 .
\]
For the last inequality, either some \(X_i\ge3\), or \(X_1X_2+2\ell_1\ell_2=3+\tfrac32(X_1-1)(X_2-1)\).

In particular a smallest connected graphical counterexample cannot have an adjacent separating pair, since every required graph has fewer vertices. For a graph with a cut vertex use ordinary Cartesian product. Nor can it have a simplicial vertex \(v\): in \(G-v\), the neighbor potentials of \(v\) have range at most one since its neighborhood is a clique. Over a relative interior point of every old face the feasible interval of the new potential has length at least one, producing three distinct faces by the two ends and the interior (recover the old face by its old signed active constraints).

Iterating the simplicial deletion argument gives the bound for symmetric edge polytopes of chordal graphs. This is a different polytope construction from Hansen polytopes of chordal graphs. The adjacent-cut proof does not cover nonadjacent separating pairs.
