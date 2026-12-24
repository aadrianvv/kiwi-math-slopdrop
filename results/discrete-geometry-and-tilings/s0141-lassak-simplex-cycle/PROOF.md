# Lassak's perimeter conjecture and a simplex-cycle volume inequality

**Theorem.** Let \(K\) be a convex body with \(0\in\operatorname{int}K\), with gauge \(N\), which need not be symmetric. Let \(M_d(K)\) be the largest Euclidean \(d\)-volume of a \(d\)-simplex contained in \(K\), where \(d\ge 1\); the ambient space may have dimension greater than \(d\). If \(v_0,\ldots,v_d\) are the vertices of any nondegenerate \(d\)-simplex \(S\) in the ambient normed space, write the vertices in any cyclic order and put \(\ell_i=N(v_{i+1}-v_i)\), subscripts modulo \(d+1\). Then
\[
\sum_{i=0}^d\ell_i\ \ge\ (d+1)^{(d+1)/d}
\left(\frac{\operatorname{vol}_d(S)}{M_d(K)}\right)^{1/d}.
\]
In particular any maximum-area triangle in a norm unit disk has norm perimeter at least \(3\sqrt3\), sharp for the Euclidean disk and its linear images. This proves [Lassak's 2010 conjecture, p. 82, following Remark 3](https://publi.math.unideb.hu/paper/1476/download/#page=4). His Proposition 1 gave \(9/2\); Remark 3 gives the related lower bound \((d+1)^2/d\) for arbitrary \(d+1\) edges in dimension \(d\), not the sharper Hamiltonian-cycle bound above. Averkov–Martini [*A Non-Euclidean Generalization of the Isoperimetric Inequality*, Theorem 1 and Proposition 2](https://www.impan.pl/shop/en/publication/transaction/download/product/87196) already used the same normalized side vectors in dimension two to bound ordinary triangle area relative to the area of the norm disk, rather than relative to its largest triangle. Alonso–Martín–Papini [2025](https://doi.org/10.1007/s00009-025-02805-6) consider perimeter bounds for origin-containing or equilateral triangles, not the perimeter of a maximum-area triangle. These antecedents do not state the maximum-simplex comparison or resolve Lassak's conjecture. No claim of sharpness in higher dimension is made here.

**Proof.** Work in the oriented \(d\)-dimensional linear space parallel to \(S\). Put \(e_i=v_{i+1}-v_i\), so the \(d\times(d+1)\) matrix with columns \(e_i\) has rank \(d\) and kernel spanned by the all-ones vector. The signed maximal cofactors consequently are identical, of absolute value \(d!\operatorname{vol}_d(S)\): omit the final closing edge and transform the successive edges to the base-point edges by triangular column operations. The points \(u_i=e_i/\ell_i\) are in \(K\). Expanding the simplex determinant for their volume along its affine-coordinate row of ones, all terms have the same sign (the minors are the preceding cofactors times positive normalization factors). Thus
\[
M_d(K)\ \ge\ \operatorname{vol}_d(\operatorname{conv}\{u_i\})
=\operatorname{vol}_d(S)\sum_{i=0}^d\prod_{j\ne i}\ell_j^{-1}
=\operatorname{vol}_d(S)\,\frac{\sum_i\ell_i}{\prod_i\ell_i}.
\]
Writing \(L=\sum_i\ell_i\) and using \(\prod_i\ell_i\le (L/(d+1))^{d+1}\) proves the result. Equality requires equal gauge lengths and that the normalized edge simplex itself be volume-maximal; these conditions suffice. The Euclidean unit disk and its regular maximum-area triangle meet both conditions in \(d=2\). \(\square\)

For a symmetric norm and \(d\ge2\), averaging the inequality over Hamiltonian cycles (each unordered edge is included with probability \(2/d\)) gives the total edge-length bound \(\tfrac d2(d+1)^{(d+1)/d}\) for maximum-volume simplices. For \(d=2\) the full inequality can also be read as \( \operatorname{area}(S)\le (M_2(K)/27)\operatorname{perim}_N(S)^2\), with oriented perimeter for a nonsymmetric gauge.

## Formalization

The Lean 4 development is in `formalization/KiwiLean/S0141/`. The ranked statement, including the
ambient-dimension freedom, is
[`KiwiLean.S0141.lassak_simplex_cycle_ambient`](../../../formalization/KiwiLean/S0141/Ambient.lean),
with the ambient root form `lassak_simplex_cycle_ambient_rpow` and the planar corollary
`triangle_perimeter_ge_three_sqrt_three` in
[`KiwiLean/S0141/Ambient.lean`](../../../formalization/KiwiLean/S0141/Ambient.lean) and
[`KiwiLean/S0141/Main.lean`](../../../formalization/KiwiLean/S0141/Main.lean). Volumes there are the
intrinsic Gram-determinant volumes, the gauge is arbitrary (not necessarily symmetric), and no
isoperimetric input is assumed. Exact scope and replay:
[`formalization/S0141-SCOPE.md`](../../../formalization/S0141-SCOPE.md) and
[`formalization/replays/check-s0141.sh`](../../../formalization/replays/check-s0141.sh).
