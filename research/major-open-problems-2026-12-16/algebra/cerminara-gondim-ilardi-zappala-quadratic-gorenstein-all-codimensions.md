# Quadratic quartic Gorenstein counterexamples in every sufficiently large embedding dimension

This short companion to [the tensor-and-anchor counterexample](cerminara-gondim-ilardi-zappala-quadratic-gorenstein-asymptotic-counterexample.md) improves its subsequence estimate to the full upper limit. In the notation there, over every characteristic-zero field,
\[
 \limsup_{r\to\infty}\frac{\nu_K(r)}{r^{2/3}}
 \ \le\ \frac{13}{(14/3)^{2/3}}
 \ =4.6552\ldots<6 .
\]
In particular the minimizing class is nonempty for every sufficiently large \(r\). No equality or upper-limit/lower-limit identity is asserted.

**Two inexpensive padding operations.** Take the quadratic algebra \(B\) of the main construction, keeping its anchors \(a_{ij},b_i\) and its base colors. Add a new scalar color \(c\), with no allowed product except free products with the vertices of either:
1. the old anchor edge \(a_{ij}-b_i\), or
2. the old induced anchor path \(a_{ij}-b_i-a_{ik}\), with \(j,k\) different and both different from \(i\).

All pairs of added colors have zero product, even if they use the same old edge or path. The new ordinary degree-three components are exactly the free one-dimensional triples consisting of the new color and an edge in its chosen old neighbor graph. No quartic appears, because this neighbor graph has no triangle and two new colors never multiply. A new pair extends injectively using a neighbor in the edge/path, and every new color lies in a triangle, so the level argument in the main manuscript still applies.

The linear presentation of the shifted dual persists, using exactly (3)–(4) of the main manuscript. For an old residual \(R\) of size at most one, restrict the compatible family to its old components, which fixes it as multiplication by \(z\in B(R)\) there. In a new triangle with nonzero target and containing \(R\), use the two old anchors for \(K\) in (4): this fixes the whole new triangle map, since multiplication by the new scalar color fills every relevant component. Each new pair containing \(R\) in turn embeds into at least one such free triangle by multiplication by the missing old anchor, so it has the same prescribed map. For \(R=\{c\}\) a new residual, all nonzero maps in (4) are between scalar components. Each edge of the old neighbor graph forces equality of the pair scalars at its endpoints, and that graph is connected, so again the maps are multiplication by one \(z\in B(R)\). No residual of size one can involve two new colors. Residuals of size two or three were automatic from the presentations, as before. Thus Nagata idealization stays quadratic. Operation 1 adds \((1,2,1)\) to the positive Hilbert entries of \(B\), so adds \((2,4)\) to \((r,h_2)\). Operation 2 adds \((1,3,2)\), so adds \((3,6)\). Any integer deficit \(\Delta\ge2\) can be filled with exactly an extra \(2\Delta\) in \(h_2\).

**Make the deficit negligible.** Allow the base tensor multiplicities \(m_1,\ldots,m_\ell\) to differ. With \(e_j\) the elementary symmetric sums in them, the same count gives
\[
 r=28e_3+13e_2+4\ell e_1+\ell+\binom{\ell}{2},
 \qquad h_2=2\left(13e_2+4\ell e_1+2\binom{\ell}{2}\right).
\]
Fix \(\ell\ge6\). Write \(p(M)\) for \(r\) at all \(m_i=M\), and for a target large \(r\) take the smallest \(M\) with \(p(M)\ge r\). Then \(p(M)-r=O_\ell(M^2)\). Change the first two multiplicities to \(M+t,M-t\); this preserves \(e_1\), subtracts \(t^2\) from \(e_2\), and subtracts \((\ell-2)Mt^2\) from \(e_3\). Take the smallest integer \(t\ge1\) such that \([28(\ell-2)M+13]t^2\ge p(M)-r+2\). We have \(t=O_\ell(\sqrt M)\), so both multiplicities remain positive; the resulting embedding dimension is below the target by \(\Delta\ge2\), and the previous integer value of \(t\) shows \(\Delta=O_\ell(M^{3/2})=o(M^2)\). Apply the padding operations to reach the exact target. They cost \(o(M^2)\) in \(h_2\), and the imbalance itself changes \(h_2\) by \(O_\ell(M)\). Hence the original fixed-\(\ell\) asymptotic upper constant \(26\binom{\ell}{2}/(28\binom{\ell}{3})^{2/3}\) now holds along every sufficiently large \(r\). Let \(\ell\to\infty\) for the asserted upper limit.
