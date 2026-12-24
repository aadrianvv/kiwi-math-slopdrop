# The sharp Shields vertex-to-edge inequality for arbitrary point sets

Research draft, 18 December 2026. Let \(v_1,\ldots,v_m\) be \(m\ge4\) distinct points in a real Hilbert space, and \(p\in\operatorname{conv}\{v_i\}\). Define
\[
D_0=\sum_i|p-v_i|,\qquad D_1=\sum_{i<j}\operatorname{dist}(p,[v_i,v_j]).
\]
**Theorem.** One always has \(D_1<\frac{m-2}{2}D_0\). The coefficient is sharp, already for nondegenerate \((m-1)\)-simplices and interior points. The result also holds, with the same sharpness, replacing each segment by its affine line.

For tetrahedra this proves the conjecture of A. Shields, \(D_0>D_1\), [Klee’s 1960 K18(ii), printed p.50](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=54); it also answers the analogous comparison for every simplex dimension \(\ge3\). The separate ridge-to-facet question (iii) is treated in [the companion](klee-kazarinoff-shields-ridge-facet-distances.md). [Pech 1994, proof of Theorem 1, Eq. (4)](https://mathematica-pannonica.ttk.pte.hu/articles/mp05-1/mp05-1-003-006.pdf#page=3) uses the same elementary half-angle estimate for a single spatial polygonal cycle; averaging the three Hamiltonian cycles for four vertices gives only \(D_1\le(3/(2\sqrt2))D_0\), not Shields’s coefficient. The new part is the simultaneous sharp spectral estimate for the complete graph, including its equality cases. Focused searches for the exact comparison and matrix bound found no matching earlier proof.

## 1. The all-size half-angle matrix bound

**Lemma.** Let \(u_1,\ldots,u_m\) be unit vectors with zero in their convex hull, and put
\[
B_{ii}=0,\qquad b_{ij}=B_{ij}=\sqrt{(1+u_i\cdot u_j)/2}\quad(i\ne j).
\]
For \(m\ge2\), \(\lambda_{\max}(B)\le m-2\). For \(m\ge4\), equality holds exactly for an antipodal pair and \(m-2\) copies of one direction (which may also be one of the pair).

Every balancing relation \(\sum_i\lambda_i u_i=0\), \(\lambda_i\ge0,\sum_i\lambda_i=1\), satisfies \(\lambda_i\le1/2\) by the triangle inequality. In particular
\[
\left|\sum_{i=1}^{m}u_i\right|
 =\left|\sum_{i=1}^{m}(1-2\lambda_i)u_i\right|\le m-2. \tag{1}
\]
The \(m=2\) case is an antipodal pair. For \(m=3\) an antipodal pair gives a vanishing \(2\times2\) block and a cross column of squared norm \(1\), so \(\lambda_{\max}=1\). Alternatively the three directions form a nonantipodal balanced planar triple. Its consecutive cyclic gaps are \(<\pi\). Take real unit half-angle lifts in cyclic order starting at angle zero and negate the middle lift. All three lift pairings are then \(-b_{ij}\): before negation the first two consecutive products were positive and the last negative. The matrix \(I-B\) is this planar Gram matrix, positive semidefinite and singular, so again \(\lambda_{\max}=1\).

Now use induction for \(m\ge4\). All configurations to consider embed in \(\mathbb R^{m-1}\), because a nontrivial linear balancing relation bounds their span dimension. The set of such configurations in \((S^{m-2})^m\) is compact by compactness of the coefficient simplex, and \(\lambda_{\max}\) is continuous.

If zero is in the hull after deleting a direction, let \(B_0\) be the remaining block, \(u\) the deleted direction, \(s\) the sum of the remaining \(m-1\) directions, and \(b\) the cross column. Induction and (1) give
\[
(m-2)I-B_0\succeq I,\qquad |b|^2=(m-1+u\cdot s)/2\le m-2 .
\]
Schur complementation proves \((m-2)I-B\succeq0\). If equality holds, the Schur complement vanishes, which forces \(|b|^2=m-2\) and hence \(s=(m-3)u\). For a balancing relation \(\lambda\) of the remaining directions, equality in (1) implies every direction with \(\lambda_i<1/2\) equals \(u\). At least one remaining \(\lambda_i\) is \(1/2\), since all remaining directions cannot be \(u\). If there are two such weights, they give the antipodal pair and every other direction is \(u\). If there is exactly one such weight, its direction is antipodal to every other direction having positive weight, which equals \(u\). This again gives the stated equality form.

A maximizer not admitting such deletion has a full affine-independent simplex of directions, with zero interior, and its normalized positive linear dependence \(\lambda\) is unique. Indeed otherwise Carathéodory’s theorem in a lower-dimensional hull or a proper face would permit deletion. If this maximizer has \(L=\lambda_{\max}(B)\ge m-2\), choose its positive Perron vector \(z\): the off-diagonal entries are strictly positive, as no pair is antipodal. Small independent variations of the unit vectors now preserve the interior condition. Holding \(z\) fixed, the Rayleigh quotient still has a local maximum. Its tangential derivative in \(u_i\) implies \(\sum_{j\ne i}(z_j/b_{ij})u_j\) is proportional to \(u_i\), so \(z_j/b_{ij}=s_i\lambda_j\) for \(j\ne i\), with \(s_i>0\). By symmetry this gives \(b_{ij}=k t_i t_j\) for \(t_i=z_i/\lambda_i\) and a common \(k>0\): \(s_i t_i=s_j t_j\).

Put \(S_0=\sum_i\lambda_i t_i^2\). Perron’s equation and the original Gram equation, using \(u_i\cdot u_j=2b_{ij}^2-1\) off the diagonal, respectively give
\[
L\lambda_i=k(S_0-\lambda_i t_i^2),\qquad
0=2\lambda_i-1+2k^2 t_i^2(S_0-\lambda_i t_i^2)
=2\lambda_i-1+2kL\lambda_it_i^2 .
\]
Eliminating \(\lambda_i t_i^2\) yields \(2(L^2-1)\lambda_i=2kLS_0-1\). As \(L\ge m-2\ge2\), all \(\lambda_i\) are equal and then all \(t_i\) are equal. The common off-diagonal inner product is \(-1/(m-1)\); consequently \(L=\sqrt{(m-1)(m-2)/2}<m-2\), a contradiction. The maximizer thus gives the claimed bound; any equality configuration with no deletion would itself be a maximizer and gives the same contradiction.

Conversely, for an antipodal pair and \(m-2\) copies of direction \(u\), the pair block vanishes, the repeated-direction block is the complete graph, and the two pair-to-\(u\) coefficients form a vector of norm \(1\). In the orthonormal basis given by this vector on the pair block and the normalized constant vector on the repeated-direction block, the invariant subspace has matrix
\[
\begin{pmatrix}0&\sqrt{m-2}\\\sqrt{m-2}&m-3\end{pmatrix},
\]
whose largest eigenvalue is \(m-2\). This completes the equality characterization.

## 2. Distance comparison and sharpness

First suppose \(p\) is distinct from every site, write \(v_i-p=r_i u_i\) with \(r_i>0\), and put \(z_i=\sqrt{r_i}\). Barycentric coordinates show that zero is in the convex hull of the \(u_i\) (multiply the vertex weights by \(r_i\) and renormalize). On \([v_i,v_j]\), take the point displaced from \(p\) by \(r_i r_j(u_i+u_j)/(r_i+r_j)\). Its distance is \(2r_i r_j b_{ij}/(r_i+r_j)\le z_i z_j b_{ij}\). Thus
\[
D_1\le \sum_{i<j}z_i z_j b_{ij}
=\tfrac12 z^\top Bz\le\frac{m-2}{2}D_0. \tag{2}
\]
If the spectral bound is strict so is (2). In the equality form of the matrix lemma, at least two of the repeated directions occur, and distinctness of sites forces their radii to differ. On that pair \(b_{ij}=1\) and the harmonic-to-geometric mean bound is strict, so (2) is strict in every case.

If \(p\) equals a site, all its incident segment distances vanish. For the \(m-1\) remaining sites with positive radii, each edge distance is at most the smaller radius, hence at most the arithmetic mean. The sum of these means is \((m-2)D_0/2\). If two radii differ, strictness follows on that pair; if all coincide, every midpoint of distinct remaining sites has smaller radius by strict convexity of the norm. This proves the theorem.

For sharpness fix \(d=m-1\) and take a simplex with vertices
\[
0,\ e_1,\ e_1+\epsilon e_2,\ \ldots,\ e_1+\epsilon e_d
\]
and \(p=0\). As \(\epsilon\downarrow0\), \(D_0\to d\), and all \(\binom{d}{2}\) opposite-edge distances tend to \(1\); the other edge distances vanish. The same holds for lines: projections onto the lines between the nonzero vertices already lie in their segments, at an endpoint or a midpoint. Continuity in \(p\) for each fixed nondegenerate simplex yields the same sharpness with interior points. Finally using line distances cannot increase \(D_1\), so the strict bound holds in that convention too.