# An explicit counterexample to the contractivity conjecture for the third Jordan block

**Exact scope.** The conjecture of Dey, Dhang and Mukherjee, [arXiv:2509.18027v1](https://arxiv.org/pdf/2509.18027v1), Conjecture 6.10 (22 September 2025), and [Canadian Journal of Mathematics accepted version](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FC31032E761275C25001D83F9AD550AA/S0008414X26102636a.pdf/matricial_ranges_dilations_and_unital_contractive_maps.pdf), Conjecture 6.11 and Question 2.10, is false. Here is a rational example in the least possible target dimension. It disproves the proposed contractivity criterion; it does not give a closed-form description of the entire matricial range.

Let \(J=e_{12}+e_{23}\) and \(\mathcal S=\operatorname{span}_{\mathbb C}\{I_3,J,J^*\}\). Set
\[
 X=\begin{pmatrix}0&0&8/15\\1&0&0\\0&8/15&0\end{pmatrix},\qquad
 B=\begin{pmatrix}0&0&3/5\\4/5&0&0\\0&3/5&0\end{pmatrix}.
\]
The unital \(*\)-linear map \(\varphi:\mathcal S\to M_3\) specified by \(\varphi(J)=X\) is contractive and 2-positive but not 3-positive. It may equivalently be viewed as a map into \(\mathcal{OS}(X)\) with its inherited matrix ordering.

## 1. Contractivity at all complex coefficients

Theorem 5.1 of Dey–Dhang–Mukherjee (both versions) says that a unital \(*\)-linear map on \(\mathcal{OS}(J)\) is contractive, equivalently 2-positive, exactly when
\[
 \|\alpha X+\beta X^*\|^2\le |\alpha|^2+|\beta|^2
 \quad(\alpha,\beta\in\mathbb C).
\]
We verify this without numerical maximization. For any matrix \(T\) entrywise dominated in magnitude by a matrix \(U\) with nonnegative real entries, \(|Tz|\le U|z|\) coordinatewise, hence \(\|T\|\le\|U\|\). Use \(U=uX+vX^*\) with \(u=|\alpha|,v=|\beta|\), and by homogeneity assume \(u^2+v^2=1\). If \(uv=0\) the norm equals 1 because \(X^*X=\operatorname{diag}(1,s,s)\), \(s=(8/15)^2=64/225\).

For \(uv>0\), the congruence of \(I-U^*U\) by \(\operatorname{diag}(v^{-1},u^{-1},1)\) is
\[
 M=\begin{pmatrix}
 1-s&-s&-u\sqrt{s}\\
 -s&1-s&-v\sqrt{s}\\
 -u\sqrt{s}&-v\sqrt{s}&1-s
 \end{pmatrix}.
\]
Its northwest \(2\times2\) block has positive eigenvalues \(1-2s\) and \(1\). Using \(u^2+v^2=1\), the scalar Schur complement has numerator
\[
 (1-s)(1-3s)-2s^2uv\ \ge\ 1-4s+2s^2
 =\frac{1217}{50625}>0
\]
over denominator \(1-2s>0\). Thus the contractivity and 2-positivity claims follow.

## 2. A negative 3-level image

For any complex \(m\times m\) matrix \(A\), the pencil
\[
 P_J(A)=I_m\otimes I_3-A\otimes J-A^*\otimes J^*
\]
is positive semidefinite exactly when \(AA^*+A^*A\preceq I_m\). Indeed, flip the tensor factors and place the second standard coordinate for \(J\) last; the resulting two endpoint diagonal blocks are \(I_m,I_m\) with no coupling between them, and eliminating those two blocks gives the Schur complement \(I_m-A^*A-AA^*\). This is also the cited paper's Lemma 5.2. In our case
\[
 BB^*+B^*B=\operatorname{diag}(1,1,18/25),
\]
so \(P_J(B)\in M_3(\mathcal S)^+\).

The image is \(I_3\otimes I_3-B\otimes X-B^*\otimes X^*\). The subspace spanned by \(e_j\otimes e_j\), \(1\le j\le3\), is invariant, since \(B\) and \(X\) have the same cyclic-shift support. On this subspace \(B\otimes X+B^*\otimes X^*\) is the symmetric triangle adjacency with weights \(4/5\) for edge \(\{1,2\}\) and \(8/25\) for both other edges. Testing the image on
\[
 \xi=e_1\otimes e_1+e_2\otimes e_2+\frac{16}{25}e_3\otimes e_3
\]
gives the exact negative value \(2(1-4/5)-4(8/25)^2=-6/625\). In particular \(X\) satisfies the contractivity inequality in the paper's matricial-range inclusion but is not in \(W_3(J)\).

For minimality, a 2-positive map into \(M_2\) is completely positive: for each \(A\in M_m(\mathcal S)^+\) and vector \(\zeta\in\mathbb C^m\otimes\mathbb C^2\), the coefficient support of \(\zeta\) in the first factor has dimension at most two, and compression of \(A\) to that support is positive. Positivity on that compression gives the desired quadratic form of the image. This also covers target dimension one. In conjunction with Theorem 5.1 it precludes a smaller contractive counterexample.

## 3. Provenance and priority caution

The problem is explicitly present on page 21 of the September 2025 v1, not first posed in the 2026 accepted version. It is a specific question in the Jordan matricial-range program following [Arveson, *Subalgebras of C*-algebras II* (1972)](https://doi.org/10.1007/BF02392166); it should not be called a conjecture from 1972. The paper's own Example 4.11 (Example 4.10 in the accepted version) uses a related weighted cyclic \(3\times3\) matrix to obstruct dilation into the equality locus \(BB^*+B^*B=I\). By a matrix-convex separation argument, the known level-two equality dilations and that level-three obstruction already suggest an abstract distinction. The example itself does not construct an image \(X\) satisfying the full scalar-contractivity gate or separate the 3-level pencil as done here. The exact entrywise and Schur computations above are new to this draft, and passed an independent proof audit; priority remains provisional. Focused searches by arXiv identifier/title, precise Jordan-block contractivity formulation and author names, including public GitHub and Zenodo, found the two versions of the conjecture but no resolution. Do not equate this search with conclusive priority.
