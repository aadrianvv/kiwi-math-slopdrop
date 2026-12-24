# Almost all graphs are determined by their two unpaired polynomial decks

Research manuscript candidate, 17 December 2026. All graphs are simple undirected, with no loops. For a graph \(G\), let \(\chi_G(x)=\det(xI-A_G)\); the polynomial deck \(\mathcal P(G)\) is the multiset of the \(\chi_{G-v}\). Unlike the generalized (paired) polynomial deck, the two input multisets \(\mathcal P(G),\mathcal P(\overline G)\) carry no matching of a card to its complement card.

**Theorem.** Let \(G\) be uniform in \(G(n,1/2)\). With probability \(1-O(n^2 2^{-n/2})\), the two unpaired polynomial decks determine the paired generalized polynomial deck. This recognition holds against all competing graphs, not merely against a second random graph. Thus the pair \((\chi_G,\chi_{\overline G})\) is determined by the two unpaired decks with the same probability. Moreover, with probability \(1-o(1)\) the unpaired decks determine \(G\) itself up to isomorphism. Pairing itself needs only logarithmically many leading coefficient positions; whole-graph reconstruction here uses the full integer cards.

This is the almost-everywhere answer to [Hagos's 2000 problem for the **two unpaired** decks, §4, p. 8](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf#page=8), stated explicitly as Problem 3 in [Lv–Wang–Zhang (2026)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i2p14). Hagos proved reconstructibility of characteristic polynomials from the paired input. [Spier, Corollary 6](https://arxiv.org/pdf/2503.17853#page=4) proves random-graph reconstruction from paired data. Our new step is reconstructing that pairing from unpaired, integer-polynomial data by a short finite-field fingerprint; neither the unrestricted Hagos conjecture nor single-polynomial-deck reconstruction is asserted.

## 1. A deterministic mod-two pairing criterion

Work over \(\mathbb F_2\). If \(p(x)=\chi_F(x)\bmod2\), then
\[
    \chi_{\overline F}(x)\bmod2=\mathcal T p(x),
    \qquad \mathcal T p(x)=p(x+1)+p'(x+1).
\]
Indeed \(A_{\overline F}=J-I-A_F\) over the integers, and the all-ones matrix is rank one. The rank-one determinant identity evaluates the new term mod two as \(\mathbf1^T\operatorname{adj}((x+1)I-A_F)\mathbf1\). The adjugate is symmetric, so its off-diagonal entries cancel in pairs, leaving its trace; the trace is \(p'(x+1)\). The identity is polynomial even if the matrix at some \(x\) is singular. Since the second derivative vanishes in characteristic two and translation by \(1\) is an involution, \(\mathcal T^2=1\). More generally \(\mathcal T\) preserves the degree filtration and is invertible on top-coefficient truncations.

If the mod-two cards of \(G\) are all distinct, the unique complement card with matching residue \(\mathcal T p\) can be found simply by sorting/hashing the residues. Since \(\overline G-v=\overline{G-v}\), this is the true pairing. Also the data force this pairing for every graph with the same unpaired decks. The same reasoning works when a fixed number of leading coefficient positions already separates the residues, and supplies paired leading coefficients of the given integer polynomials.

## 2. Pairwise fingerprint collisions reduce to a finite Krylov sequence

Fix distinct vertices \(i,j\) and let \(B\) be the adjacency matrix of the common induced graph after deleting both, with size \(m=n-2\). Over \(\mathbb F_2\), \(B\) is uniform among the alternating matrices, i.e. symmetric matrices with zero diagonal. The two joining vectors \(\xi,\eta\in\mathbb F_2^m\) are independent uniform vectors, independent of \(B\). The edge \(ij\) is irrelevant. Put \(q(x)=\det(xI-B)\). Applying a single-row/column border gives the two polynomials \(xq(x)-\xi^T\operatorname{adj}(xI-B)\xi\) and its \(\eta\)-analogue. Since characteristic two kills the off-diagonal quadratic terms and \(\xi_\ell^2=\xi_\ell\), their difference is
\[
        \sum_{\ell=1}^m(\xi_\ell+\eta_\ell)\,[\operatorname{adj}(xI-B)]_{\ell\ell}.
        \tag{1}
\]
The coefficient-vector rank of the diagonal adjugate equals the dimension of
\(\operatorname{span}\{\operatorname{diag}(B^k):0\le k\le m-1\}\). This follows by the triangular relation from \(q(x)(xI-B)^{-1}=q(x)\sum_{k\ge0}B^k x^{-1-k}\) at infinity and the monic leading term of \(q\). Over \(\mathbb F_2\) the odd diagonal vectors vanish: for each standard basis vector \(e_\ell\), \(e_\ell^TB^{2k+1}e_\ell=(B^ke_\ell)^TB(B^ke_\ell)=0\). The even diagonal vectors satisfy \(\operatorname{diag}(B^{2k})=B^k\mathbf1\) by symmetry and termwise squaring. Thus this rank is
\[
 R(B)=\dim\operatorname{span}\{\mathbf1,B\mathbf1,\dots,B^{K-1}\mathbf1\},
             \qquad K=\lfloor(m+1)/2\rfloor.
\]
If one compares only the first \(2k+1\) coefficients (including the leading coefficient) of the two degree-\(m+1\) polynomials for \(1\le k\le K\), the same argument gives the rank of the first \(k\) Krylov vectors. In fact the \(2j\)-th diagonal in the resolvent supplies the coefficient at degree \(m-1-2j\) of the adjugate. Given \(B\), (1) uses a uniform vector \(\xi+\eta\), so the exact collision probability is \(2^{-R(B)}\) for full fingerprints and the analogous truncated rank for truncated fingerprints.

## 3. Rank at a random alternating matrix

Write \(v_j=B^j\mathbf1\). Given \(v_0,\dots,v_j\) linearly independent, put \(U=\operatorname{span}(v_0,\ldots,v_{j-1})\). Conditioning on this particular list is exactly imposing the linear equalities \(Bv_i=v_{i+1}\) for \(0\le i<j\), hence \(B\) is uniform on a nonempty affine space of alternating matrices. The new value \(Bv_j\) is uniform over an affine translate of
\[
         (U+\langle v_j\rangle)^\perp,
\]
where orthogonality is for the usual nondegenerate coordinate dot product over \(\mathbb F_2\). To check surjectivity onto this difference space, a permissible alternating difference form vanishes with either argument in \(U\), so descends to \(\mathbb F_2^m/U\). For a proposed vector \(z\) annihilating \(U+\langle v_j\rangle\), prescribe the descended form with first argument \([v_j]\) to be the functional \(x\mapsto z\cdot x\) on the quotient. It vanishes at \([v_j]\) and extends to an alternating form by completing this vector to a basis. This gives an alternating matrix difference with value \(z\) at \(v_j\). Uniformity follows because the map of finite affine spaces is linear after translation.

The probability that \(v_{j+1}\) lies in the span of the first \(j+1\) vectors is at most \(2^{2(j+1)-m}\) under that conditioning: a rank-\((j+1)\) vector space has size \(2^{j+1}\), and the affine space of possible values has size \(2^{m-j-1}\). Once the first dependence occurs, the span of the preceding vectors is \(B\)-invariant, so subsequent vectors cannot have higher rank. For the first \(k\) vectors, their rank \(R_k\) thus obeys \(\mathbb P(R_k=s)\le2^{2s-m}\) for \(1\le s<k\), and
\[
 \mathbb E\,2^{-R_k}
 \le 2^{-k}+\sum_{s=1}^{k-1}2^{-s}2^{2s-m}
 \le 2^{-k}+2^{k-m}.
 \tag{2}
\]
For \(k=K=\lfloor(m+1)/2\rfloor\), this is \(O(2^{-m/2})\). The union bound over pairs of deleted vertices gives the stated full-fingerprint probability. No independence between different vertex-pair collision events is used. Alternatively use \(k=\lceil4\log_2 n\rceil\le K\) for large \(n\), which shows that only \(\lceil8\log_2 n\rceil+3\) leading coefficient positions suffice for the pairing test with probability \(1-o(1)\).

## 4. Reconstruction and scope

After pairing, Hagos's theorem (or Spier's effective version) reconstructs both characteristic polynomials with no additional hypothesis. For whole-graph reconstruction use the full paired cards. Let \(R=(xI-A)^{-1}\), \(w_G=\mathbf1^\top R\mathbf1\), \(w_i=(R\mathbf1)_i\), and \(w_{ii}=R_{ii}\) as Laurent series at infinity. The rank-one complement determinant gives
\[
  1+w_G(x)=\frac{(-1)^n\chi_{\overline G}(-x-1)}{\chi_G(x)},
  \qquad w_{ii}(x)=\frac{\chi_{G-i}(x)}{\chi_G(x)}.
\]
Use the same determinant formula on the paired card to obtain \(w_{G-i}\). The Schur complement of the deleted coordinate then gives \(w_i^2=(w_G-w_{G-i})w_{ii}\). Choose its unique Laurent-series square root with leading term \(x^{-1}\). The coefficients of the \(w_i\) give the rows of the walk matrix \(W=[\mathbf1,A\mathbf1,\ldots,A^{n-1}\mathbf1]\) and its next-column counterpart \(W_{\rm next}=[A\mathbf1,\ldots,A^n\mathbf1]\). The matrix \(W\) is invertible with probability \(1-o(1)\) by generic controllability (the input in Spier's reconstruction). Therefore \(A=W_{\rm next}W^{-1}\). A competing graph has the same recovered \(W,W_{\rm next}\) after aligning the cards, hence the same adjacency matrix in that order. No exponential error bound for whole-graph reconstruction is asserted.

The same deterministic separation criterion can be applied to any individual pair of decks. Its failure is genuine in symmetric examples, so the probabilistic argument does not imply the full Hagos problem. The underlying mod-two complement relation is classical (and is weaker than Spier's mod-four relation). The contribution is random anti-collision of modular principal characteristic polynomials and the resulting unpaired reduction. Targeted searches of the 1973/2000 reconstruction problems and the 2025–26 primary results found no exact prior for this almost-all unpaired result. It does not give an algorithm from one polynomial deck, nor use the much richer ordinary graph vertex cards.
