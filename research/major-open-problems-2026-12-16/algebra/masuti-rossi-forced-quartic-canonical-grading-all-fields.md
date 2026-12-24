# Which quartic Hilbert functions force canonical grading?

**Theorem (full Masuti–Rossi extension).** Let \(k\) be any field and \(H=(1,r,m,s,1)\) be the Hilbert function of at least one local Artinian Gorenstein \(k\)-algebra with residue field \(k\). Then every such algebra with \(H\) is isomorphic to its maximal-ideal associated graded algebra if and only if either \(r=1\), or
\[
 r=s,\qquad m=\binom{r+1}{2},\qquad \operatorname{char}k\ne3.
\]
More strongly, for every individual homogeneous quartic inverse system \(F\) of embedding dimension \(r\) with \(m<r\), there is a noncanonically graded local algebra with associated graded algebra exactly \(A_F\), over the original field.

**Priority and scope.** Masuti–Rossi, [*Artinian level algebras of socle degree 4*](https://arxiv.org/pdf/1701.03180#page=11), arXiv January 2017, J. Algebra 507 (2018), 525–546, Theorem 4.1 treat \(m\ge r\) in characteristic zero and explicitly expect the same result without that hypothesis (last paragraph of arXiv p. 11, followed by one nonunimodal example at \((1,13,12,13,1)\)). The nonunimodal extension solves that stated expectation without classifying the set of allowable Hilbert functions. Their positive compressed case was already Elias–Rossi, *Analytic isomorphisms of compressed local algebras*, Theorem 3.1 in characteristic zero. [Jelisiejew, Corollary 3.14 and the paragraph after Example 3.15](https://link.springer.com/article/10.1007/s13348-016-0183-1) has the positive result for characteristic different from \(2,3\) and notes that compressed quartic counterexamples exist in characteristic three. The new uniform assertions are the unrestricted nonunimodal construction, an elementary all-field realization of the needed unimodal counterexamples, and the precise quartic field scope. This is about **every** algebra with \(H\), distinct from the **general** algebra classification of his Conjecture 3.21.

## 1. Keeping the associated graded algebra and detecting a bad cubic term

Write \(R=k[[x_1,\ldots,x_r]]\), with maximal ideal \(\mathfrak m\), and use divided powers and contraction, with \(\langle x^\alpha,X^{[\beta]}\rangle=\delta_{\alpha\beta}\) in matching degree. A local Artinian Gorenstein quotient has a cyclic dual inverse system \(R\circ f\), whose vector space dimension is the ring length. If \(f\) has top quartic \(F\), the rank of the degree-three derivatives of \(F\) equals the number of essential variables of \(F\), by transposing the degree-one derivative map. This rank is \(h_3(A_f)\): \(\mathfrak m^3\circ f\) has only linear and constant terms, and \(\mathfrak m^4\circ f\) already spans the constants. The filtration on the operator quotient identifies \(h_j(A_f)\) with \(\dim(\mathfrak m^j\circ f)/(\mathfrak m^{j+1}\circ f)\).

In particular, if \(F\) is concise (has \(r\) essential variables), then \(\mathfrak m^3\circ f=P_{\le1}\); the degree-two part of \(\mathfrak m^2\circ f\) is exactly the image of \(S_2\circ F\). Hence \(A_f\) and \(A_F\) have the same Hilbert function for all lower terms: the degree-two and degree-three pieces have the indicated ranks, degree zero and four are one, and degree one equals \(r\) because any linear initial relation would annihilate \(F\). Lowest-degree initial parts of annihilators of \(f\) annihilate \(F\), so the equal-length graded surjection \(\operatorname{gr}A_f\twoheadrightarrow A_F\) is an isomorphism. Conversely, for any local quartic with \(h_1=h_3=r\), its chosen \(r\)-variable top \(F\) is concise by that degree-three rank identity.

Let \(S_j=k[x_1,\ldots,x_r]_j\). If a nonzero \(\sigma\in S_3\) satisfies \(\sigma\circ F=0\) and \((\partial_i\sigma)\circ F=0\) for every \(i\), choose \(G\in P_3\) with \(\langle\sigma,G\rangle\ne0\). Then \(A_{F+G}\) is not canonically graded. Indeed a local isomorphism \(A_{F+G}\simeq A_F\) lifts to a substitution with invertible linear part by lifting its images of tangent generators. Two cyclic dual generators of the same inverse system differ by multiplication by a unit. Thus a dual generator of an isomorphic algebra is obtained as \(\tau\mapsto F(u\phi(\tau))\), interpreted as a functional. When its top is \(F\), the constant of \(u\) and the linear part of \(\phi\) alone stabilize \(F\) as a functional, so may be removed by composition. The remaining degree-three change, on \(\sigma\), is
\[
 \bigl\langle u_1\sigma+\textstyle\sum_i v_i\,\partial_i\sigma,\ F\bigr\rangle=0
\]
where \(u_1\) is the linear unit term and \(v_i\) the quadratic substitution parts. This contradicts the choice of \(G\). This exact jet computation needs no group smoothness and holds in all characteristics.

## 2. Every nonunimodal vector, even with its graded algebra fixed

If \(m<r\), the vector equations \(\ell^2\circ F=0\) on the \(r\) coefficients of \(\ell\in S_1\) are at most \(m\) independent homogeneous scalar quadratic equations: the value lies in the \(m\)-dimensional image of \(S_2\circ F\). Over the algebraic closure, their projective common zero locus is nonempty by the height bound \(m<r\). For any such nonzero \(\ell\), \(\sigma=\ell^3\) is nonzero and satisfies both vanishing conditions in §1, since \(\partial_i(\ell^3)=3(\partial_i\ell)\ell^2\). This is an assertion that the kernel of a *linear* map on \(S_3\) is nonzero after extension of scalars. Rank does not change under extension, so a nonzero suitable \(\sigma\) exists over \(k\), whether or not a suitable \(\ell\) exists there. Choose the coefficient-dual \(G\) over \(k\) as above. In fact the kernel dimension is at least \(r-m\): the common zero locus has dimension at least \(r-m-1\), and the projective map \([\ell]\mapsto[\ell^3]\) has finite fibers (unique factorization), so the span of its image has at least that projective dimension. For fixed \(F\), the complement of the transpose first-jet image in \(P_3\) therefore gives such counterexamples over \(k\).

## 3. Unimodal counterexamples below the maximum, in any characteristic

Take \(r\ge2,\ r\le m<\binom{r+1}{2}\), write \(a=r-1\), \(N_a=\binom{a+1}{2}\), and use variables \(X_1,\ldots,X_a,Z\) dual to \(x_1,\ldots,x_a,z\). For \(1\le t\le a\) put
\[
 F=G(X_1,\ldots,X_a)+\sum_{i=1}^{t} Z^{[1]} X_i^{[3]}.
\]
Thus \(z^2\) annihilates \(F\). The quadratic pairing after removing this zero row and column has blocks on \(S'_2\oplus zS'_1\) (primes refer to the first \(a\) variables)
\[
 \begin{pmatrix} C_G&B\\ B^\top&0\end{pmatrix},
\]
where \(B\) pairs exactly \(z x_i\) with \(x_i^2\) for \(i\le t\), with coefficient one; the other columns are zero. If \(K\subset S'_2\) is the span of all degree-two monomials except \(x_i^2\) for \(i\le t\), this matrix has rank \(2t+\operatorname{rank}(C_G|_{K\times K})\). To see this in every characteristic, split \(S'_2=K\oplus\operatorname{span}(x_i^2:\ i\le t)\); the rank-\(2t\) block pairs that last summand with the matching \(z x_i\)'s invertibly, and its inverse has zero upper-left \(t\times t\) block. Therefore taking its Schur complement leaves exactly the \(K\)-pairing.

For any \(b\in[a-t,N_a-t]\), let \(J\) consist of all \(e_i\) for \(i>t\), and any additional \(b-(a-t)\) points from \(\{e_i+e_j:\ i<j\le a\}\). Set
\[
 G=\sum_{v\in J}L_v^{[4]},\qquad L_v^{[q]}=\sum_{|\alpha|=q}v^\alpha X^{[\alpha]} .
\]
The evaluations of \(K\) on \(J\) are surjective: mixed quadratic monomials separately detect the pair points, and the remaining square monomials separately detect the indicated axes once those contributions are eliminated. Thus the \(K\)-pairing is \(E^\top E\) for a surjective evaluation map \(E:K\to k^b\); its rank is \(b\), since \(E^\top\) is injective. This works over any field, even when the quadratic form on \(k^b\) has isotropic vectors.

The form \(F\) is concise: contracting by a linear form, the coefficients of \(ZX_i^{[2]}\) first kill all operator coefficients of \(x_i\) for \(i\le t\). The remaining equation is a combination of \(L_v^{[3]}\) for \(v\in J\) and the \(X_i^{[3]}\) for \(i\le t\). These vectors are independent, since a mixed cubic \(x_i^2x_j\) separates each pair point and pure cubics then separate the axes. Hence the coefficient of \(z\) vanishes, and the chosen axes \(e_i\), \(i>t\), kill the remaining coefficients. Thus these \(F\) realize the ranks \(m=2t+b\) in \([a+t,N_a+t]\). The union for \(1\le t\le a\) is all of \([r,\binom{r+1}{2}-1]\): consecutive intervals meet or are adjacent since \(N_a\ge a\). Apply §1 with \(\sigma=z^3\) and \(G_3=Z^{[3]}\).

## 4. The maximal vector and the exceptional prime

If \(m=\binom{r+1}{2}\), contraction by \(F\) is injective on \(S_2\) and in lower degrees. In characteristic different from three, the only cubic with all its derivatives annihilating \(F\) is zero, by that \(S_2\) injectivity and Euler's identity in degree three. Therefore the transpose of the cubic jet map of §1 is onto. A unit and substitution of the indicated degrees remove the cubic part. In degrees \(j=2,1,0\) the first component \(\sigma\mapsto\sigma\circ F\) on \(S_j\) is injective and suffices to remove the remaining terms using successively units \(1+u_{4-j}\). In these descending steps higher parts are untouched. This proves positive forced grading for quartics even in characteristic two.

In characteristic three let \(r\ge2\), pick \(b_1=-1\), \(b_i=\pm1\) for the other indices with \(\sum_{i=2}^r b_i\ne0\) (take all \(+1\) unless their sum is zero, then flip one), and put
\[
 F=\sum_{i=1}^r (1+b_i) X_i^{[4]}+\sum_{1\le i<j\le r}X_i^{[2]}X_j^{[2]} .
\]
The quadratic pairing on mixed monomials is the identity. On the squares it is \(\operatorname{diag}(b_i)+\mathbf1\mathbf1^\top\), with nonzero determinant \((\prod b_i)(1+\sum b_i^{-1})=(\prod b_i)\sum_{i=2}^r b_i\). There are no cross terms between the blocks. Thus \(F\) is compressed (quadratic injectivity implies concision), but \(x_1^3\circ F=0\), and all ordinary derivatives of \(x_1^3\) vanish. The choice \(G_3=X_1^{[3]}\) in §1 gives a noncanonically graded compressed counterexample over every field of characteristic three.

Finally, if \(r\ne s\), no realizing algebra can be canonically graded: an isomorphic graded Gorenstein algebra would have a symmetric Hilbert function by its perfect graded pairing. For \(r=1\) the only algebra is \(k[x]/(x^5)\).
