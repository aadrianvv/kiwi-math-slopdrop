# The C*-algebra of all bistochastic operators: endpoint span and a full operator corner

Let (X,μ) be a nonatomic standard probability space, let H=L²(X,μ) over the complex numbers, and let Θ be the orthogonal projection onto constants. Write \(\mathcal M\) for the positive Markov operators with T1=T*1=1 and \(\mathcal A=C^*(\mathcal M)\) for their norm-closed C*-algebra. This directly concerns [Vershik 2005/2006, §3.3(7)](https://arxiv.org/pdf/math/0510320#page=12), not §3.3(6) for an individual polymorphism and multiplication operators.

**Theorem.** The algebraic complex span of \(\mathcal M\) consists exactly of the operators on H commuting with Θ that are bounded on both L¹ and L∞. Its norm closure \(\mathcal A\) is a proper subalgebra of the commutant of Θ, even missing a norm-one regular operator at operator-norm distance one. At the same time, a projection \(P\in\mathcal A\) onto an infinite-dimensional Gaussian first chaos has
\[
                          P\mathcal A P=B(PH).
\]
In particular \(\mathcal A\) is not locally reflexive, exact, or nuclear. The corner is not full in its zero-mean summand. Other projections give exact uniform Roe corners as in §4.

The Gaussian construction is classical second quantization (see [Janson, Gaussian Hilbert Spaces, Ch.13](https://doi.org/10.1017/CBO9780511526169.014)); the application to Vershik's global Markov algebra and the combination with the endpoint/properness statements are the claims here. The separate Hadamard-block companion exhibits a non-order-bounded compact operator in the algebra. Together the two examples show that the operators preserving order-bounded sets and \(\mathcal A\) are incomparable, even inside the constants commutant. Vershik’s [*Polymorphisms, Markov processes, quasi-similarity*, §3.2 and footnote 8](https://www.esi.ac.at/preprints/esi1650.pdf#page=20) had also observed that the full Markov algebra is smaller than the bounded operators, citing Lozanovsky’s Fourier-transform example on the infinite-measure real line. The distance-one obstruction here lies inside the constants commutant of a probability space, and the corner statement is distinct. A targeted search found no exact antecedent for these statements, not a claim of exhaustive priority.

## 1. Exact algebraic span

A bistochastic operator is contractive on L¹ and L∞ by positivity and preservation of the integral and of 1. Such operators are closed under composition and adjoint and include the identity. Thus their span is a *-algebra, and its norm closure is \(\mathcal A\). All these operators commute with Θ.

Conversely let T commute with Θ and be bounded on L¹ and L∞, meaning that its action has a bounded L¹ extension and maps L∞ boundedly into L∞. First consider the real case with T1=T*1=c1. For a finite measurable partition with positive atom masses \(\mu_i\), compress T by conditional expectation. In coordinates of function values let A be its matrix. The two endpoint operator bounds give, for a fixed \(M>|c|\) independent of the partition,
\[
             \sum_j |A_{ij}|\le M,\qquad \sum_i\mu_i|A_{ij}|\le M\mu_j.
\]
Also the row sums of A are c and its weighted column sums are \(c\mu_j\). Put \(r_i=M-\sum_j|A_{ij}|\), \(s_j=M\mu_j-\sum_i\mu_i|A_{ij}|\), and \(d=\sum_i\mu_i r_i=\sum_j s_j\). Fill the entrywise absolute matrix by adding the nonnegative matrix \(r_i s_j/d\) (zero when \(d=0\)); the resulting B has row sums \(M\) and weighted column sums \(M\mu_j\). The matrices \((B+A)/(M+c)\) and \((B-A)/(M-c)\) are therefore bistochastic for the atom weights. Extend them by conditional expectation to operators in \(\mathcal M\). Their difference with the respective coefficients \((M+c)/2,(M-c)/2\) is exactly the compressed T on H.

Take a refining sequence of partitions generating the completed probability space. The compressions converge strongly to T. The two Markov sequences have a common weak-operator-convergent subsequence since the Markov space is a weak-operator-closed subset of the separable Hilbert contraction ball. The two limits are Markov, and their same linear combination is T. This proves the exact real span assertion (two terms suffice). For complex T, take its real and imaginary parts relative to complex conjugation of functions and apply the real result separately. Both parts still satisfy the endpoint bounds and commute with Θ.

## 2. A copy of all bounded operators as an exact corner

Identify X modulo null sets with the countable product of standard real Gaussian laws. Denote its independent coordinates by \(X_j\), and let \(H_1\) be their closed complex linear span in H. For \(0<r<1\), let \(V_r\) be the bistochastic Markov operator given by the joint standard Gaussian sequences \(X\) and \(rX+\sqrt{1-r^2}Z\), with Z independent of X. The normalized Hermite products in finitely many coordinates form a complete orthonormal basis; this follows from the one-dimensional Hermite basis and density of finite-coordinate functions. A product of total degree n is a \(V_r\) eigenvector of eigenvalue \(r^n\). In one dimension this follows by taking the conditional expectation of the generating function \(\exp(tY-t^2/2)\), which becomes \(\exp(rtX-(rt)^2/2)\); independence proves the product assertion. In particular \(V_r\) is selfadjoint and r is isolated in its spectrum. Continuous functional calculus gives the projection \(P\) onto \(H_1\) as an element of \(\mathcal A\).

Now let A be *any* real contraction on \(\ell^2(\mathbb N,\mathbb R)\) and \(D=(I-A^*A)^{1/2}\). Define a joint coupling by
\[
              Y_j=\sum_i A_{ij}X_i+\sum_i D_{ij}Z_i.
\]
The independent-Gaussian series converge in L² (and almost surely for each coordinate, or one can use measurable L² versions). Finite joint subvectors are jointly Gaussian by convergence from finite sums. The covariance of Y equals \(A^*A+D^*D=I\), so its full marginal is the same standard Gaussian product. Thus \(V_A f(X)=\mathbb E[f(Y)\mid X]\) is a positive, integral-preserving contraction fixing 1, hence in \(\mathcal M\). On the coordinate \(X_j\) it acts by \(\sum_i A_{ij}X_i\). Consequently \(PV_AP\), restricted to \(H_1\), is A under the coordinate identification. Scale real contractions and split arbitrary complex operators into their real and imaginary parts to obtain every element of \(B(H_1)\) in the corner. This proves the equality, not only a weak-operator density statement.

As a concrete way to see the consequences for regularity properties of C*-algebras, \(B(H_1)\) contains the uniform Roe algebra of any fixed bounded-degree expander sequence, represented on its countable vertex set; this is not locally reflexive by [Sako, Theorem 1.1](https://arxiv.org/pdf/1208.5642#page=2). Local reflexivity is inherited by C*-subalgebras [ibid. Proposition 3.3](https://arxiv.org/pdf/1208.5642#page=7); nuclearity implies exactness, and exactness implies local reflexivity. Thus the three regularity properties listed above all fail for \(\mathcal A\).

For the nonfull assertion, \(P:L^2\to L^4\) is bounded by the Gaussian fourth moment (separate real and imaginary parts). If S is in the span of \(\mathcal M\) and U is bounded on L², then
\[
              \|\mathbf1_E SPU\|_{2\to2}
                    \le \mu(E)^{1/4}\|S\|_{4\to4}\|P\|_{2\to4}\|U\|_{2\to2}
\]
for every measurable E. Markov operators are L⁴ contractions by Jensen. Approximate the left multipliers in norm by the span, and use that finite sums and operator-norm limits preserve \(\sup_{\mu(E)\le t}\|\mathbf1_E T\|_{2\to2}\to0\) as \(t\downarrow0\). The closed ideal generated by P has this property. But \(I-\Theta\) does not: every positive-mass E contains a supported mean-zero unit vector. The ideal is therefore proper even in \((I-\Theta)\mathcal A\).

## 3. A regular operator outside the algebra

Take pairwise disjoint sets \(E_n,F_n\) of measures \(a_n,b_n>0\) with \(a_n/b_n\to0\) and summable combined measures less than 1. Let \(f_n,g_n\) be the mean-zero, normalized real sign functions on their two equal halves. Let \(R f_n=g_n\) and let R vanish on the orthogonal complement of the span of the \(f_n\). It is a norm-one partial isometry commuting with Θ. It is regular, indeed pointwise dominated in absolute value by applying the positive norm-one block sum \(\sum_n |g_n|\otimes |f_n|\) to \(|f|\), since all signs have disjoint supports. In particular it preserves order-bounded sets.

For any \(V\in\mathcal M\),
\[
        |\langle V f_n,g_n\rangle|
          \le \|V f_n\|_1\|g_n\|_\infty \le \sqrt{a_n/b_n}\longrightarrow0.
\]
The limit zero extends to the linear span, and to its norm closure by the uniform unit norms of \(f_n,g_n\). For R those coefficients are one. This proves \(\operatorname{dist}(R,\mathcal A)=1\), the upper bound coming from the zero operator. Along with the separate Hadamard example this shows incomparability with the proposed order-bounded class.

## 4. Exact discrete scale corners

There is also a simple spectrum of different corners. Let \(0\le s_1<s_2<\cdots\) be an infinite locally finite set with a uniform bound on the number of \(s_i\) in any interval of length one. Choose disjoint sets of measures \(a_i=c e^{-s_i}\) with c small enough, and let \(e_i\) be their normalized mean-zero sign functions. The projection Q onto their closed span is the difference between the conditional expectations for the partition into the supports (and their complement) and the partition splitting each support into the sign halves, with the finer expectation first. Hence \(Q\in\mathcal A\).

Under \(e_i\leftrightarrow \delta_{s_i}\), the corner \(Q\mathcal A Q\) is exactly the norm closure of the bounded matrices supported on \(|s_i-s_j|\le R\) for some finite R, namely the uniform Roe algebra of this discrete subspace of the line. For the inclusion into that norm closure, the L¹/L∞ bounds on a Markov V in both directions give
\[
         |\langle V e_j,e_i\rangle|\le
         \min\big(\sqrt{a_j/a_i},\sqrt{a_i/a_j}\big)=e^{-|s_i-s_j|/2}.
\]
The row and column sums of this bound off \(|s_i-s_j|\le R\) are uniformly \(O(e^{-R/2})\) by the uniformly bounded unit-interval counts. The Schur estimate thus gives norm-approximable finite propagation for each Markov compression and hence the same for the whole corner. Conversely, transfer any bounded finite-propagation matrix A to the \(e_i\) basis by zero extension to the complement. Its L∞ norm is bounded by the maximum row sum of \(|A_{ij}|\sqrt{a_j/a_i}\), and its L¹ norm by the maximum column sum of \(|A_{ij}|\sqrt{a_i/a_j}\). Both are finite: each row and column has uniformly bounded support and the relevant ratios are at most \(e^{R/2}\). Directly, this follows by integrating over the disjoint supports and using \(\|e_i\|_1=\sqrt{a_i}\), \(\|e_i\|_\infty=1/\sqrt{a_i}\). The extension kills constants with its adjoint, so §1 puts it in \(\mathcal A\), proving the reverse inclusion. In particular \(s_i=i\) yields \(C_u^*(\mathbb N)\), whereas \(s_{i+1}-s_i\to\infty\) yields exactly the diagonal algebra plus compact operators (only finitely many off-diagonal entries have any fixed finite propagation).
