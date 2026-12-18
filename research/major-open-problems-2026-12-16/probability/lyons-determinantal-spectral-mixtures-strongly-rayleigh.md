# Determinantal spectral mixtures are strongly Rayleigh, but need not be determinantal

In [Lyons, *Determinantal Probability: Basic Properties and Conjectures*, ICM 2014, §2.5 after Theorem 2.11](https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf#page=7), a random subset \(J\) of an orthonormal sequence \((v_j)\) selects the subspace \(H_J=\overline{\operatorname{span}}\{v_j:j\in J\}\); the output law is the mixture of the projection determinantal laws \(\mathbf P^{H_J}\). For independent Bernoulli selector variables this is the usual spectral mixture of a determinantal measure. Lyons asks what happens for a general determinantal selector: whether the output remains determinantal and, if not, whether it is strongly Rayleigh or at least negatively correlated.

**The answers are no, yes, and yes, respectively.** In fact every strongly Rayleigh selector gives a strongly Rayleigh output. The negative determinantal answer already holds for rank-two selectors on the cyclic group of every order \(n\ge5\), with a separate entirely real example in dimension eight. Here “determinantal” is Lyons's standard convention of a Hermitian positive-contraction kernel. This is not his disjoint-union or complete-coupling problem.

## 1. Stability under an orthonormal change of modes

Suppose first that the index set and output ground set are finite, and let \(U\) be the matrix with columns \(v_j\), so \(U^*U=I\). Write \(Z=\operatorname{diag}(z_e)\), \(W=\operatorname{diag}(w_j)\), and \(B(z)=U^* ZU\). Conditional on \(J\), the output generating polynomial is \(\det B(z)[J]\): Cauchy–Binet gives
\[
 \det B(z)[J]=\sum_{|S|=|J|}|\det U[S,J]|^2\prod_{e\in S}z_e ,
\]
and the coefficient is the probability of exactly \(S\) for the projection onto the selected orthonormal columns. The empty determinant is one.

Let \(f(w)=\sum_J\mathbb P(J)w^J\) be the selector polynomial. The output polynomial equals
\[
 [\textstyle\prod_j w_j]\ f(w)\det\bigl(B(z)+W\bigr).                 \tag{1}
\]
Indeed, expansion in the diagonal entries of \(W\) gives exactly \(\det(B(z)+W)=\sum_J \det(B(z)[J])\,w^{J^c}\). The determinant on the right is stable: if all \(z_e,w_j\) are in the open upper half-plane, then \(U^*\operatorname{Im}(Z)U+\operatorname{Im}(W)\) is positive definite, precluding any kernel vector. Its coefficients are real by this principal-minor expansion and Cauchy–Binet. If \(f\) is real stable, the product in (1) is real stable. Extracting a coefficient of degree one in a variable means differentiating once and setting that variable to zero. Partial differentiation and specialization to real constants preserve real stability or give the zero polynomial, so (1) is real stable (it equals one when all \(z_e=1\)). This can also be viewed as the determinant-symbol case of the [Borcea–Brändén stability-preserver theorem](https://arxiv.org/abs/0809.0401), but only the elementary differentiation and specialization rules are needed.

For a countable mode or output set, strongly Rayleigh means real stability on every finite coordinate restriction. Fix a finite output set \(A\), restrict first to finitely many columns \(J_M\), and replace \(B(z)\) by
\[
 U_M^* P_{A^c}U_M+\sum_{a\in A} z_a U_M^* e_a e_a^*U_M .
\]
This is the same generating polynomial calculation, with outside variables set to one, and \(\operatorname{Im}(W)\) still makes the symbol strictly positive in its imaginary part. The selector restriction to \(J_M\) is strongly Rayleigh. For each selected set the truncated subspace projections converge strongly to the full selected projection, so all conditional inclusion probabilities on \(A\) converge by their finite-matrix determinant formulas. Dominated convergence and inclusion–exclusion give coefficientwise convergence of the restricted output generating polynomials. Their limit is real stable by Hurwitz and the normalization at \(\mathbf1\). Finally, determinantal selectors are strongly Rayleigh, and strongly Rayleigh measures satisfy conditional negative association even under external fields by [Borcea–Brändén–Liggett, Theorem 4.9](https://arxiv.org/pdf/0707.2340#page=24). In particular the finite-set negative-correlation inequalities in Lyons's question follow.

## 2. The mixture need not be a Hermitian determinantal law

Use the normalized Fourier matrix \(U_{aj}=n^{-1/2}\exp(2\pi i aj/n)\), \(a,j\in\mathbb Z/n\mathbb Z\). Select \(J\) from the rank-two determinantal projection with range spanned by the characters of frequencies \(0,1\) on the *index* set. Thus
\[
 \mathbb P(J=\{j,k\})=n^{-2}(2-2\cos(2\pi(j-k)/n))\qquad(j\ne k).
\]
Run the projection experiment with the selected columns of \(U\), now measuring on the output set. Each output marginal is \(2/n\), already conditionally on \(J\). For \(q=a-b\ne0\), write \(c_\ell(d)=\cos(2\pi \ell d/n)\). The conditional output-pair probability is \(n^{-2}(2-2c_q(j-k))\). Therefore, summing over unordered pairs, or half of all ordered pairs (the equal-pair term is zero), gives
\[
 \mathbb P(S=\{a,b\})=\frac{1}{2n^3}\sum_{d=0}^{n-1}(2-2c_1(d))(2-2c_q(d))
  =\begin{cases}
    3/n^2,&q=\pm1,\\
    2/n^2,&q\ne0,\pm1 .
   \end{cases}                                                     \tag{2}
\]
Here \(\sum_d c_\ell(d)=0\) for nonzero \(\ell\), and the average of \(c_1c_q\) equals \(1/2\) for \(q=\pm1\) and zero otherwise because \(n\ge5\).

Suppose that a Hermitian positive contraction \(P\) represented this law. The output always has two points, so \(0=\operatorname{Var}|S|=\operatorname{tr}(P-P^2)\) and \(P\) is a rank-two projection. (The identity follows by summing the one- and two-point determinant formulas.) Factor \(P\) as the Gram matrix of vectors \(u_a\in\mathbb C^2\) of squared norm \(2/n\), and put \(v_a=\sqrt{n/2}\,u_a\). Equation (2) and the determinant on \(\{a,b\}\) force
\[
 |\langle v_a,v_b\rangle|^2=\begin{cases}
 1/4,&a-b=\pm1,\\
 1/2,&a-b\ne0,\pm1 .
 \end{cases}
\]
The traceless Hermitian matrices \(X_a=\sqrt2(v_av_a^*-I_2/2)\) are vectors in a real Euclidean space of dimension three, with inner products \(\operatorname{tr}(X_aX_b)=2|\langle v_a,v_b\rangle|^2-1\). Their Gram matrix would be \(I-A(C_n)/2\), one half the graph Laplacian of the connected cycle; it has rank \(n-1>3\). This contradiction prohibits even a complex Hermitian kernel.

**Real example.** Replace the cyclic group by \(\mathbb F_2^3\), use its real normalized Hadamard character matrix \(U_{aj}=8^{-1/2}(-1)^{a\cdot j}\), and use the input rank-two projection onto the constant character and some nonconstant character indexed by \(s\). The same sum uses \(c_\ell(d)=(-1)^{\ell\cdot d}\), so the average of \(c_s c_q\) is \(1\) if \(q=s\), zero otherwise. Thus the proposed output projection forces normalized line overlaps \(0\) on the matching \(a-b=s\), \(1/2\) on all other distinct pairs. The corresponding traceless Hermitian Gram matrix consists of four blocks \(\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)\), rank four, again impossible even over the complex field.

## Scope and prior

The elementary determinant coefficient identity (1) sits within the established stability-preserver machinery; the argument does not introduce a new general theorem about stable polynomials. The transfer theorem applies it specifically to Lyons's orthonormal-mode mixture and, more generally, to strongly Rayleigh rather than only determinantal selectors. It does not cover mixtures of projections onto arbitrary nonorthogonal selections with the same unmodified selector weights. Targeted searches for the exact §2.5 question and orthonormal-mode transfer located the primary question and the relevant stability tools, but not an earlier answer to these clauses or the obstruction (2).
