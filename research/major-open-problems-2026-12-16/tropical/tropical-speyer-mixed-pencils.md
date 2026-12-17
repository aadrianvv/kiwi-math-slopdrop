# Speyer’s mixed-pencil realizability problem (2005)

We answer David E. Speyer, *Tropical Geometry*, UC Berkeley PhD thesis (2005), p. 91, [Problem 4.5.11](https://websites.umich.edu/~speyer/thesis.pdf#page=100). The positive-definite hypothesis is exactly the one in that problem. The neighboring Problem 4.5.10 on tree dissimilarity is different and was solved earlier (Giraldo and Manon).

## 1. Exact statement and construction over the original Laurent field

Let K = R((t)), ordered by the leading coefficient, and take positive definite symmetric d×d matrices X₁,…,X_n over K, n≥d. For every d-set I write P_I for the coefficient of ∏_(i∈I) x_i in det(∑_i x_i X_i). Then there is a d×n matrix A over K such that
\[
        \operatorname{val}\det A_I=\operatorname{val}P_I
        \qquad(|I|=d).
\]
Its row space answers the realization question. No tropical closure, scalar ambiguity, or larger field is required in the output.

Factor each X_i = B_iB_i^t over R((t^{1/2})). For precision over a discrete Laurent field: ordinary symmetric elimination gives an LDL^t factorization with all diagonal pivots positive by the Schur-complement argument (or ratios of positive leading principal minors). A positive pivot t^m u(t), with u(0)>0, has its positive square root t^{m/2}√u(t) in the indicated quadratic ramified extension, by the recursive/formal binomial square root. Thus all B_i have entries in the *same* half-integer Laurent extension and are invertible. Write b_(i,j) for the columns of B_i.

The block matrix B=[B₁ … B_n] satisfies ∑ x_i X_i = B diag(x₁ I_d,…,x_n I_d) B^t. Cauchy–Binet gives, with I listed increasingly,
\[
  P_I=\sum_{(j_i)_{i\in I}\in[d]^I}
            \det(b_{i,j_i}:i\in I)^2 .
\tag{1}
\]
There is at least one nonzero determinant for each I, since the columns within each block span the ambient $d$-space over the ramified extension and one can select greedily outside the span of previous choices. The first nonzero coefficient of each square is positive. Hence
\[
        \operatorname{val}P_I=
        2m_I,\qquad
        m_I=\min_{(j_i)}\operatorname{val}
                   \det(b_{i,j_i}:i\in I).
\tag{2}
\]
For real constants c_(i,j) define V_i=∑_j c_(i,j)b_(i,j). The coefficient at t^{m_I} of det(V_i:i∈I) is a nonzero polynomial in the c_(i,j), because a minimizer determinant has nonzero leading coefficient and distinct choices (j_i) give distinct scalar monomials. Choose one set of constants outside the finitely many polynomial zero sets. This can be done over R, or even over a sufficiently large integer grid by the degree bound on the product polynomial. Then val det(V_i:i∈I)=m_I for every I at once.

Finally apply the field embedding R((t^{1/2}))→R((t)) sending t^{1/2} to t entrywise to V. It commutes with determinants and doubles every valuation, so its matrix A realizes (2) exactly. Equivalently, factor X_i(t²) over the original field, and take the generic constant mixtures there. This is a direct construction from the given matrices.

The same proof works for positive semidefinite X_i, allowing ∞ when P_I=0, provided the pencil has at least one nonzero squarefree coefficient (else no rank-d object is asserted). For a semidefinite Gram factor: whenever a diagonal entry is positive, pivot there and take the positive semidefinite Schur complement; if all diagonal entries are zero the matrix is zero (evaluate the quadratic form on pair sums and differences). Use zero columns as necessary. If every candidate determinant vanishes, its coefficient and the corresponding constructed minor both vanish automatically. Over real Puiseux or real Hahn series the same proof is immediate with the appropriate exponent rescaling.

## 2. All coefficients at once, via honest copies (stronger exact companion)

Write P_α=[x^α]det(∑_i x_i X_i) for any α∈Z_+^n with |α|=d. Replace each index i by d distinctly labelled copies (i,1),…,(i,d). Give a d-set of labels S the weight val P_α where α_i=|S∩({i}×[d])|. This is realizable by taking an independently generic constant combination of the columns b_(i,j) for *each labelled copy* and then rescaling t as above. Indeed Cauchy–Binet sums squares over choices of exactly α_i distinct columns from each block. In the multilinear determinant of the labelled copies, assignments using a column twice in a block are zero; every nonzero assignment is a possibly signed determinant from that same list. Distinct ordered assignments give distinct monomials in the independent constants (one variable indexed by each labelled copy and its chosen source column). Thus the minimum and the noncancellation proof are exactly as in §1, simultaneous over every labelled subset. If the determinant pencil is not identically zero at least one finite coordinate exists.

**Converse over real Puiseux or Hahn fields.** Suppose a representable rank-d valuated matroid on these d·n labels is invariant, as a specific height vector, under permuting copies within each block. Take a realizing matrix, apply t↦t^{1/2} entrywise, denote its columns in block i by c_(i,j), and put X_i=∑_j c_(i,j)c_(i,j)^t. The matrices are positive semidefinite and Cauchy–Binet gives coefficient valuations exactly equal to the specified height vector on every composition α, since each summand for α has the same valuation (or all are zero). They are all individually positive definite iff the weights on the pure powers d e_i are finite. For only squarefree weights, every real representable vector of finite Plücker heights is already obtained from a positive definite pencil: choose X_i=v_i v_i^t+η² I after applying t↦t^{1/2} to a realizing column v_i, with val η chosen sufficiently large. The unique candidate minor involving the rank-one columns in all participating blocks has the original minimal determinant order; any choice involving a perturbation column has order at least val η plus a fixed uniform lower bound, which can be made larger than all the finite target half-heights. Cauchy–Binet finishes. If infinite Plücker entries are allowed use the rank-one pencil with η=0 instead. No assertion about this converse over the discrete Laurent field, where halving arbitrary input exponents might leave the field.

In modern words this identifies the real tropical points arising from full PSD mixed pencils with the compatible block-symmetric slice of a real tropical Grassmannian on labelled copies. This is unrelated to positive Grassmannian (no sign requirement on the constructed Plücker coordinates).

## 3. Primary literature boundary

* The original is the full realization question and natural construction, not merely the fact the heights are valuated. The thesis credits [Speyer, *Horn’s Problem, Vinnikov Curves and the Hive Cone*, arXiv:math/0311428](https://arxiv.org/abs/math/0311428); its §1.3 Lemma 1 gives positivity of pencil coefficients. Standard Cauchy–Binet and Cholesky are prior ingredients.
* [Al Ahmadieh–Rincón–Vinzant–Yu, *Tropicalizing Principal Minors of Positive Definite Matrices*, arXiv:2410.11220](https://arxiv.org/abs/2410.11220), Theorem 4.1 and equation (6), is strong and close PRIOR mechanism: Gram factorization + positive sum of squared minors + generic row mixing identify valuations of all principal minors of a single PD matrix as a multisymmetric Grassmannian slice and submodular flag slice. The observables there are the principal minors of a single matrix (coefficients of det(diag(x)+A)), not squarefree mixed coefficients of an arbitrary pencil with separately chosen positive definite coefficient matrices. Here the distinct block-column mixture is needed. Their equation (7) and Conjecture 7.9 are different extended boundary statements and are not addressed here.
* [Mundinger, *The image of a tropical linear space*, Theorem 4.12](https://arxiv.org/abs/1808.02150), gives a general generic-lift theorem for tropical images. The grouped-column minimization in the argument above is its special case for block-support image maps.
* [Borcea–Brändén, *Applications of stable polynomials to mixed determinants*, arXiv:math/0604568](https://arxiv.org/abs/math/0604568) and Lorentzian/M-concavity theory are relevant to positivity/valuatedness; those properties by themselves do not show field realizability. Direct keyword searches on Problem 4.5.11, mixed-discriminant tropical Grassmannians and deterministic Gram lifts located no exact prior through the present screen. This is provisional, not a claim that the elementary argument or its components could not be implicit elsewhere.
