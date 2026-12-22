# Real realization and a direct weight test for codimension-two normal compression

Optional companion to *Complete spectral test for normal compressions of codimension two*, 17 December 2026. Same research package, not a separate result. Requires its complete classification for the real-realization statement; the complex rank-two test in §2 has a fully independent proof.

**Theorem 1.** Every spectral pair obtained by a complex codimension-two normal compression can be realized by a real isometry between the two specified diagonal matrices (the diagonal entries themselves can be complex). This does not claim that each actual complex compression subspace is diagonally equivalent to a real subspace.

**Theorem 2.** Fix a source \(\lambda_1,\ldots,\lambda_n\), \(n\ge3\), with distinct points and no three collinear, and any target \(\mu_1,\ldots,\mu_{n-2}\). Put
\[
 L_i(z,x,y)=z-x\Re\lambda_i-y\Im\lambda_i,\qquad
 Q(z,x,y)=\prod_j(z-x\Re\mu_j-y\Im\mu_j).
\]
For each pair \(i<j\), take any nonzero real vector \(q_{ij}\) with \(L_i(q_{ij})=L_j(q_{ij})=0\), and set
\[
 w_{ij}=\frac{Q(q_{ij})}{\prod_{a\notin\{i,j\}}L_a(q_{ij})}.
\tag{1}
\]
Then the source admits the target normal compression if and only if all \(w_{ij}\ge0\) and the Gram test below passes with rank at most one. Equivalently, the complex rank-at-most-two Gram test gives the same answer for these particular weights. For arbitrary source points including repetitions or collinearities, replace (1) by the existence of nonnegative \(w\) for which \(Q=\sum_{i<j}w_{ij}\prod_{a\notin\{i,j\}}L_a\), otherwise keep the same Gram test. In the no-three-collinear setting this is an explicit test with no optimization variables.

## 1. Why real isometries suffice

In the line-block cases in the main classification, ordinary Hermitian Fan–Pall interlacing also realizes the spectra over the reals. For a one-row extension use the real arrowhead with nonnegative squared coefficients given by the negative residues of the ratio of source and target characteristic polynomials. For strict interlacing signs alternate, and weak interlacing follows by perturbing the two ordered lists to strict interlacing and passing to a convergent subsequence of real arrowheads of uniformly bounded norm. For codimension \(r>1\), a source list \(a_i\), target \(b_j\) has intermediate list \(c_i=\max(a_i,b_{i-r+1})\) of size one less than the source, ignoring the second argument for \(i<r\): it interlaces \(a\), and \(c_j\le b_j\le c_{j+r-1}\). Induct. In a nondegenerate hyperbola construction choose \(v\) real in the Hermitian arrowhead, \(b\) real and \(Y=\gamma X^{-1}\); in the coupled-axis construction choose all the vectors in the diagonal eigenspaces real. Restoring any common deleted coordinates is real. Thus in every case one has real symmetric commuting \(X,Y\) and a real compression giving the desired joint spectral labels. Real orthogonal simultaneous diagonalization and the inverse real affine coordinate change prove Theorem 1.

## 2. Polynomial identity and Gram test

Extend \(w\) symmetrically and pick any anchor \(a,b\) with \(A^2=w_{ab}>0\). Write \(I=\{i\notin\{a,b\}:w_{ai}>0\}\) and \(d_i=w_{bi}/w_{ai}\) for \(i\in I\). Require
\[
 G_{ii}=d_i,\quad G_{ij}=\tfrac12\left(d_i+d_j-
 \frac{w_{ab}w_{ij}}{w_{ai}w_{aj}}\right)\quad(i\ne j\in I)
\]
to be positive semidefinite and of rank at most one (real isometry) or at most two (complex isometry). Also require \(w_{ab}w_{ij}=w_{bi}w_{aj}\) whenever \(i,j\ne a,b\), \(i\ne j\), and \(w_{ai}=0\). The empty Gram test is allowed.

Indeed let \(U\) be the two-column isometry whose range is the orthogonal complement of the source compression space. Its squared \(2\)-row determinant magnitudes give \(w\). Cauchy–Binet on the isometry of the compression space, and complementary absolute minors of a unitary matrix, give the polynomial identity in the theorem. The \(n\choose2\) omitted-pair products are a basis for homogeneous ternary forms of degree \(n-2\) when no three source points are collinear: evaluation at \(q_{ij}\) gives nonzero only for the product omitting \(i,j\), and the dimension is \(\binom n2\). Consequently (1) is also sufficient for the polynomial identity; homogeneity makes it independent of the scale of \(q_{ij}\). Coefficients of \(z^{n-2}\) give \(\sum w_{ij}=1\).

For the minor test, choose the column basis of a general full-rank row array of size \(n\times 2\) so its two anchor rows are \((1,0)\) and \((0,A)\). This leaves all determinant magnitudes unchanged: the determinant of the change has modulus \(A/|\det U_{ab}|=1\). Phase each other row, without affecting magnitudes, so its second entry \(r_i=\sqrt{w_{ai}}\) is nonnegative. For \(i\in I\) its first entry must have the form \(-r_i z_i/A\) with \(|z_i|^2=d_i\). The pair \(i,j\in I\) requires \(|z_i-z_j|^2=w_{ab}w_{ij}/(w_{ai}w_{aj})\), hence gives precisely the displayed real Gram of points in \(\mathbb R\) or \(\mathbb C\simeq\mathbb R^2\). A row with \(w_{ai}=0\) has first entry of magnitude \(\sqrt{w_{bi}}/A\) and second entry zero, giving exactly the other identities. These conditions also construct the rows, taking an arbitrary phase for their nonzero first entry in the zero-index case. Finally Cauchy–Binet gives \(\det(U^*U)=\sum w=1\). Orthonormalize the columns by \((U^*U)^{-1/2}\); its determinant is one and all minor magnitudes stay unchanged.

It remains to verify normality of the compression so obtained, not only its directional spectra. Let \(S,T\) be the compressions of the two real diagonal coordinate matrices to the orthogonal complement of these columns. The exact polynomial identity says the eigenvalues of \(S+tT\) are the affine functions \(\Re\mu_j+t\Im\mu_j\) for every real \(t\). For clarity, the elementary Hermitian property L argument is as follows. Take an interval around a time \(t_0\) where distinct affine functions do not cross. Each vector \(u\) in the top eigenspace at \(t_0\), of norm one, has affine Rayleigh quotient bounded above by the one affine top branch throughout the interval, with equality at \(t_0\). Its quotient therefore equals the branch throughout, making \(u\) a top eigenvector at both distinct times and hence a common eigenvector of \(S,T\) with the prescribed pair of slopes and intercept. Remove that top eigenspace and repeat on the orthogonal complement, accounting for coincident identical branches by multiplicity. Thus \(S,T\) commute and the joint eigenvalues are the target labels. This proves the complex Gram test without the main classification; Theorem 1 upgrades it to rank at most one for all these compatible spectral pairs.

Links: Fan–Pall [1957](https://doi.org/10.4153/CJM-1957-036-1) for the original Hermitian and codimension-one normal interlacing. Motzkin–Taussky, *Pairs of matrices with property L*, [Trans. AMS 1952](https://doi.org/10.1090/S0002-9947-1952-0049855-8), for the Hermitian property L phenomenon (proved directly here). Cauchy–Binet and the rank-two Plücker chart are standard; no claim of novelty for those individually.

## Independent overlap and scope (22 December 2026)

Scott Schubr, [An inertia criterion for normal compressions of codimension two](https://research.luminaryoddities.org/normal-compressions-codimension-two-inertia/v/1), DOI [10.5281/zenodo.25463378](https://doi.org/10.5281/zenodo.25463378), publicly released 20 December 2026, independently gives a generic interpolation-weight inertia criterion with cubic arithmetic complexity and an existential weight criterion without general position. The original versions of the three manuscripts in this package were committed on 17 December 2026 (48ec0c5, 8b719ec, 7990aae). We claim no first public priority. The geometric line/hyperbola/coupled-axis classification, real-isometry realization and arbitrary-codimension shared algebraic locus with multiplicities are the distinct contributions here. General higher-codimension sufficiency remains open.
