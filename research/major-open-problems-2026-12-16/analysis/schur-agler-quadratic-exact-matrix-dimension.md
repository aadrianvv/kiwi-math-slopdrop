# The exact universal matrix size for homogeneous quadratic Schur–Agler norms

Independently checked research draft, 17 December 2026. A [companion](schur-agler-no-finite-universal-tests.md) answers the separate full-class question with no degree bound.

Let \(\|p\|_{\rm SA}\) denote the supremum of \(\|p(T_1,\ldots,T_n)\|\) over all commuting \(n\)-tuples of contractions on complex Hilbert spaces, for a scalar homogeneous quadratic polynomial \(p\). For polynomials, this supremum is unchanged if one requires strict contractions, or contraction tuples whose joint spectrum lies in the open polydisk: apply \(T\mapsto \rho T\) and let \(\rho\uparrow1\). The word “attains” below refers to the closed contraction ball; for strict contractions it is a supremum statement.

**Theorem.** The least integer \(D(n)\) for which every such \(p\) attains \(\|p\|_{\rm SA}\) on a commuting tuple of \(D(n)\)-by-\(D(n)\) complex contraction matrices is
\[
D(n)=
\begin{cases}
1& n=1,2,\\[2pt]
2+\left\lfloor\dfrac{\sqrt{8n+1}-1}{2}\right\rfloor&n\ge3.
\end{cases}
\]
For \(n\ge3\), the extremizing matrices can always be chosen with every triple product zero. For each \(n\ge3\) the lower bound is witnessed by an explicitly given polynomial with real rational coefficients. In smaller dimension its norm supremum is **strictly** lower, even over all commuting tuples in the closed contraction ball.

## 1. An exact finite real Gram problem

Write \(p(z)=\sum_{i,j=1}^n A_{ij}z_i z_j\) with \(A\) complex symmetric. Inner products are linear in the first variable. Fix a coordinate conjugation on the Hilbert space, and use \(x\cdot y=\langle x,\bar y\rangle\) for the corresponding complex-bilinear symmetric form. For any commuting contraction tuple \(T\) and unit vectors \(\xi,\eta\), put \(u_i=T_i\xi\) and \(v_i=\overline{T_i^*\eta}\). Then \(u_i\cdot v_j=\langle T_jT_i\xi,\eta\rangle\) is symmetric in \(i,j\). The vectors
\[
 z_i=\left(\frac{u_i+v_i}{2},\frac{\mathrm i(u_i-v_i)}2\right)
\]
in the doubled Hilbert space have squared norms \((\|u_i\|^2+\|v_i\|^2)/2\le1\) and satisfy
\[
 z_i\cdot z_j=(u_i\cdot v_j+v_i\cdot u_j)/2
             =\langle T_iT_j\xi,\eta\rangle.
\]
The real and imaginary parts of the \(z_i\) lie in the real Hilbert space fixed by conjugation. Their real span has dimension at most \(2n\); a real orthonormal basis identifies the \(z_i\) with complex Euclidean vectors in at most \(2n\) coordinates without changing their Hermitian norms or bilinear pairings.

Conversely, from any complex Euclidean vectors \(z_i\in\mathbb C^s\) with \(\|z_i\|\le1\), define commuting operators on \(\mathbb C\oplus\mathbb C^s\oplus\mathbb C\) by
\[
 T_i(a,h,b)=(0,a z_i,z_i^{\mathsf T}h).
\]
They are contractions since the two nonzero output coordinates are orthogonal and each block has norm \(\|z_i\|\). Their products are \(T_iT_j(a,h,b)=(0,0,a z_i^{\mathsf T}z_j)\), and every triple product is zero. In particular \(\|p(T)\|=|\sum_{ij}A_{ij}z_i^{\mathsf T}z_j|\). This is the classical Varopoulos block construction. It follows that
\[
 \|p\|_{\rm SA}
 = \sup_{\|z_i\|\le1}\operatorname{Re}\sum_{ij}A_{ij}z_i^{\mathsf T}z_j,
 \tag{1}
\]
where the vectors may be restricted to \(\mathbb C^{2n}\). Replacing modulus by real part does not change the supremum, since every vector can be multiplied by the same complex unit scalar and the value then rotates by its square.

Write \(z_i=a_i+\mathrm ib_i\), with \(a_i,b_i\) real, and let \(G\) be the real Gram matrix of \((a_1,\ldots,a_n,b_1,\ldots,b_n)\). The constraints and expression in (1) are exactly
\[
 G\succeq0,\qquad G_{ii}+G_{n+i,n+i}\le1\ (1\le i\le n),
\qquad
\operatorname{Re}\sum_{ij}A_{ij}\bigl(G_{ij}-G_{n+i,n+j}
             +\mathrm i G_{i,n+j}+\mathrm i G_{n+i,j}\bigr).
 \tag{2}
\]
Every such \(G\) has a real Gram factor and gives back admissible complex vectors. The feasible set is compact, since its diagonal is bounded and \(|G_{ij}|\le\sqrt{G_{ii}G_{jj}}\). Its real linear objective takes its maximum at an extreme point.

## 2. Rank compression

Let an extreme feasible point have real rank \(s\), and factor it as \(G=XX^{\mathsf T}\), where \(X\) has \(s\) linearly independent columns. If \(s(s+1)/2>n\), there exists a nonzero real symmetric \(s\)-by-\(s\) matrix \(K\) such that
\[
 (XKX^{\mathsf T})_{ii}+(XKX^{\mathsf T})_{n+i,n+i}=0
 \qquad(1\le i\le n).
\]
Then \(X(I\pm\epsilon K)X^{\mathsf T}\) are distinct feasible matrices for sufficiently small \(\epsilon>0\), since \(I\pm\epsilon K\succeq0\), with average \(G\). This contradicts extremality. Consequently \(s\le r\), where \(r\) is the largest integer with \(r(r+1)/2\le n\). Factoring (2) in \(s\) dimensions and applying the construction in §1 gives extremizing matrices of size at most \(r+2\), with every triple product zero. One may pad by a zero tuple to get size exactly \(r+2\).

If \(n\le2\) then \(r=1\), and the optimizing \(z_i\) are complex scalars, whose commuting scalar tuple gives \(p(z)=\sum A_{ij}z_i z_j\) directly. Thus in those cases dimension one is sufficient. The zero polynomial requires no special construction; it has norm zero on every tuple.

## 3. Sharp lower bound, even for real rational polynomials

Fix \(r\ge2\) and first take \(N=r(r+1)/2\) variables, indexed by \(j\in\{1,\ldots,r\}\) and by pairs \(jk\) with \(j<k\). Let \(W\) be the real \(N\)-by-\(r\) matrix whose rows are
\[
 w_j=e_j,\qquad w_{jk}=\tfrac35e_j+\tfrac45e_k.
\]
All rows have unit norm, and \(W\) has full column rank. Put \(A=W(W^{\mathsf T}W)^{-1}W^{\mathsf T}\), the real orthogonal projection onto \(\operatorname{im}W\), and \(p_A(z)=\sum A_{ij}z_i z_j\). This has rational coefficients. By the real rows \(z_i=w_i\) in §1, it has a tuple of size \(r+2\) with norm
\[
 \operatorname{Tr}(W^{\mathsf T}AW)
 =\operatorname{Tr}(W^{\mathsf T}W)=N.
\]
On every tuple the bound \(N\) follows directly from \(\|A\|=1\):
\[
 |\langle p_A(T)\xi,\eta\rangle|
 =|\langle (A\otimes I)u,v\rangle|
 \le\|(A\otimes I)u\|\,\|v\|
 \le\|u\|\,\|v\|\le N,
 \tag{3}
\]
with \(u=(T_i\xi)_i,\ v=(T_i^*\eta)_i\) for unit \(\xi,\eta\). The equality in the first display uses the real symmetric coefficients and the convention on inner products.

Suppose a finite-dimensional commuting contraction tuple reaches norm \(N\), and choose \(\xi,\eta\) so the coefficient in (3) is exactly \(N\). Equality forces every \(u_i,v_i\) to have norm one, \(u\in\operatorname{im}(A\otimes I)\), and \(u=v\): the middle equality is the norm equality for an orthogonal projection, and the positive equality in Cauchy–Schwarz fixes the phase. Set \(f_j=u_j\) for the single-index rows. The description of the image gives
\[
 u_{jk}=\tfrac35 f_j+\tfrac45 f_k .
 \tag{4}
\]
For each index \(i\), whether single or paired, saturation of the two contractions at \(\xi,\eta\) gives
\[
 T_i^* u_i=\xi,\quad T_i u_i=\eta,\qquad
 T_i^2\xi=\eta,\quad (T_i^*)^2\eta=\xi.
 \tag{5}
\]
For example, \(\|T_i^*\eta\|=1\) implies \(T_iT_i^*\eta=\eta\) since \(I-T_iT_i^*\succeq0\); the other identity is adjoint-symmetric.

For \(j<k\), \(T_{jk}-\frac35 T_j-\frac45 T_k\) kills \(\xi\) by (4) and commutes with these operators. Hence the squares of \(T_{jk}\) and \(\frac35 T_j+\frac45 T_k\) agree on \(\xi\). By (5) and \((3/5)^2+(4/5)^2=1\), this gives \(T_jT_k\xi=0\). The same comparison for the commuting adjoints on \(\eta\) gives \(T_j^* T_k^*\eta=0\). Thus
\[
 T_j f_k=T_j^* f_k=0\quad(j\ne k).
 \tag{6}
\]
In particular, for \(j\ne k\), \(\langle f_j,f_k\rangle=\langle T_j\xi,f_k\rangle=0\). For each \(k\) choose \(j\ne k\). Because \(T_j^*T_j\xi=\xi\), \(T_j T_j^*\eta=\eta\) and (6), both \(\langle \xi,f_k\rangle\) and \(\langle\eta,f_k\rangle\) vanish. Finally, choosing \(j\ne k\), \(\eta=T_k^2\xi\) implies \(T_j\eta=T_k T_jT_k\xi=0\). Again \(T_j^*T_j\xi=\xi\) implies \(\langle\xi,\eta\rangle=0\). We have \(r+2\) orthonormal vectors \(f_1,\ldots,f_r,\xi,\eta\). Hence the dimension is at least \(r+2\).

The smaller finite-dimensional closed-ball tuples form a compact set (commutation is closed; the norms are bounded), on which polynomial evaluation norm is continuous. Nonattainment of \(N\) therefore makes their supremum strictly less than \(N\). For arbitrary \(n\ge3\), choose the \(r\) in §2 and regard this same polynomial in the first \(N\le n\) variables. Any tuple attaining its norm restricts to a tuple attaining it for the first \(N\) variables. This proves sharpness for every \(n\).

## 4. Relation to the old question and known machinery

* J. Agler, J. E. McCarthy and N. J. Young, [Calcular algebras](https://www.math.wustl.edu/~mccarthy/public_papers/Einheitsstellensatz.pdf), 2019, Example 1.8 on p. 4, formulate the minimum carrier dimension that recovers the full Schur–Agler class of the polydisk, including whether it must be infinite when \(n\ge3\). The theorem here determines this minimum exactly **when one tests scalar homogeneous degree-two polynomials**. The linked companion separately answers the full fixed-\(n\) question for arbitrary degrees. Because the lower bound has a strict norm gap, it equally separates the corresponding restricted unit balls after rescaling the witness.
* N. Th. Varopoulos's 1974 construction, and the general commuting block model in R. Gupta and S. K. Ray, [On a Question of N. Th. Varopoulos and the constant \(C_2(n)\)](https://arxiv.org/abs/1611.06726), Definition 2.5, are the background for §1. Gupta–Ray Theorem 2.6 identifies the corresponding positive-semidefinite coefficient norm with a vector correlation optimization in their study of dimension-free constants. That argument does not force the minimum matrix size of all exact witnesses. The rank perturbation in §2 is the real semidefinite extreme-point rank argument.
* Holbrook's four-dimensional example and Knese's three-dimensional von Neumann theorem already recover the \(n=3\) lower threshold in the sense relevant to this theorem. The new sharp dimension count is across all \(n\), in particular the unbounded thresholds \(5,6,\ldots\) and the upper bounds for every complex-coefficient quadratic.
* M. Hartz and Y. Wang, [On the Schur–Agler Norm](https://arxiv.org/abs/2602.14047), February 2026, Lemma 3.4 and Proposition 4.2, give finite semidefinite formulations for every homogeneous degree and nilpotent tests without an exact optimizing matrix-size bound. Our specific real Gram formulation derives from the quadratic block test; the sharp lower bound uses equality for the explicit projection witnesses.
* Targeted searches for the exact quadratic test dimension, dimension growth from rank of commuting norm tests, and quadratic Schur–Agler rank reduction found the above references, but did not locate the stated all-\(n\) sharp formula. This is a screened novelty assessment, not exhaustive certification.