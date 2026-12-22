# Unital Hermitian matrix subspaces: when isometric \(L_p\) embedding forces commutation

Research draft. Independent proof audit passed; final priority checking remains separate. This concerns individual Schatten-\(p\) embeddings, not the simultaneous tracial-measure problem.

Let \(V\) be a real linear subspace of the Hermitian \(N\times N\) complex matrices containing \(I_N\). Use normalized trace \(\tau=\operatorname{tr}/N\), so \(\|A\|_{S_p}^p=\tau|A|^p\); this normalization is immaterial to embeddability. For \(p<1\) “isometric” refers to the usual quasi-norm. Put
\[
 s(V)=\max_{A\in V}\#\{\lambda:\lambda\text{ is a distinct eigenvalue of }A\}\le N .
\]

**Theorem.** A real-linear isometric embedding of \(V\) into a commutative \(L_p\) forces all matrices in \(V\) to commute in either of the following regimes:
1. \(p>0\) is not an even integer;
2. \(p=2k\) is even and \(k\ge s(V)\).

Conversely, commuting subspaces embed for every \(p>0\), by common unitary diagonalization. For **every** fixed even \(p\) and every \(d\ge3\), there are noncommuting \(d\)-dimensional unital Hermitian subspaces of some larger matrix order that do embed into \(L_p\). Thus among exponents \(p>0\), the implication “unital finite Hermitian \(L_p\)-embeddability implies commutativity” holds uniformly in matrix order exactly at the noneven exponents. The [Chebyshev companion](unital-hermitian-lp-chebyshev-sharpness.md) shows that the universal matrix-order cutoff is sharp: a noncommuting unital counterexample at even exponent \(2k\) first occurs at order \(k+1\). This does not claim optimality for every prescribed subspace dimension or each individual \(V\).

## 1. Ratios relative to the image of the identity

We may take the target functions real-valued. In fact complex-valued \(L_p\) real-linearly embeds into a real-valued \(L_p\) by using \(c_p^{-1/p}\operatorname{Re}(e^{i\alpha}f)\) on the product with the uniform circle variable \(\alpha\), where \(c_p=\int|\cos\alpha|^p\,d\alpha/(2\pi)>0\).

Fix a proposed embedding \(T\), put \(g_0=T(I_N)\), and let \(g_A=T(A)\) for \(A\in V\). On the set \(g_0\ne0\) put \(d\nu=|g_0|^p\,d\mu\) and \(Y_A=g_A/g_0\). This defines one probability space \(\nu\), and \(A\mapsto Y_A\) is linear, using simultaneous representatives from a finite basis. Its \(p\)-moments are finite. If \(\rho_A=N^{-1}\sum_{j=1}^N\delta_{\lambda_j(A)}\) denotes the ordinary empirical spectral law, isometry along the line \(tI_N+A\) is precisely
\[
 \int |t+Y_A|^p\,d\nu
       +c_A
       =\int |t+\lambda|^p\,d\rho_A(\lambda)
   \qquad(t\in\mathbb R),\qquad
 c_A=\int_{\{g_0=0\}} |g_A|^p\,d\mu .                        \tag{1}
\]
We will show that every \(Y_A\) has law \(\rho_A\).

## 2. Noneven powers recover every spectral law

Let \(\eta=\operatorname{Law}_\nu(Y_A)-\rho_A\). It is a finite signed measure with a finite absolute \(p\)-moment. By (1), the function \(t\mapsto\int |t+y|^p\,d\eta(y)\) is constant. The Fourier transform of \(|t|^p\), restricted to nonzero dual frequency for the convention \(e^{-it\xi}\), is
\[
      C_p|\xi|^{-p-1},\qquad C_p=2\Gamma(p+1)\cos((p+1)\pi/2).
\]
For completeness, damp \(|t|^p\) by \(e^{-\varepsilon |t|}\). Its Fourier transform is \(2\Gamma(p+1)\operatorname{Re}(\varepsilon+i\xi)^{-p-1}\), by the Laplace integral, converging uniformly on compact sets of nonzero frequencies to the displayed function. The damps converge as tempered distributions, proving the punctured-axis formula. The constant \(C_p\) is nonzero exactly when \(p\) is not an even integer.

To apply this without a tacit general convolution assumption for distributions, take \(\psi\in C_c^\infty(\mathbb R\setminus\{0\})\) and use its Schwartz inverse Fourier transform as a test for (1). Fubini in \(t,y\) is justified by \(|t+y|^p\le C( |t|^p+|y|^p)\) and the finite \(p\)-moment of \(\eta\). For each \(y\) the translated pairing is the punctured-axis transform paired against \(\psi\) times the Fourier phase \(e^{iy\xi}\) (or its inverse under the other equivalent convention). The constant term pairs to zero. Consequently \(\widehat{\eta}(-\xi)C_p|\xi|^{-p-1}\) vanishes in distributions off zero. The characteristic transform of a finite signed measure is continuous; hence it is zero everywhere. Uniqueness of the Fourier transform on finite measures gives \(\eta=0\). In particular (1) then also forces \(c_A=0\). This works equally for \(0<p<1\).

## 3. Large even powers recover the law by a nonnegative test

Let \(p=2k\). Polynomial comparison in (1), equivalently expansion before passing to the ratios, gives
\[
 \int g_0^{2k-j}g_A^j\,d\mu=\tau(A^j)\qquad(0\le j\le2k),       \tag{2}
\]
since even powers of Hermitian matrices and real functions remove the absolute values. All terms are integrable by Hölder. If the distinct eigenvalues of \(A\) are \(\lambda_1,\ldots,\lambda_s\) with \(s\le k\), consider the nonnegative homogeneous polynomial test
\[
   g_0^{\,2k-2s}\prod_{\ell=1}^s(g_A-\lambda_\ell g_0)^2 .
\]
By (2) its integral is \(\tau\bigl[\prod_\ell(A-\lambda_\ell I_N)^2\bigr]=0\). This argument uses the even homogeneous polynomial on the whole target measure space; when \(k=s\) its prefactor is literally 1, including on \(g_0=0\). On \(g_0\ne0\) the test is \(|g_0|^{2k}\prod_\ell(Y_A-\lambda_\ell)^2\). Thus \(Y_A\) is supported on \(\{\lambda_\ell\}\) under \(\nu\). For \(0\le j<s\) the strictly positive power \(2k-j\) in (2) makes the \(g_0=0\) set irrelevant, giving \(\int Y_A^j\,d\nu=\tau(A^j)\). These first \(s\) moments determine the mass at each of the \(s\) distinct values by the invertible Vandermonde matrix. Hence again \(\operatorname{Law}_\nu(Y_A)=\rho_A\), including the exact borderline \(k=s\).

## 4. Simultaneous spectral laws force commutation in finite dimension

Choose a real basis \(I_N,A_1,\ldots,A_{d-1}\) of \(V\). The joint law of \((Y_{A_1},\ldots,Y_{A_{d-1}})\) has finite support, because each coordinate individually belongs to a finite spectral set almost surely. Choose one direction separating its distinct support atoms. Its law is an empirical \(N\)-eigenvalue law by §§2–3, so every atom weight in the joint law is an integer multiple of \(1/N\). Repeat the atoms according to these multiplicities. Every matrix \(uI_N+\sum v_i A_i\) then has, as a multiset, the \(N\) fixed linear forms \(u+\sum v_i y_i\) evaluated at those repeated atoms. In particular any Hermitian pair \(A,B\in V\) has property L: the eigenvalues of \(A+tB\) for every \(t\) are furnished by one fixed list of affine linear functions of \(t\).

Here is the classical Hermitian property L implication directly. Among the finite affine functions choose an open interval where their maximum is one affine function. A unit highest eigenvector of \(A+t_0B\) at an interior point \(t_0\) has Rayleigh quotient for \(A+tB\) affine in \(t\), below the maximal affine function throughout that interval and equal at \(t_0\). The two affine functions must agree there. Equality in the Rayleigh bound gives that this vector is a highest eigenvector throughout the interval, and taking two distinct values of \(t\) shows it is a common eigenvector of \(A,B\). Its common eigenvalue line coincides identically with one of the affine spectral branches. The orthogonal complement is invariant under both matrices and inherits property L by removing one copy of this branch from the multiset. Induction on the matrix order gives a common unitary diagonalization, so \(A\) and \(B\) commute. Applied to every pair, this proves all the rigidity claims.

## 5. Even exponents genuinely permit noncommuting examples

Fix \(p=2k\ge2\) and \(d\ge3\). Let \(N=\binom{d+p-1}{p}\), the dimension of real homogeneous polynomials of degree \(p\) in \((u,v)\in\mathbb R\times\mathbb R^{d-1}\). The powers \((u+b\cdot v)^p\) for \(b\in\mathbb R^{d-1}\) span this space: a linear functional annihilating them would give an identically zero polynomial in \(b\), forcing its values on every monomial to vanish. Choose \(N\) points \(b_j\) whose corresponding powers form a basis, and denote the linear forms by \(\ell_j\). Make the \(d-1\) diagonal matrices \(A_i=\operatorname{diag}((b_j)_i)_{j=1}^N\). At this tuple the norm polynomial
\[
 \tau(u I_N+\textstyle\sum_i v_i A_i)^{2k} = N^{-1}\sum_{j=1}^N \ell_j(u,v)^{2k}
\]
has strictly positive coefficients in that fixed polynomial basis. At least one diagonal \(A_i\) is nonscalar, since otherwise the powers could not span. Perturb a different \(A_{i'}\) by a sufficiently small nonzero Hermitian off-diagonal entry between unequal diagonal entries of \(A_i\). This makes the matrices noncommute. The trace polynomial coefficients in the fixed basis vary continuously, and so all remain positive, say \(c_j>0\). The linear coordinate map to \((c_j^{1/p}\ell_j)_{j=1}^N\) is an isometry of the perturbed subspace into real \(\ell_p^N\). The original linear forms span the full degree-one dual (otherwise their powers would not form a basis), so a nonzero parameter has positive norm and the perturbed subspace still has dimension \(d\). This proves the claimed even-exponent distinction. The separate sharpness companion establishes optimality of the universal matrix-order cutoff by a different, explicit construction.

## Scope and prior

- The translate determination of laws at noneven powers is closely related to classical Plotkin–Rudin–Hardin equimeasurability and Neyman's [*Representation of \(L_p\)-norms and isometric embedding in \(L_p\)-spaces*](https://cris.huji.ac.il/en/publications/representation-of-lsubpsub-norms-and-isometric-embedding-in-lsubp/) (1984). The Fourier argument here makes the normalization by the image of \(I_N\), and the possible extra mass on \(g_0=0\), explicit.
- Schwonnek–Werner, [*Wigner distributions for finite-dimensional quantum systems*, Proposition 2](https://arxiv.org/html/1802.08342#S3.SS2) (JMP 2020), already characterize positive measures with exact linear spectral marginals for full-rank states by commutativity, which contains the final law-to-commutation step here. The Hermitian property L commutation theorem is classical Motzkin–Taussky, [*Pairs of matrices with property L*](https://doi.org/10.1090/S0002-9947-1952-0049855-8) (1952); it is not claimed as new. De la Salle, [*Complete isometries between subspaces of noncommutative \(L_p\)-spaces*](https://arxiv.org/abs/0707.0427), proves related rigidity for complete isometries of unital subspaces. Here only ordinary **real-linear scalar norm** isometry into a commutative target is assumed; no matrix-level norm identities or positive map are assumed.
- Heinävaara, [*Planes in Schatten-3*](https://arxiv.org/abs/2207.12812), Theorem 1.0.3 and its proof, already give the real symmetric \(2\times2\) counterexample for every \(p\ne2\): for noneven \(p\) by uniqueness of the two-dimensional \(L_p\) representing measures along pencils including \(I_2\), and for even \(p\) by a fourth-moment obstruction. This is a direct conceptual precedent for the spectral-law step. His [*Tracial joint spectral measures*](https://arxiv.org/abs/2310.03227) gives the general two-dimensional embedding. The present conclusions concern every finite-matrix unital subspace, a large-even cutoff in terms of individual spectral support sizes, and existence of noncommuting unital examples at each fixed even exponent in sufficiently large order. Searches for precisely this unital finite-matrix scalar-isometric rigidity and the even cutoff did not locate an exact published statement. As the noneven proof combines classical ingredients, final priority remains provisional.