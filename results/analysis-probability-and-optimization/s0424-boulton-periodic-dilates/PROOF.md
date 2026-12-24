# Exact finite-coefficient and resolvent tests for Boulton's periodic dilation operators

Let \(1<p<\infty\), let \(e_n(x)=\sqrt2\sin(n\pi x)\) on \((0,1)\), and let \(f\) be the odd 2-periodic extension of a function in \(L^p(0,1)\). In particular, \(f\) may be continuous and have the additional midpoint-even symmetry in the original question. Write \(c_n\) for its coefficients in the normalized sine system. On finite sine series define \(A_c e_m=f(m\,\cdot)\). For \(N\ge1\), set
\[
 C_N(c)_{k,j}=\begin{cases}c_{k/j}&j\mid k,\\0&j\nmid k,\end{cases}
 \qquad 1\le j,k\le N.
\]

**Theorem.** The operator \(A_c\) is bounded on \(L^p(0,1)\) if and only if \(\sup_N\|C_N(c)\|_{\ell^p_N\to\ell^p_N}<\infty\); its operator norm is exactly that supremum. For bounded \(A_c\) and \(\lambda\in\mathbb C\),
\[
 \boxed{\quad
 \lambda\notin\sigma_{L^p}(A_c)
 \quad\Longleftrightarrow\quad
 \lambda\ne c_1\ \text{and}\
 \sup_N\|(C_N(c)-\lambda I_N)^{-1}\|_{\ell^p_N\to\ell^p_N}<\infty .
 \quad}
 \tag{1}
\]
Whenever finite, the supremum on the right of (1) is exactly \(\|(A_c-\lambda I)^{-1}\|\). No Fourier absolute summability is assumed. In particular, the spectrum on the two Hölder-dual spaces is the same, and it can only shrink as the exponent moves from either one toward \(2\).

**Original question and priority.** [Boulton's 2015 AIM question, original one-page sheet](https://nsa.fjfi.cvut.cz/problems/04_AIM_2015/2015-03/2015-03_AIM_Boulton_1.pdf#page=1), also [AIM collected list §2.1](https://aimath.org/pastworkshops/nonselfadjointproblems.pdf#page=1), asks for necessary and sufficient Fourier coefficient conditions for \(0\notin\sigma(A_c)\) when \(p\ne2\). Equation (1), together with the explicit boundedness test when boundedness is not known, supplies them. The conclusion is equivalence to the sine basis via a bounded isomorphism; it does not classify arbitrary conditional Schauder bases of dilates not known to be equivalent to the sine basis. Hedenmalm–Lindqvist–Seip [Theorems 3.1 and 5.2](https://arxiv.org/abs/math/9512211) give the \(p=2\) Dirichlet-series characterization. [Mityagin (2016)](https://arxiv.org/abs/1612.06791) treats trigonometric-polynomial systems and polydisk zero tests. The 2026 [dilated-system survey §1.7(E), §1.8(E)](https://arxiv.org/pdf/2612.00373#page=14) discusses the Hilbert/Bohr transform, including the distinction between conditional and equivalent bases. The upper comparison for finite kernels is classical amenable transference in elementary form; the reverse below uses localized odd high carriers to isolate any prescribed finite coefficient matrix, including when the original Fourier series is not absolutely summable. A targeted search for the arbitrary-\(p\) isometric divisibility comparison or exact finite-section resolvent test did not find a matching result.

## 1. The arithmetic matrices and the upper comparison

Work on the circle \(\mathbb T=\mathbb R/\mathbb Z\) with normalized Haar measure. Sending a function on \((0,1)\) to its odd 2-periodic extension composed with \(x\mapsto2x\) is an isometry onto the odd subspace of \(L^p(\mathbb T)\). It takes \(e_m\) to the normalized sine at frequency \(m\), and integer dilation becomes \(D_nh(x)=h(nx)\), an isometry. Its Fourier effect is multiplication of both positive and negative frequency indices by \(n\).

Let \(\mathcal C_p(c)=\sup_N\|C_N(c)\|_p\), allowing infinity. It equals the norm of Dirichlet convolution by \(c\) on \(\ell^p(\mathbb N)\), with output on finite-support input \(v\) given by \((T_c v)(k)=\sum_{j\mid k}c_{k/j}v(j)\). Indeed finite sections are coordinate compressions; conversely the full \(\ell^p\) norm of the output on a finitely supported input is the increasing limit of its initial-section norms. The norm is unchanged if one instead uses \(\ell^p(\Gamma)\) for the discrete multiplicative group \(\Gamma=\mathbb Q_{>0}\), with \(c\) supported on the positive integers:
\[
 (T_c v)(\gamma)=\sum_{n\ge1}c_n v(\gamma/n).
 \tag{2}
\]
For finite-support \(v\) each output coordinate has a finite sum. Multiplying the support of \(v\) by a common integer denominator places it in \(\mathbb N\), where every output coordinate outside \(\mathbb N\) is zero. The multiplication is an isometry of \(\ell^p(\Gamma)\) commuting with (2). This proves the equality of the two norms.

For now suppose \(c\) is supported on a finite set \(S\subset\mathbb N\). For a finitely supported sequence \(u\) on \(\Gamma\), the operator \(u(\gamma)\mapsto\sum_{n\in S}c_nu(n\gamma)\) has the same norm as (2), by the isometric inversion \(\gamma\mapsto\gamma^{-1}\). Let \(E_L\) be the integers with prime factors from the finitely many primes in \(S\), with each exponent between \(0\) and \(L\); enlarge \(S\) by 1 if necessary. Then \(|S E_L|/|E_L|\to1\). If \(A_c=\sum_{n\in S}c_nD_n\), apply (2), in its inverted convention, to \(u_x(\gamma)=h(\gamma x)\) on \(SE_L\), zero elsewhere. Haar invariance under every positive integer dilation gives
\[
 |E_L|\|A_ch\|_p^p
 =\int\sum_{\gamma\in E_L}\Big|\sum_{n\in S}c_n h(n\gamma x)\Big|^pdx
 \le \mathcal C_p(c)^p |SE_L|\|h\|_p^p .
\]
Taking \(L\to\infty\) proves the upper bound, in particular on the odd subspace.

For arbitrary \(c\) with \(\mathcal C_p(c)<\infty\), choose a nonnegative Schwartz function \(\kappa\) on \(\mathbb R\), with integral one and compactly supported Fourier transform (normalize the squared modulus of the inverse Fourier transform of a nonzero smooth compactly supported function). Set
\[
 c^{(R)}_n=c_n\int_{\mathbb R}\kappa(t)e^{it\log n/R}\,dt .
\]
Each such sequence has finite support and \(c^{(R)}_n\to c_n\). Formula (2) and averaging conjugations by the isometries \(u(\gamma)\mapsto e^{it\log\gamma/R}u(\gamma)\) give \(\mathcal C_p(c^{(R)})\le\mathcal C_p(c)\). The associated finite dilation sums therefore have this same upper norm bound. Their matrix coefficients on any two finite sine series converge, because each tested frequency sees only finitely many divisors. On these dense test spaces the limit bilinear pairing has bound \(\mathcal C_p(c)\|h\|_p\|g\|_{p'}\); extend by continuity and use \(L^p\)-duality. The limiting bounded operator has the prescribed sine coefficients on each \(e_m\), hence equals \(A_c\) when \(f\) is given. This argument also constructs \(A_c\) from any sequence with finite \(\mathcal C_p(c)\), without assuming a given \(f\).

## 2. The exact reverse: high frequency carriers that isolate divisibility

Suppose \(A_c\) is bounded. Fix finitely supported complex coefficient arrays \(v=(v_j)\), \(w=(w_k)\) on \(\mathbb N\), and let \(E\) be the union of their supports. Choose an irrational \(y\in\mathbb T\). The finitely many fibers \(D_j^{-1}(\varepsilon y)=\{x:jx=\varepsilon y\}\), indexed by \(j\in E,\varepsilon=\pm1\), are pairwise disjoint: membership in two different indexed fibers would give \((\varepsilon'j-\varepsilon k)x=0\) with a nonzero integer coefficient, making \(x\), and hence \(y\), rational. Fix a sufficiently small open interval \(B\) about \(y\) so that the families \(\{x:jx\in B\}\) and \(\{x:jx\in -B\}\) are still pairwise disjoint. All have measure \(|B|\). The notation here refers to inverse images under \(x\mapsto jx\).

Let \(b\) be a trigonometric polynomial approaching \(\mathbf1_B\) in \(L^{\max(p,p',2)}\). For an integer \(M\) larger than the Fourier degree of \(b\), the function
\[
 \psi_M(x)=b(x)e^{2\pi i Mx}-b(-x)e^{-2\pi i Mx}
\]
is odd and has Fourier support in \(\pm(M+[-K,K])\), where \(K\) bounds the Fourier degree of \(b\). Set \(F_M=\sum_jv_jD_j\psi_M\) and \(G_M=\sum_kw_kD_k\psi_M\). Replacing \(b\) by \(\mathbf1_B\) makes the summands, including the two signs, disjoint. The triangle inequality, with errors at most \(2(\sum_j|v_j|)\|b-\mathbf1_B\|_p\) and \(2(\sum_k|w_k|)\|b-\mathbf1_B\|_{p'}\), therefore gives
\[
 \|F_M\|_p\longrightarrow(2|B|)^{1/p}\|v\|_{\ell^p},\qquad
 \|G_M\|_{p'}\longrightarrow(2|B|)^{1/p'}\|w\|_{\ell^{p'}} ,
 \tag{3}
\]
uniformly in the choice of larger \(M\) as the approximants \(b\) improve. Also \(\|\psi_M\|_2^2=2\|b\|_2^2\) since its two Fourier bands are disjoint.

For each fixed \(b\), take \(M\) large enough that for every \(j,k\in E\) the only integer \(n\ge1\) for which the frequency bands of \(D_nD_j\psi_M\) and \(D_k\psi_M\) can intersect is \(n=k/j\). In fact a common frequency must have the same sign in both bands and satisfy \(nj(M+a)=k(M+a')\) with \(|a|,|a'|\le K\). The possible ratios \(n=(k/j)(M+a')/(M+a)\) approach \(k/j\) uniformly, so there is no integer except possibly \(k/j\), and then \(j\mid k\). If \(nj=k\), the two functions coincide. The sine coefficient rule for \(A_c\) thus gives the exact finite pairing
\[
 \langle A_cF_M,G_M\rangle
 =2\|b\|_2^2\sum_{j\mid k}c_{k/j}v_j\overline{w_k}.
 \tag{4}
\]
The rule is legitimate for arbitrary \(c\): \(F_M,G_M\) are finite sine series, and a tested output Fourier coefficient involves finitely many divisors. It is not an assertion of operator-norm convergence of the unsmoothed series of dilations.

Bound the absolute value in (4) by \(\|A_c\|\|F_M\|_p\|G_M\|_{p'}\) and let the approximants \(b\) tend to \(\mathbf1_B\), taking \(M\) sufficiently large for each. Equation (3) cancels the factor \(2|B|\). Since \(v,w\) were arbitrary, duality gives \(\mathcal C_p(c)\le\|A_c\|\). Together with §1 this proves the exact norm identity without a smoothness or absolute-summability condition on the coefficient sequence.

## 3. Inversion and dual exponent symmetry

For the resolvent replace \(c_1\) by \(c_1-\lambda\), leaving all other \(c_n\) unchanged; write \(a\) for this sequence. If \(a_1=0\), every output has zero first sine coefficient, so the operator is not onto. Otherwise the unique formal Dirichlet inverse \(d\) has \(d_1=1/a_1\) and
\[
 d_n=-a_1^{-1}\sum_{\substack{j\mid n\\j>1}}a_j d_{n/j}\qquad(n>1).
\]
For all \(N\), \(C_N(d)=C_N(a)^{-1}\), by entrywise finite divisor convolution. If these inverses have bounded norms, §1 produces \(A_d\), and the finite divisor formula for each output coefficient proves both \(A_aA_d=I\) and \(A_dA_a=I\), first on sine polynomials and then by density. The divisor formula for general \(L^p\) input follows by approximating by finite sine series since the coefficient functionals are continuous. Conversely, if \(A_a^{-1}\) exists then it commutes with every \(D_j\), as \(A_a\) does. Its columns are the dilations of \(A_a^{-1}e_1\), whose coefficients must be \(d\) by the same divisor formula. The exact norm identity gives its norm, proving (1). This compares spectra for the positive-semigroup operator; it does not identify that spectrum with the spectrum on the full group \(\Gamma\), where inverses may have negative prime powers.

On \(\Gamma\) the adjoint convolution has coefficients \(\overline{c_{\gamma^{-1}}}\). Inversion of \(\Gamma\) and complex conjugation are isometries on sequence spaces, so the \(p\) and \(p'\) convolution norms coincide, including the compatible assertion of boundedness. Apply this to \(c\) and to each formal inverse \(d\). This proves equal spectra and equal corresponding operator/resolvent norms at dual exponents. Interpolation on \(\ell^p(\Gamma)\) bounds both the operator and the same inverse at every exponent between \(p\) and \(p'\), proving the stated spectral nesting.