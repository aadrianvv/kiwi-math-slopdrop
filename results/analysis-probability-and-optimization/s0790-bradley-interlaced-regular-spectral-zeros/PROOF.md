# Interlaced mixing: classification of finitely many regularly varying spectral zeros

Research manuscript. Independently checked internally; not externally refereed.

## 1. Statement and scope

Let \(f\) be a nonzero continuous nonnegative spectral density on the unit circle with finite zero set \(\{e^{it_1},\ldots,e^{it_s}\}\). Assume at each zero a **two-sided common asymptotic**
\[
 f(e^{i(t_j+t)})\sim |t|^{\beta_j}L_j(1/|t|)\qquad(t\to0,\ t\ne0),
 \tag{1}
\]
where \(\beta_j\ge0\) and \(L_j\) is measurable, eventually positive and slowly varying at infinity; \(\beta_j=0\) necessarily has \(L_j(R)\to0\). The empty zero set is allowed.

**Theorem.** Under (1), the interlaced linear correlation \(r_f^\ast(n)\) tends to zero if and only if every \(\beta_j\) is a positive even integer. In the negative case, a zero with non-even positive index already gives \(\inf_n r_f(n)>0\) for the ordinary past–future linear correlation. A zero with index \(0\) gives \(r_f^\ast(n)=1\) for every \(n\).

More precisely, with \(\widehat u(t)=\sum_k u_ke^{-ikt}\) for a finitely supported sequence and \(Q_f(u,v)=\int_{\mathbb T}f\,\widehat u\,\overline{\widehat v}\,dt/(2\pi)\), \(r_f^\ast(n)\) is the supremum of \(|Q_f(u,v)|/\sqrt{Q_f(u,u)Q_f(v,v)}\) when the two supports are at distance at least \(n\); \(r_f(n)\) restricts them to opposite half-lines with that gap. These are [Bradley (2005), (6.3)–(6.7)](https://arxiv.org/pdf/math/0511078#page=23). Thus this is an exact spectral criterion for the class (1) in [Question 8](https://arxiv.org/pdf/math/0511078#page=26), and by [his equation (7.1)](https://arxiv.org/pdf/math/0511078#page=28) for [Question 9, real stationary Gaussian sequences with even \(f\)](https://arxiv.org/pdf/math/0511078#page=29).

This does not assert the full unrestricted criterion: infinite zero sets, mismatching one-sided asymptotics, and zeros with no regularly varying equivalent are outside the theorem. The finite positive continuous case and the case \(L_j\to c_j\in(0,\infty)\) at positive even orders follow from the classical positive continuous density theorem (in the latter case divide out a finite polynomial, then use a finite filter). The new issue is an arbitrary slowly varying factor, which can vanish, diverge, or oscillate even after the polynomial zeros are removed, without a sign assumption on the spectral Fourier coefficients. A separate jump-spectrum manuscript gives sharp rates in its own narrower signed-moment family.

We use the uniform convergence and Potter bounds for regular variation, plus the smooth variation and summation theorems of [Bingham–Goldie–Teugels, *Regular Variation*, §§1.2, 1.5, 1.8](https://www.cambridge.org/core/books/regular-variation/A71D6C4A65CFC1806E1DB7109128A358). In particular, a positive slowly varying \(L\) can be replaced asymptotically by a positive smooth representative with \(x^h L^{(h)}(x)=o(L(x))\) for every integer \(h\ge1\). Potter bounds, with constants increased to incorporate any fixed initial integer values, will always be used in both directions.

## 2. Localized tests: necessity

Let \(t_0\) be one of the zeros. For \(\beta>0\) in (1), take two nonzero nonnegative smooth bumps \(\varphi,\psi\) supported in \((0,1)\) and \((3,4)\) respectively. Use \(u_k=e^{ikt_0}\varphi(k/R)\), \(v_k=e^{ikt_0}\psi(k/R)\) for integers \(R\to\infty\). The supports lie on opposite sides of one gap of length at least \(R\). Poisson summation gives
\[
 R^{-1}\widehat u(t_0+\xi/R)
      =\sum_{\ell\in\mathbb Z}\widehat\varphi_{\mathbb R}(\xi+2\pi R\ell)
      \quad (|\xi|\le\pi R),
\]
where the real-line transform uses \(e^{-i\xi x}\). This converges pointwise to the main term and is bounded by \(C_A(1+|\xi|)^{-A}\) for any fixed \(A\), uniformly on the indicated interval; the same holds for \(v\). After multiplication by \(R^{\beta-1}/L(R)\), each spectral form therefore converges to the real-line form with symbol \(|\xi|^\beta\). For domination on \(|\xi|\le\delta R\) use (1) and Potter: the normalized symbol is bounded by \(C|\xi|^\beta\max(|\xi|^\epsilon,|\xi|^{-\epsilon})\) with small \(\epsilon\) and sufficiently small fixed \(\delta\). The remaining \(|\xi|>\delta R\) is negligible by \(f\) bounded, \(L(R)^{-1}=O(R^\epsilon)\), and the rapid Fourier decay. The two limiting diagonal forms are finite and positive.

For \(x\ne0\), the regularized inverse transform of \(|\xi|^\beta e^{-\epsilon|\xi|}\) is
\[
             \frac{\Gamma(\beta+1)}{\pi}
                         \operatorname{Re}(\epsilon-i x)^{-\beta-1}.
\]
It converges uniformly on the compact range of bump differences to a nonzero multiple of \(|x|^{-\beta-1}\) unless \(\beta\) is an even integer, since the coefficient is \((\Gamma(\beta+1)/\pi)\cos((\beta+1)\pi/2)\). For these disjoint bumps, applying the regularized identity and then dominated convergence on each side shows their limiting cross form is nonzero. Thus \(r_f(R)\) is bounded below at all large \(R\), proving the claimed obstruction.

For an index-zero zero we instead construct interlaced tests. Fix a gap \(n\ge1\), take an even period \(q=2m\gg n\), and let \(a,b\) be period-\(q\) masks: \(a=1\) on residues \(0,\ldots,m-n\), zero on the others, and \(b\) is its shift by \(m\). Their two periodic supports have distance at least \(n\). Truncate to \(N\) full periods and multiply both sequences by \(e^{ikt_0}\). As \(N\to\infty\) at fixed \(q\), normalized by \(Nq\) their spectral form converges to the discrete form
\[
         \sum_{j=0}^{q-1} f(e^{i(t_0+2\pi j/q)})
                         \widetilde a_j\overline{\widetilde b_j},
 \tag{2}
\]
where \(\widetilde a_j=q^{-1}\sum_{s=0}^{q-1} a_s e^{-2\pi i js/q}\); likewise for the diagonal forms. Indeed the Fourier transforms are their one-period polynomials times the common length-\(N\) Dirichlet sum at frequency \(q(t-t_0)\), and its squared modulus divided by \(N\) is the Fejér kernel. The two limiting diagonal forms coincide because \(\widetilde b_j=(-1)^j\widetilde a_j\). Each is \(\gtrsim L(q)\) as \(q\to\infty\), using the term \(j=1\), for which \(|\widetilde a_1|\to1/\pi\). The form of their sum is at most \(\|f\|_\infty\,2(n-1)/q\): frequency zero contributes nothing, and by finite Parseval the nonzero-frequency squared mass is bounded by that of the missing mask of \(2(n-1)\) residues. Since \(q^{-1}=o(L(q))\), the normalized real cross forms tend to \(-1\). The truncations retain the gap, so \(r_f^\ast(n)=1\).

## 3. Regional second-difference Poincaré

For the positive direction first study a single quadratic zero, with a slowly varying \(L\) not assumed monotone. Extend \(L\) to have positive finite values on all positive integers. For an integer interval \(I\), define
\[
  \mathcal E_I(u)=
  \sum_{\substack{x,x+2k\in I\\ k\ge1}}\frac{L(k)}{k^3}
                   |u_{x+2k}-2u_{x+k}+u_x|^2 .
\]
There is a constant \(c>0\), independent of \(I\), such that for \(N=|I|\ge2\),
\[
       \mathcal E_I(u)\ge c\,\frac{L(N)}{N^2}
                        \min_{p\ {\rm affine}}\sum_{i\in I}|u_i-p(i)|^2 .
 \tag{3}
\]
We give the uniform finite-interval proof because the affine nullspace matters. Potter gives \(L(k)/k^3\gtrsim L(N)/N^3\) for \(1\le k\le N\). It is enough to prove a constant positive gap modulo affine functions for the unweighted matrix \(B_N\) of the form \(N^{-1}\sum_{x,x+2k\in[0,N-1]}|\Delta_k^2u_x|^2\) in usual counting norm. Equivalently, use counting norm divided by \(N\) and quadratic form \(N^{-2}\sum|\Delta_k^2u_x|^2\).

In the latter convention, the operator matrix diagonal at \(p\) is
\[
   D_N(p)=N^{-1}\bigl(\lfloor(N-1-p)/2\rfloor+\lfloor p/2\rfloor+
                                  4\min(p,N-1-p)\bigr),
\]
and for \(p<q\) the off-diagonal entry is \(N^{-1}\) times
\[
    \mathbf1_{\{p\equiv q\pmod2\}}-
     2\mathbf1_{\{2q-p\le N-1\}}-2\mathbf1_{\{2p-q\ge0\}} .
 \tag{4}
\]
The first entry in (4) counts the two endpoints of a triple, the other two count its adjacent positions with coefficients \(1,-2\). Entries for \(q<p\) are obtained by symmetry.

Separate the two parities into two components of \(L^2[0,1]\), or more precisely map each parity to the uniform step functions using its own number \(N_\epsilon\) of entries. If that component uses amplitude \(\sqrt{2N_\epsilon/N}\) and the direct-sum norm squared is half the sum of the component norms squared, this is isometric. In this embedding \(D_N\) extends as step multiplication and converges uniformly to \(D(x)=1/2+4\min(x,1-x)>0\). The off-diagonal part extends as a piecewise-constant integral kernel: in components \(\epsilon,\eta\) each cell uses the indicator expression in (4) times \(\sqrt{N_\epsilon N_\eta}/N\) when integrating against \(dy\) and summing over \(\eta\). These uniformly bounded kernels converge in Hilbert–Schmidt norm to a fixed compact operator \(K\); the indicators converge off the diagonal and the two lines of threshold equality, all null. Thus the form norms are uniformly bounded.

If the gap failed, choose normalized \(u_N\) orthogonal to affine functions with form going to zero and \(N\to\infty\). Bounded positivity gives \(\|B_N u_N\|\to0\). For the embedded pair \(U_N\) this says \(U_N=-D_N^{-1}K_NU_N+o(1)\), so a subsequence converges strongly to a unit vector \(U=(g_0,g_1)\) in the kernel of \(D+K\), still orthogonal to the common affine pairs. To identify the kernel, for continuous functions the Riemann sums in the defining form of \(B_N\) converge to
\[
  \frac14\sum_{\epsilon,\eta=0}^{1}
     \int_{\substack{x,h\ge0\\x+2h\le1}}
       |g_\epsilon(x+2h)-2g_{\epsilon+\eta\bmod2}(x+h)+g_\epsilon(x)|^2
       \,dx\,dh .
 \tag{5}
\]
The factor \(1/4\) is the density of each parity pair of \(x,k\). Each term extends boundedly to the indicated \(L^2\) norm by Fubini and linear change of variables, so (5) holds for all \(L^2\) pairs by density. For \(\eta=0\), zero form implies almost all interior second differences of each \(g_\epsilon\) vanish. Testing in distributions along a sequence of admissible \(h\downarrow0\) gives \(g_\epsilon''=0\), hence it is affine. The \(\eta=1\) terms force the two affine functions to coincide. This contradicts orthogonality. Finitely many small \(N\) are covered since the \(k=1\) term has exactly affine kernel (for \(N=2\) the quotient is zero). This proves (3).

## 4. A two-ended Hardy inequality for arbitrary supports

Suppose \(u_0=u_D=0\) on \([0,D]\cap\mathbb Z\). Put \(d(i)=\min(i,D-i)\) for interior sites. We claim
\[
           \sum_{i=1}^{D-1}\frac{L(d(i))}{d(i)^2}|u_i|^2
                              \lesssim \mathcal E_{[0,D]}(u).
 \tag{6}
\]
Boundedly many small \(D\) can be handled by (3) or by positivity of the \(k=1\) form on the subspace with both endpoints zero. For \(D\ge8\), choose \(J\ge1\) by \(2^J\le D/4<2^{J+1}\). From each end take bands \([2^j,2^{j+1}-1]\) in the coordinate \(t\) measured from that end, \(0\le j<J\), with the \(j=0\) band enlarged to \(\{0,1\}\). The common central band is \(I_J=[2^J,D-2^J]\) in either chart. Every band's length is comparable to \(2^j\), its local coordinates are \(O(2^j)\), and at its interior sites \(d(i)\asymp 2^j\), with absolute constants.

On each band use the best affine fit \(p_j(t)=a_j+b_jt\) in the local coordinate \(t\), where \(t=i\) or \(t=D-i\) for the two charts. The central affine function is the same in both charts. The initial fits have \(a_0^L=a_0^R=0\) since the bands have exactly the boundary point and its first neighbor. Define
\[
                 \lambda_j=L(2^j)/2^j,\qquad \gamma_j=L(2^j)2^j.
\]
Potter bounds and (3) control the weighted squared deviations \(u_i-p_j(i)\) by the sum of the regional forms on the bands. The weighted contribution of the fit is bounded by
\(C(\lambda_j|a_j|^2+\gamma_j|b_j|^2)\).

For two consecutive bands \(I_j,I_{j+1}\) in a chart, let \(p\) be the best affine fit on the union. Orthogonal projection gives \(\|(p_j-p)|_{I_j}\|_2\le\|(u-p)|_{I_j}\|_2\), and the same for \(j+1\). On either band, the squared norm of an affine function \(a+bt\) is comparable to \(2^j(|a|^2+2^{2j}|b|^2)\): the average of \(t\) is \(O(2^j)\) and its variance is comparable to \(2^{2j}\). Using (3) on the union now gives
\[
    \lambda_j|a_{j+1}-a_j|^2+\gamma_j|b_{j+1}-b_j|^2
                               \lesssim\mathcal E_{I_j\cup I_{j+1}}(u).
 \tag{7}
\]
The union is an interval of length comparable to \(2^j\), including the last union on either side. Summing these local forms, and those on individual bands, counts each triple a bounded number of times.

Potter with exponent \(1/2\) gives \(\lambda_j/\lambda_i\lesssim 2^{-(j-i)/2}\) for \(j\ge i\). Forward telescoping from \(a_0=0\) and the \(\ell^2\) convolution bound for \(2^{-h/4}\mathbf1_{h\ge0}\) give control of \(\sum_j\lambda_j|a_j|^2\) by (7). The two central intercepts are \(p_J(0),p_J(D)\) in the physical coordinate. Their difference is \(D b_J^L=-D b_J^R\), so
\(\gamma_J|b_J|^2\lesssim\lambda_J(|a_J^L|^2+|a_J^R|^2)\).
Finally \(\gamma_j/\gamma_i\lesssim2^{-(i-j)/2}\) for \(j\le i\) by the inverse Potter bound. Backward telescoping the slopes from the central slope and the same summable convolution bound yields control of \(\sum_j\gamma_j|b_j|^2\). This proves (6).

For any finitely supported \(u\) supported in \(S\subset\mathbb Z\), split \(S\) into maximal consecutive runs and apply (6) to each run with its two zero endpoints adjoined. Distinct augmented runs share at most one endpoint and so no triple of positive step is shared. Writing \(d_S(i)=\operatorname{dist}(i,\mathbb Z\setminus S)\), we obtain the uniform estimate
\[
       \sum_{i\in S}\frac{L(d_S(i))}{d_S(i)^2}|u_i|^2
          \lesssim \mathcal E_{\mathbb Z}(u)
          =\int_{\mathbb T}|\widehat u(t)|^2
                   \sum_{k\ge1}\frac{L(k)}{k^3}|1-e^{ikt}|^4\,\frac{dt}{2\pi}.
 \tag{8}
\]

## 5. The smooth quadratic model mixes

Replace \(L\) asymptotically by the smooth representative in §1. Choose \(f_1\) positive and smooth away from \(t=0\), equal near zero to \(p(t)L(1/|t|)\) with \(p(t)=2-2\cos t\), and zero at zero. The comparison symbol on the right in (8) is comparable to \(f_1\): for \(R=\lfloor1/|t|\rfloor\) split the sum at \(R\), use \(|1-e^{ikt}|\lesssim\min(|kt|,1)\) and Karamata for the upper bound \(O(R^{-2}L(R))\), and restrict to \(R/2\le k\le R\) for the matching lower bound. Away from zero both symbols are continuous positive (the comparison symbol has its \(k=1\) term). Thus (8) holds with \(Q_{f_1}(u,u)\) on the right.

The Fourier coefficients \(c_k\) of this model satisfy
\[
                             |c_k|=o(L(|k|)/|k|^3).
 \tag{9}
\]
Here is a cancellation proof, rather than a formal differentiation at the zero. Write \(N=|k|\ge2\), subtract \(L(N)p(t)\), whose \(k\)-th Fourier coefficient is zero, and denote the difference by \(H_N\). Split at scale \(1/N\) with a smooth cutoff \(\chi(Nt)\) supported at \(|Nt|\le2\) and equal to one for \(|Nt|\le1\). The inner absolute integral is \(o(N^{-3}L(N))\) by the substitution \(s=Nt\), slow variation and dominated convergence, with dominating factor \(s^2\max(|s|^\epsilon,|s|^{-\epsilon})\). In the outer piece integrate by parts four times on the circle. On the cutoff annulus, \(H_N^{(j)}(t)=o(L(N)N^{j-2})\) uniformly for \(0\le j\le3\), by uniform slow variation and the smooth representative's derivative bounds. Every term in the fourth derivative that hits the cutoff therefore has integral \(o(NL(N))\). For the term not hitting the cutoff, \(f_1^{(4)}(t)=o(|t|^{-2}L(1/|t|))\) near zero, by the product and chain rules. Its integral from \(1/N\) to a fixed small radius is \(o(NL(N))\) after substituting \(x=1/|t|\) and using Karamata. Away from zero the integral is bounded, while the fourth derivative of the subtracted trigonometric polynomial has integral \(O(L(N))\). This proves (9).

Let \(A_1(R)=\sum_{|k|\ge R}|c_k|\). By (9) and Potter, \(A_1(R)=o(L(R)R^{-2})\). For disjoint supports at distance at least \(n\) and \(i\in S\), the absolute Fourier-kernel sum from \(i\) to the other support is at most \(A_1(n+d_S(i)-1)\), since that support is at least \(n\) away from each site of the consecutive run containing \(i\). Let \(\epsilon_n=\sup_{R\ge n}R^2A_1(R)/L(R)\to0\). Potter with exponent one yields the row bound \(C\epsilon_n L(d_S(i))/d_S(i)^2\), and similarly for the transposed rows. Cauchy–Schwarz for the absolute kernel, then (8), yields \(r_{f_1}^\ast(n)\le C\epsilon_n\to0\).

## 6. Higher even orders and finitely many zeros

Multiplication of a mixing spectral weight by the squared modulus of a trigonometric polynomial preserves mixing: multiplication of the input Fourier polynomials by the fixed polynomial preserves the form equality and enlarges each time support by a fixed finite neighborhood. Thus for any positive even index \(2m\), a single-zero model \(F(t)=p(t)^{m-1}f_1(t)\) mixes and has asymptotic \(|t|^{2m}L(1/|t|)\). Translation of the symbol only modulates the input in time and preserves mixing. We can therefore choose for each zero in (1) a mixing model \(F_j\) positive off that zero and with the same asymptotic there.

To assemble general \(f\) choose smooth real cutoffs \(\chi_j\) with \(\sum_{j=0}^s\chi_j^2=1\), with \(\chi_j\) for \(j\ge1\) supported in a small arc about the \(j\)-th zero avoiding all the others and \(\chi_0\) supported away from all zeros. Such a system follows by normalizing any smooth subordinate nonnegative partition by the square root of its sum of squares. Set \(F_0=1\) and \(b_j=\chi_j\sqrt{f/F_j}\) (defined continuously where needed), so \(f=\sum |b_j|^2F_j\).

For a given \(j\), take an ordinary polynomial \(P_j(e^{it})\) with a sufficiently high-order zero at each of the other zeros (at all zeros if \(j=0\)) and no other roots. Then \(b_j/P_j\) is continuous by zero extension through the other zeros, because \(\chi_j\) vanishes in their neighborhoods. Also \(F_j|P_j|^2/f\) is bounded off the zero set: at \(t_j\) by the matching asymptotic and elsewhere by choosing a vanishing order with \(2\,\mathrm{ord}>\beta_\ell\), which dominates any slowly varying inverse. Approximate \(b_j/P_j\) uniformly by a trigonometric polynomial and multiply by \(P_j\). This provides a trigonometric polynomial \(q_j\) with
\[
                  F_j|b_j-q_j|^2\le\delta^2 f
 \tag{10}
\]
almost everywhere, for any prescribed \(\delta>0\). The weighted norms of multiplication by \(b_j\) and \(q_j\) acting on \(\widehat u\) are at most \(1\) and \(1+\delta\) times the \(f\)-norm; the difference is bounded by \(\delta\) by (10). Thus the cross form for \(f\) is a sum of the cross forms of \(q_j\widehat u,q_j\widehat v\) in the weights \(F_j\), with error at most \(C_s(\delta+\delta^2)\|u\|_f\|v\|_f\). For fixed \(\delta,q_j\), the main terms tend uniformly to zero as the original supports separate, by mixing of \(F_j\) and finite support enlargement. Let \(\delta\downarrow0\). This proves sufficiency and completes the classification.

## 7. Priority and limits

The exact original questions are Bradley's 2005 Questions 8 and 9 cited in §1. His own Theorems 6.4–6.5 treat strictly positive densities under the displayed correlation assumptions; the positive continuous case in our statement is that prior, not new. Ordinary past–future mixing is classically characterized by the Helson–Sarason theorem [Bradley §6.3, Theorem 6.2](https://arxiv.org/pdf/math/0511078#page=24), which does not by itself give uniformity over arbitrary interlacings. The necessity of an even order in the positive-index regular variation regime is also consistent with that older theorem. The principal new component is the interlaced sufficiency with arbitrary slowly varying factors, together with the spectral classification within (1). Targeted searches for interlaced Gaussian correlation with regular variation, spectral zeros, or even-order polynomial divisors, and the public solution indexes, found no statement covering this scope. This is a bounded search, not a claim that the full open questions are settled. The result is qualitative for a general \(f\); the separately derived jump-family rate is not asserted from the local asymptotics (1) alone.
