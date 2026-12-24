# Every symmetric \(L^p\) bounded-invertibility band for continuous periodic dilates

Use the sine normalization and the operators \(A_c e_m=f(m\,\cdot)\) of the [exact divisibility transference companion](boulton-dilation-operators-isometric-divisibility-transference.md). Put \(q(p)=\min\{p,p/(p-1)\}\in(1,2]\).

**Theorem.** Fix \(1\le s\le2\). For every \(\delta>0\) there is a real continuous function \(f\), odd, 2-periodic, and even about \(1/2\), with \(\|f-e_1\|_\infty<\delta\), such that:
* for the closed band \(q(p)\ge s\), \(A_c\) is bounded and boundedly invertible at exactly those \(1<p<\infty\); outside the band it is not bounded;
* separately, if \(s<2\), the same statement holds with the open band \(q(p)>s\).

In particular one such \(f\) has the bounded invertibility property on \(L^2\) and no bounded extension on any other \(L^p\). These exhaust the nonempty possibilities for the set on which \(A_c\) is bounded: the exact transference theorem implies dual symmetry and interpolation toward \(2\). They realize all of those possibilities with bounded invertibility everywhere in the boundedness band. No assertion is made about conditional nonequivalent Schauder bases. The function meets the literal [2015 Boulton sheet](https://nsa.fjfi.cvut.cz/problems/04_AIM_2015/2015-03/2015-03_AIM_Boulton_1.pdf#page=1) regularity and symmetry, so the exponent in its spectral problem cannot be eliminated by continuity or midpoint symmetry.

## 1. Blocks small in two different norms

Let \(p_1,\ldots,p_d\) be distinct odd primes, \(K\ge2\), \(\mathcal B=\{\prod_i p_i^{a_i}:1\le a_i\le K\}\), \(N=K^d\), and \(D=(\prod_i p_i)^K\). There are signs \(\varepsilon_n\in\{-1,1\}\) on \(\mathcal B\) with
\[
 \left\|\sum_{n\in\mathcal B}\varepsilon_n e_n\right\|_\infty\le C\sqrt N\,G,
 \qquad
 \left\|\sum_a\varepsilon_{\prod p_i^{a_i}}\prod_i z_i^{a_i}\right\|_{L^\infty(\mathbb T^d)}
     \le C\sqrt N\,L,
 \tag{1}
\]
where \(G=[1+\log(DN)]^{1/2}\), \(L=[1+d\log(C_0dKN)]^{1/2}\), and \(C,C_0\) are absolute.

Indeed take independent uniform signs. At each fixed input, the complex sum with unit-modulus summands has tail at most \(4e^{-t^2/(4N)}\) in absolute value, by Hoeffding applied to the real and imaginary parts. The complex additive polynomial \(\sum_n\varepsilon_n e^{\pi inx}\) has derivative bounded in absolute value by \(\pi DN\), so a mesh of at most \(C_0DN\) points estimates its supremum to within one. Its imaginary part, times \(\sqrt2\), gives the sine polynomial. For the multiplicative polynomial in the second bound, in every angular coordinate the derivative is at most \(KN\). A product mesh of cardinality at most \((C_0dKN)^d\) estimates its supremum to within one. The union bound, with suitably large absolute constants, makes both failures together have probability less than one. This proves (1) for a single real sign choice.

Let \(T_{\mathcal B}\) denote group convolution on \(\ell^q(\mathbb Q_{>0})\) by this finite signed coefficient block. Its \(\ell^1\) norm is \(N\), and its \(\ell^2\) norm is the second norm in (1), by Fourier transform on the free abelian multiplicative group (only the \(d\) listed primes occur). Interpolation and the test on a point mass show that for \(1\le q\le 2\),
\[
 N^{1/q}\le\|T_{\mathcal B}\|_{\ell^q\to\ell^q}
       \le C N^{1/q}L .
 \tag{2}
\]
For other exponents use the dual norm equality. The upper bound in (2) only uses \(L\ge1\) and its interpolation exponent \(2-2/q\le1\).

For the following constructions take pairwise disjoint sets of odd primes between stages. Then the blocks \(\mathcal B_j\) are pairwise disjoint, none contains 1, and every index is odd. Use their signs from (1) and positive scalar amplitudes \(\alpha_j\), and put
\[
 f=e_1+\sum_{j\ge1}\alpha_j\sum_{n\in\mathcal B_j}\varepsilon_{j,n}e_n .
 \tag{3}
\]
The bounds below give uniform convergence with arbitrarily small uniform perturbation. Each sine summand is real and odd, and every odd-frequency sine is even about \(1/2\). Thus (3) has all required properties and the stated disjoint coefficient blocks.

## 2. Closed endpoints, including the singleton \(p=2\)

The full band \(s=1\) is realized by \(e_1\). Assume \(1<s\le2\), take \(1<r_j<s\) increasing to \(s\), and at stage \(j\) choose an integer \(d_j\) large enough that \(1/2+1/(2d_j)<1/r_j\). With these primes fixed, choose \(K_j\) large and set
\[
 \alpha_j=\frac{\eta 2^{-j}}{N_j^{1/s}L_j+\sqrt{N_j}G_j},
 \tag{4}
\]
where \(\eta>0\) is as small as desired. For each fixed stage, as \(K_j\to\infty\), we have \(L_j=O_j(\sqrt{\log K_j})\), \(G_j=O_j(\sqrt{K_j})\), and \(N_j=K_j^{d_j}\). Both terms in the denominator grow more slowly than \(N_j^{1/r_j}\), by \(r_j<s\) and the choice of \(d_j\). We can therefore require \(\alpha_jN_j^{1/r_j}\ge j\). This works even when \(s=2\), by allowing the dimension of a block to increase.

Formulae (1) and (4) give summable uniform perturbations with total at most \(C\eta\). Formula (2) bounds the sum of the \(\ell^q\) convolution norms of the added blocks by \(C\eta\) for every \(s\le q\le2\). Take \(C\eta<\min(\delta,1)\); operator norm convergence and the Neumann series give bounded invertibility throughout the closed band. For any \(q<s\), eventually \(q\le r_j\), so the \(\ell^q\) norm of the \(j\)-th coefficient block is \(\alpha_jN_j^{1/q}\ge j\). Thus the full coefficient sequence is not in \(\ell^q\) and its convolution cannot be bounded (test on the point mass at 1). The exact norm identity and dual symmetry show failure in both directions outside the band.

## 3. Open endpoints

Fix \(1\le s<2\) and choose a fixed integer \(d\) with \(1/2+1/(2d)<1/s\). Choose \(r_j\in(s,2]\) decreasing to \(s\). At stage \(j\) use \(d\) new odd primes and choose \(K_j\) large enough that with \(\alpha_j=N_j^{-1/s}\) both
\[
 C\alpha_j\sqrt{N_j}G_j<\eta\,2^{-j},\qquad
 C\alpha_jN_j^{1/r_j}L_j<\eta\,2^{-j}
 \tag{5}
\]
hold. They can be imposed at every stage because the two powers of \(N_j\) in the numerators are below \(1/s\), and the remaining logarithms are harmless. The first inequality gives the uniformly convergent perturbation of size less than \(\eta\). The second ensures absolute convergence of the finite convolution blocks in each \(\ell^q\) convolution norm for fixed \(q>s\), by (2) and \(r_j\le q\) eventually. On the other hand, the disjoint blocks each have \(\ell^s\) norm exactly one, so the full coefficient sequence is not in any \(\ell^q\) for \(q\le s\). At \(s=1\) this latter assertion is only about the sequence endpoint, not an extra spectral claim at \(p=1\).

To prove invertibility at every included exponent, do not assume a uniform bound on the full perturbation as \(q\downarrow s\). Fix one \(q>s\) with \(q\le2\), and let \(\mathcal A_q\) be the unital norm-closed commutative algebra on \(\ell^q(\mathbb N)\) generated by the integer Dirichlet shifts. The added blocks converge in this algebra. Every character \(\chi\) on \(\mathcal A_q\) has \(|\chi(T_p)|\le1\) at every prime generator because \(\|T_p\|=1\). On each block its value is therefore a point evaluation of the multiplicative polynomial inside the closed polydisk, bounded by its torus maximum. Inequalities (1) and (5), using \(r_j\le2\), give
\[
 \big|\chi(T_c)-1\big|
 \le\sum_j C\alpha_j\sqrt{N_j}\,L_j
 \le\eta .
\]
Choose \(\eta<\min(\delta,1)\). Then no character vanishes on \(T_c\), so the unital commutative Banach algebra inversion criterion gives its inverse in \(\mathcal A_q\). The same reasoning works at the dual exponent, or use the exact dual-exponent theorem for the inverse. The divisibility transference theorem identifies this with bounded invertibility of \(A_c\) on the corresponding \(L^p\) spaces. This finishes the full band realization.

A targeted search for \(p\)-dependent periodic dilation spectra and continuous generators with prescribed boundedness intervals did not identify an exact antecedent. The \(p=2\) multiplier condition of [Hedenmalm–Lindqvist–Seip](https://arxiv.org/abs/math/9512211) and the polynomial cases of [Mityagin](https://arxiv.org/abs/1612.06791) are prior; the upper and lower bands above concern a uniformly convergent infinite series of such polynomial blocks.