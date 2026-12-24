# Crouzeix’s zero-count question: singular inner factors are sometimes necessary

## 1. Statement and exact scope

For a complex matrix \(B\) with \(\sigma(B)\subset\mathbb D\), let
\[
 M_k(B)=\sup\{\|f(B)\|:\ f\in H^\infty(\mathbb D),\ \|f\|_\infty\le1,\
                        f\text{ has at most }k\text{ zeros in }\mathbb D\}.
\]
Zeros are counted with multiplicity, as in the proposed comparison with \(k\)-factor Blaschke products. The last question of §2 in Michel Crouzeix’s [*Open problems on numerical range and functional calculus*, October 2006, pp. 3–4](https://perso.univ-rennes1.fr/michel.crouzeix/publis/NopPb.pdf#page=4) asks whether this supremum, for \(k\ge1\), is always attained by a Blaschke product with at most \(k\) factors. The setup on the preceding page requires the eigenvalues of \(B\) to be inside the disk. Our counterexamples even have the entire numerical range compactly inside the disk. The negative example also works if the input zeros are counted without multiplicity, since its witness has no zeros at all.

**Theorem.** For every fixed \(k\ge1\), the answer is no. There are explicit nilpotent matrices \(B_m\) with \(W(B_m)\subset\mathbb D\) for which, as \(m\to\infty\),
\[
 \sup_{\deg b\le k,\ b\ {\rm finite\ Blaschke}}\|b(B_m)\|\longrightarrow \sqrt2,
 \qquad
 \liminf_m M_k(B_m)\ \ge\frac{2+\sqrt5}{e}\ >\sqrt2. \tag{1}
\]
More generally, for every \(B\) and integer \(k\ge0\) the supremum is attained. If \(d\) is the degree of the minimal polynomial of \(B\), **every** extremizer has the form
\[
 f(z)=\eta\, b(z)\exp\!\left(-\sum_{r=1}^s a_r
                          \frac{\xi_r+z}{\xi_r-z}\right),\qquad
 |\eta|=1,\quad a_r>0,\quad |\xi_r|=1,\quad
 j=\deg b\le k,\quad j+s\le d-1, \tag{2}
\]
with distinct \(\xi_r\). The empty product and empty sum are allowed. In particular there is no nonconstant outer factor in any extremizer. Formula (2) is not an assertion that the permitted weight/position parameters are uniquely determined.

**Priority/scope.** Unrestricted Schur extremization already has finite Blaschke maximizers; see Crouzeix’s preceding discussion and [Bickel–Gorkin–Greenbaum–Ransford–Schwenninger–Wegert, arXiv:2006.04901, §3](https://arxiv.org/pdf/2006.04901). The weighted shift in §2 below is the standard disk-numerical-range example, also used in their Theorem 3.9. The zero-free witness is the classical Krzyż test function. The atomic-singular structure and the positive-real-part variation for the zero-free scalar coefficient problem are due to [Hummel–Scheinberg–Zalcman (1977)](https://doi.org/10.1007/BF02813302), as reviewed in [Martín–Sawyer–Uriarte-Tuero–Vukotić (2015), §2 and Lemma 3](https://arxiv.org/pdf/1311.7668#page=9); their discussion also credits earlier related extremal methods. The deltas here are the explicit strict matrix gap answering the zero-count question and the **joint** zero-plus-atom bound for constrained matrix extremizers with arbitrary spectral jets. This does not resolve the general Crouzeix numerical-range constant or the Krzyż coefficient conjecture.

## 2. A uniform gap inside the numerical-range disk

Use the orthonormal basis \(e_0,\ldots,e_m\), \(m\ge2\). Let \(J e_i=e_{i+1}\) for \(i<m\) and \(Je_m=0\); set
\[
 D=\operatorname{diag}(\sqrt2,1,\ldots,1,1/\sqrt2),\qquad
 C=D^{-1}JD,\qquad \rho_m=e^{-1/m^2},\qquad B_m=\rho_m C.
\]
The first and last weights of \(C\) are \(\sqrt2\), the others are one, and \(C^m=2e_me_0^*\). The Hermitian matrix \(C+C^*\) has positive eigenvector \((1/\sqrt2,1,\ldots,1,1/\sqrt2)\) with eigenvalue 2, so by Perron–Frobenius 2 is its largest eigenvalue. Diagonal unitary conjugation shows that the support value of \(W(C)\) in every direction is one. Hence \(W(C)=\overline{\mathbb D}\), and \(W(B_m)=\rho_m\overline{\mathbb D}\).

For a degree-\(j\) finite Blaschke product \(b\), the total boundary variation of \(t\mapsto b(e^{it})\) is \(2\pi j\): its argument derivative is the sum of the nonnegative Poisson kernels of its zeros, counted with multiplicity. Integrating by parts gives \(|[z^m]b|\le j/m\). Put \(Q=b(\rho_m J)\); this is a contraction, by compressing the Hardy-space multiplier with symbol \(b(\rho_m z)\) to the first \(m+1\) monomials. Then \(b(B_m)=D^{-1}QD\). Write \(P_i=e_i e_i^*\) and \(w=Q^*e_m\). We have
\[
 D^{-2}=I-P_0/2+P_m,\qquad \|w\|\le1,\qquad
 |\langle w,e_0\rangle|=\rho_m^m|[z^m]b|\le k/m.
\]
Removing the \(e_0\) component gives
\(ww^*\le I-P_0+(2k/m+(k/m)^2)I\), since the remaining vector has norm at most one in \(e_0^\perp\). Therefore
\[
 Q^*D^{-2}Q\le I+ww^*\le 2D^{-2}+(2k/m+(k/m)^2)I ,
\]
and conjugating by \(D\) yields the uniform bound
\(\|b(B_m)\|^2\le2+4k/m+2(k/m)^2\). Its limit is sharp for \(k\ge1\), since \(b(z)=z\) has norm \(\rho_m\sqrt2\) at \(B_m\).

On the other hand, the zero-free Schur function
\[
 f_m(z)=\exp\!\left(-\frac{1+z^m}{1-z^m}\right)
\]
has \(f_m(B_m)=e^{-1}(I-4\rho_m^m e_me_0^*)\). On the two-dimensional corner plane the latter shear has norm \(e^{-1}(\sqrt{1+4\rho_m^{2m}}+2\rho_m^m)\), and on its complement it has norm \(e^{-1}\). The limit is \((\sqrt5+2)/e\), which is larger than \(\sqrt2\) (for instance \(e<11/4\) and \(11\sqrt2/4<4<2+\sqrt5\)). This proves (1), with a strict finite-dimensional gap for all sufficiently large \(m\) at each fixed \(k\).

## 3. Existence and finite support of the singular measure

The holomorphic functional calculus depends only on the jets at the eigenvalues through their largest Jordan block sizes. A maximizing sequence therefore has a locally uniform Montel subsequence that attains the supremum. A limit identically zero is impossible since the value is at least one, and the nonzero limit has at most \(k\) zeros by Hurwitz. Let \(f\) be any maximizer, \(M=\|f(B)\|\ge1\), and fix unit vectors \(u,v\) with
\[
 L(h)=\langle h(B)u,v\rangle,\qquad L(f)=M>0
\]
using the inner product linear in its first variable. Then \(f\) maximizes the real part of \(L\) on the same feasible class.

Let \(p_f\) be the monic polynomial with the \(j\le k\) zeros of \(f\), repeated with multiplicity. For a polynomial \(A\) of degree at most \(j\) write \(A^{*j}(z)=z^j\overline{A(1/\bar z)}\), a polynomial of grade \(j\). Removing the finite Blaschke factor \(b=p_f/p_f^{*j}\) gives a zero-free Schur function: on circles tending to the unit boundary the finite Blaschke factor has modulus tending to one uniformly, and the maximum principle gives the bound on the quotient. Choose its logarithm and apply the Herglotz formula,
\[
 f=b\,e^{-g},\qquad
 g(z)=i\theta+\int_{\partial\mathbb D}K_\xi(z)\,d\mu(\xi),\qquad
 K_\xi(z)=\frac{\xi+z}{\xi-z},
\]
with a finite positive measure \(\mu\). The constant unimodular factor is thus included in \(e^{-i\theta}\).

For each \(|\xi|=1\), multiplication by \(e^{-tK_\xi}\), \(t\ge0\), stays feasible. Its right derivative at \(t=0\) yields \(\operatorname{Re}R(\xi)\ge0\), where \(R(\xi)=L(fK_\xi)\). Changing the measure to \((1+t)\mu\) for both signs of small \(t\) gives
\[
 \int\operatorname{Re}R(\xi)\,d\mu(\xi)=0. \tag{3}
\]
Differentiation and integration commute here in the finitely many jets, which are uniformly bounded for \(\xi\) on the circle. Also \(\int \operatorname{Re} R\,dm=M>0\) for normalized arc measure \(m\), by the circle mean of \(K_\xi(z)\).

We next bound the rational degree controlling (3). For every eigenvalue \(\alpha\) let \(e_\alpha\) be its exponent in the minimal polynomial of \(B\), and for every zero let \(m_\alpha\) be its multiplicity in \(f\); extend both families by zero where appropriate. Define
\[
 r=\sum_\alpha\min(e_\alpha,m_\alpha),\qquad
 p_{\rm eff}(\xi)=\prod_{\alpha\in\sigma(B)}
                    (\xi-\alpha)^{(e_\alpha-m_\alpha)_+},\qquad
 d'=d-r.
\]
There is an effective eigenvalue (\(d'\ge1\)), or else \(f(B)=0\). A disk automorphism sends one such eigenvalue to zero: replace \(B\) by \(\varphi(B)\) and \(f\) by \(f\circ\varphi^{-1}\). This preserves feasible functions bijectively, the matrix value and norming vectors, all zero and jet multiplicities, and the minimal-polynomial degree. At the end a finite atomic singular factor transports back to one with the same atom count, since a disk automorphism takes the real part of the boundary Herglotz kernel to a positive constant times the kernel at the pulled-back boundary point; the holomorphic kernels then differ by a purely imaginary constant after rescaling. Finite Blaschke degrees also transport back unchanged. We use the same notation in this normalized coordinate, so \(0\) is an effective eigenvalue.

In the variable \(\xi\) off the spectrum,
\[
 J_f(\xi)=L\!\left(\frac{f(z)}{\xi-z}\right),\qquad
 R(\xi)=2\xi J_f(\xi)-M .
\]
The pole of \(J_f\) at \(\alpha\) has order at most \((e_\alpha-m_\alpha)_+\): in the largest jet only a term of order \(m_\alpha\) or higher of \(f\) can multiply the Taylor expansion of the resolvent. Thus canceling \(\xi\) at the effective zero shows \(R=A/P\) with \(P=p_{\rm eff}/\xi\), \(D_0=\deg P=d'-1\) and \(\deg A\le D_0\) (at infinity \(R\to M\)). Define
\[
 R^\#(\xi)=\overline{R(1/\bar\xi)},\quad
 H=R+R^\#,\quad
 N=A P^{*D_0}+A^{*D_0}P,\qquad
 H=\frac{N}{P P^{*D_0}}. \tag{4}
\]
On the circle \(H=2\operatorname{Re}R\) and \(\xi^{-D_0}N(\xi)=|P(\xi)|^2H(\xi)\) is real and nonnegative. The polynomial \(N\) is not identically zero because \(\operatorname{Re} R\) has positive mean. Its degree is at most \(2D_0\) and its grade-\(2D_0\) reflection equals itself. Each distinct circle zero has even multiplicity, at least two, by local real analyticity and nonnegativity of the last display. By (3) the positive Herglotz measure is supported on this finite circle zero set. In particular it is purely atomic, with \(s\le D_0\).

## 4. Counting zeros and atoms together

The bound on \(s\) alone does not yet count zeros of \(f\) away from the spectrum. Vary the monic zero polynomial by
\(p_f\mapsto p_f+\epsilon c Q_0\), with \(Q_0\) of degree \(<j\), \(c\in\mathbb C\) and \(\epsilon\) real near zero. All roots stay in the disk even when some coalesce at \(\epsilon=0\), by openness of this condition on the polynomial coefficients. Keeping \(g\) fixed, use the perturbed finite Blaschke factor. Both signs of \(\epsilon\) are feasible. The derivative of the real part of \(L\) at zero is therefore
\[
 \operatorname{Re}L\!\left(f\left[c\,\frac{Q_0}{p_f}
           -\bar c\,\frac{Q_0^{*j}}{p_f^{*j}}\right]\right)=0 .
\]
The apparent interior poles in the expression cancel against the displayed factor \(f\). For a zero \(\alpha\) of multiplicity \(m_\alpha\), taking \(Q_0=p_f/(z-\alpha)^h\) for \(1\le h\le m_\alpha\) and varying \(c\) gives
\[
 L\!\left(\frac{f(z)}{(z-\alpha)^h}\right)
    =\overline{L\!\left(\frac{f(z)z^h}{(1-\bar\alpha z)^h}\right)}. \tag{5}
\]
Indeed the grade-\(j\) reflected quotient is \(z^h/(1-\bar\alpha z)^h\).

We claim that each \(\alpha\) with \(l_\alpha=(m_\alpha-e_\alpha)_+>0\) is a zero of \(H\) of multiplicity at least \(l_\alpha\). Such \(\alpha\) is nonzero by the effective-eigenvalue normalization, and \(J_f\) is analytic there. For \(h\le l_\alpha\) the quotient \(f(z)/(z-\alpha)^h\) still vanishes to order at least \(e_\alpha\) at \(\alpha\). Hence its jets on the \(\alpha\) block make no contribution to \(L\), exactly like the analytically continued derivatives of \(J_f\) on that block. On other blocks one can directly differentiate the resolvent. Therefore
\[
 \frac{J_f^{(h-1)}(\alpha)}{(h-1)!}
   =-L\!\left(\frac{f(z)}{(z-\alpha)^h}\right)
 \qquad (1\le h\le l_\alpha).
\]
Since \(M\) is real, the reflected formula for \(R\) gives
\[
 \frac{H(\xi)}{2\xi}
    =J_f(\xi)+\overline{L\!\left(\frac{f(z)z}{1-\bar\xi z}\right)}
\]
near this nonzero \(\alpha\). The \((h-1)\)-st derivative of the second term, divided by \((h-1)!\), is the right side of (5). The claim follows.

The denominator in (4) is nonzero at these excess-zero points: \(P\) has no root there, and \(P^{*D_0}\) has no root in the disk. Each such \(\alpha\) consequently contributes at least \(l_\alpha\) to the zero multiplicity of \(N\), and reflection gives the same multiplicity at the distinct exterior point \(1/\bar\alpha\). These points are disjoint from the circle zeros supporting \(\mu\). The degree bound and the even circle multiplicities give
\[
 2s+2\sum_\alpha l_\alpha\le2D_0,\qquad
 \sum_\alpha l_\alpha=j-r,\qquad D_0=d-r-1 .
\]
Thus \(s+j\le d-1\). This proves the asserted structure in the normalized coordinate and, by the automorphism observation, in the original coordinate as well.
