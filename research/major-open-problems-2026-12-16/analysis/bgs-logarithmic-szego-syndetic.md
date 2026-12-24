# Logarithmic Szegő asymptotics on syndetic sizes, and a progression counterexample

17 December 2026. Independent proof check passed; external review pending. This resolves the two **one-dimensional** questions [Böttcher–Grudsky–Schwartz (2008), Problems 1.1 and 3.5](https://www.ece.mcmaster.ca/~schwam10/publications/MSjrnl8.pdf), positively and negatively respectively. It does not address their multilevel/block questions.

Write \(T_n(a)=(a_{i-j})_{1\le i,j\le n}\) and \(D_n(a)=\det T_n(a)\) for \(a(z)=\sum_{j=-p}^{q}a_jz^j\), \(p,q\ge0\), \(a_{-p}a_q\ne0\). Order the \(p+q\) roots of \(P(z)=z^pa(z)/a_q\) by modulus, with multiplicity. Let
\[
 G=|a_q|\prod_{\text{\(q\) largest roots }\zeta}|\zeta|,
\]
where the product is \(1\) if \(q=0\). There exist \(s\in\mathbb Z_{\ge0}\), constants \(c,C>0\) and \(J\in\mathbb N\) such that for all large \(n\),
\[
 |D_n(a)|\le C G^n n^s,
 \qquad
 |D_{n+j}(a)|\ge cG^{n+j}(n+j)^s
       \text{ for some }0\le j<J.                         \tag{1}
\]
In particular \(\limsup |D_n(a)|^{1/n}=G\), including on the equal-modulus locus, with nonzero good sizes in bounded gaps.

For real-valued \(a\) on the circle, \(G=\exp\big(\int_{\mathbb T}\log|a|\big)\) by reciprocal-conjugate root symmetry and Jensen's formula (normalized Haar measure). If \(a\) changes sign, the logarithmic Szegő limit in Problem 1.1 thus holds along a bounded-gap subsequence, in fact with \(O_a((\log n)/n)\) error along it. Matrices on the selected subsequence are invertible, so the prescribed value of the test function at a zero eigenvalue is immaterial.

The stronger progression question 3.5 is false already for the real symmetric pentadiagonal symbol
\[
 a(z)=(z+z^{-1}-5/2)(z+z^{-1}-1).
 \tag{2}
\]
Its logarithmic integral is \(\log 2\), but
\[
     D_{3j}(a)=\frac89+\frac{(-1)^j}{9}\,2^{-3j},\qquad j\ge1.
 \tag{3}
\]
Thus all sizes on that progression are nonsingular while the normalized logarithms tend to \(0\).

## 1. A consecutive Hankel noncancellation lemma

Let \(c:\mathbb Z\to\mathbb C\) be a bi-infinite scalar sequence with no nonzero constant-coefficient recurrence of order less than \(d\). Put \(H_k(n)=\det[c_{n+i+j}]_{0\le i,j<k}\). For every \(1\le k\le d\), \(H_k(n)\) is not identically zero on the integers.

Suppose \(H_k\) is identically zero. If there is no lower strictly positive order with a nonzero minor, \(H_1\) is identically zero, i.e. \(c=0\), which contradicts the recurrence-order assumption (also covers \(k=1\)). Otherwise choose the largest \(r<k\) having one nonzero minor. Thus \(H_{r+1}\) vanishes everywhere. Choose \(n_0\) with \(H_r(n_0)\ne0\). The invertible block uniquely determines \(a_0,\ldots,a_{r-1}\) with
\[
    c_{s+r}=\sum_{j=0}^{r-1}a_j c_{s+j},
          \qquad s=n_0,\ldots,n_0+r-1 .
\]
The two neighboring vanishing determinants \(H_{r+1}(n_0-1)\) and \(H_{r+1}(n_0)\) extend the same column relation to the first extra row \(s=n_0-1\) and last extra row \(s=n_0+r\), respectively. This follows because the other \(r\) rows in their first \(r\) columns are exactly the invertible block. If \(a_0=0\), the relation at \(s=n_0-1,\ldots,n_0+r-2\) expresses the last column of that block in terms of its preceding columns, a contradiction. Hence \(a_0\ne0\). Column shifting now shows \(H_r(n_0+1)\ne0\) and \(H_r(n_0-1)\ne0\): the entering column has nonzero coefficient \(a_0\) on the dropped column in the forward shift, and \(1/a_0\) in the backward shift. The unique recurrences of the shifted blocks are identical to the original one because the extra rows already satisfy it. Iterating gives a globally valid recurrence of order \(r<d\), a contradiction. This elementary argument is a consecutive-minor form of the classical number-wall/finite-Hankel-rank mechanism.

## 2. Toeplitz determinants as finite-algebra moments

We may assume \(q\ge1\); if \(q=0\) the triangular determinant is \(a_0^n\). Let \(D=p+q\), and let \(h_\ell\) be the complete homogeneous symmetric function of the roots of \(P\), with \(h_0=1\). The two Jacobi–Trudi identities for the rectangle \((n^q)\), followed by a row reversal in the second, give
\[
 D_n(a)=(-1)^{qn}a_q^n\,s_{(n^q)}
       =(-1)^{qn+\binom q2}a_q^n
          \det[\,h_{n-q+1+i+j}\,]_{0\le i,j<q}.              \tag{4}
\]
Indeed \(a_{i-j}=a_q(-1)^{q-i+j}e_{q-i+j}\), and the dual Jacobi–Trudi size \(n\) determinant is exactly that of these elementary symmetric functions. Formula (4) holds in particular for \(n\ge q-1\), so there are no negative complete homogeneous indices in the Hankel matrix.

The quotient algebra \(A=\mathbb C[z,z^{-1}]/(P)\) is well-defined here because all roots are nonzero. Define
\[
 L(f)=\sum_{\zeta:P(\zeta)=0}\operatorname{Res}_{z=\zeta}
                      \frac{z^{D-1}f(z)}{P(z)} ,
\]
summing over distinct roots with their actual pole orders. It factors through \(A\). For \(\ell\ge0\), \(L(z^\ell)=h_\ell\): the coefficient of \(z^{-1}\) in \(z^{D-1+\ell}/P(z)\) at large \(z\) is \(h_\ell\), and there are no other finite poles. On the local algebra at a root \(\zeta\) of multiplicity \(m\), \(L\) has a nonzero coefficient on \((z-\zeta)^{m-1}\). Indeed it equals \(\zeta^{D-1}/(P(z)/(z-\zeta)^m)|_{z=\zeta}\ne0\). Thus the product pairing \(L(fg)\) is nondegenerate on every local block: if a nonzero \(f\) has lowest local power \(u\), test against \((z-\zeta)^{m-1-u}\). This observation keeps all root multiplicities, including repeated reciprocal roots, throughout the argument.

## 3. Dominant factor, strict noncancellation at modulus ties, bounded gaps

Let \(\rho>0\) be the modulus of the \(q\)-th largest root, and split \(P=P_>P_=P_<\) into its monic factors from the three respective modulus classes around \(\rho\). Put \(b=\deg P_>\), \(d=\deg P_=\), \(k=q-b\), so \(1\le k\le d\). The algebra splits by the Chinese remainder theorem; \(L'\) denotes \(L(z^{1-q}\,\cdot)\), still retaining nondegenerate product pairings on the blocks. In (4) the Hankel matrix is the Gram matrix on \(1,z,\dots,z^{q-1}\) for
\[
      \rho^n B_n(f,g),\qquad B_n(f,g)=L'\big((z/\rho)^n f g\big).
\]
Change the Gram basis to
\[
     1,z,\ldots,z^{b-1},\quad P_>(z),zP_>(z),\ldots,z^{k-1}P_>(z),
\]
omitting the first group when \(b=0\); the monic triangular change has determinant 1. The outside block pairing vanishes whenever either argument is in the second group. In the first block, the outside contribution \(A_n\) is nonsingular and
\[
   \det A_n=\det A_0\left(\prod_{|\zeta|>\rho}
                    (\zeta/\rho)^{m_\zeta}\right)^n .
 \tag{5}
\]
In fact the first group is a basis in \(\mathbb C[z,z^{-1}]/(P_>)\), and \(A_n\) is the fixed nondegenerate form composed with multiplication by \((z/\rho)^n\). Similarly its inverse norm is \(O(n^C\eta^n)\) for some \(\eta<1\), by the Jordan blocks of inverse multiplication. Equal-modulus blocks have entries \(O(n^C)\), and strictly smaller-modulus blocks have entries \(O(n^C\eta^n)\), increasing \(\eta<1\) if needed, again by the finite Jordan blocks.

The bottom-right equal-modulus contribution, of size \(k\), is
\[
      E_n=\big[L'_{=}\big((z/\rho)^n P_>(z)^2 z^{i+j}\big)\big]_{0\le i,j<k}.
\]
The full top-left block is \(A_n\) plus a polynomially bounded perturbation, hence invertible for large \(n\) with exponentially small inverse and determinant \(\det A_n(1+O(n^C\eta^n))\). The off-diagonal blocks are polynomially bounded because they have no outside contribution. Taking the Schur complement, and using that determinants are fixed-degree polynomials in the entries, yields
\[
   \det[ B_n(f_i,f_j) ] = \det A_n\big(\det E_n+O(n^C\eta^n)\big). \tag{6}
\]
This also holds for \(b=0\) by taking the empty determinant as 1 and just dropping the exponentially small inside-root contributions. It makes no division by \(E_n\), hence applies even at sizes where it vanishes.

On the equal-modulus block put \(c_v=L'_{=}(P_>^2 (z/\rho)^v)\), for all integer \(v\). The functional used here retains nondegenerate product pairing, since multiplication by \(P_>^2\) is invertible on this block. The sequence therefore has no recurrence of order less than \(d\): any such recurrence polynomial in \(z/\rho\) would pair to zero against every integer power of \(z/\rho\), which spans the quotient algebra, and so vanish in the quotient, impossible at degree less than \(d\). The determinant \(\det E_n\) is \(\rho^{k(k-1)}H_k(n)\) for this sequence, because \(z^i=\rho^i(z/\rho)^i\). Section 1 proves it does not vanish identically. Each entry of \(E_n\) is an exponential polynomial in \(n\) with unit-modulus phases, so after grouping equal phases its determinant has some nonzero coefficient polynomial. Let \(s\ge0\) be their largest degree. Then
\[
 n^{-s}\det E_n=\sum_{\ell=1}^J \beta_\ell \xi_\ell^n+O(n^{-1}),
 \qquad |\xi_\ell|=1,
\]
where the \(\xi_\ell\) are distinct and \(\beta_\ell\ne0\). The vector of the leading sum at \(n,n+1,\dots,n+J-1\) is the fixed invertible Vandermonde matrix \((\xi_\ell^j)\) applied to \((\beta_\ell\xi_\ell^n)\), whose norms have a fixed nonzero value. Thus the maximum of those leading values is bounded below in absolute value by a positive constant, uniformly in \(n\). Equations (4)–(6) now give (1), since the absolute base factor is \(|a_q|\,\rho^q\prod_{|\zeta|>\rho}|\zeta/\rho|^{m_\zeta}=G\).

For a real symbol \(p=q\) unless it is constant; \(a_j=\overline{a_{-j}}\) makes roots invariant under \(\zeta\mapsto1/\bar\zeta\) with multiplicity. Thus the product of the \(q\) largest moduli is exactly the product of the moduli exceeding one. Jensen for the finite product says \(\int_{\mathbb T}\log|a|=\log|a_q|+\sum_\zeta\log\max(1,|\zeta|)=\log G\), with integrable logarithmic singularities on the circle. Along the good sizes the matrix is nonsingular and \(\sum\log|\lambda_j(T_n(a))|=\log|D_n(a)|\); (1) proves the claimed Szegő subsequential formula.

In fact (6) gives an exact criterion for attaining this same base \(G\) along any fixed progression of sizes: the restriction of \(\det E_n\) to that progression must not be identically zero. If it is not zero, the same Vandermonde argument after grouping the aliased phases on the progression proves bounded gaps there. If zero identically, the remainder bound makes the exponential rate strictly smaller. This criterion only concerns retaining the full base \(G\), not a classification of all smaller rates.

## 4. Exact negative answer on multiples of three

For (2), let \(R=2,\ r=1/2,\ \omega=e^{i\pi/3},\ \bar\omega=1-\omega\). The four roots of \(P\) are distinct and are exactly these. Their product is 1 and the only modulus above one is \(R\), giving \(G=2\). For distinct roots the residues in (4) expand the order-two Hankel determinant, here giving
\[
 D_n(a)=-\sum_{\alpha<\beta}
     \frac{(\alpha-\beta)^2(\alpha\beta)^{n+2}}{P'(\alpha)P'(\beta)} .
 \tag{7}
\]
The notation \(\alpha<\beta\) is any fixed order to sum unordered pairs. The two modulus-one pairs \((R,r)\) and \((\omega,\bar\omega)\) have coefficients \(4/9\) each in (7) when written as coefficients of \((\alpha\beta)^n\). This follows from \(P'(R)=9/2,\ P'(r)=-9/8,\ P'(\omega)=-\tfrac32\omega(2\omega-1)\), and conjugation. The coefficients for \((R,\omega)\) and its conjugate are \(16/[9(2\omega-1)]\) and its conjugate, which are opposite purely imaginary values. Those for \((r,\omega)\) and its conjugate are \(\omega/[9(2\omega-1)]\) and its conjugate, whose sum is \(1/9\). For \(n=3j\), \(\omega^n=\bar\omega^n=(-1)^j\); thus the first two cancel and the last two contribute \(2^{-3j}(-1)^j/9\). This proves (3) and answers Problem 3.5 in the negative without reliance on zero determinants.

## Exact prior and scope

- [Böttcher–Grudsky–Schwartz, 2008, pp. 82 and 91](https://www.ece.mcmaster.ca/~schwam10/publications/MSjrnl8.pdf) state Problems 1.1 and 3.5 as used here. Their note added in proof resolves different Problems 1.2 and 2.4. Their multilevel progression Problem 4.3 has a different scaling and remains separate.
- The banded determinant/rectangular Schur identities are classical: see [Alexandersson, 2012](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i4p22) and the original Widom framework. Neither the determinant identity nor the recurrence-root list alone proves that tie classes retain the full exponential base. The Hankel rank mechanism in §1 is classical in spirit; see [Lunnon, *The Number-Wall Algorithm*](https://www.maths.tcd.ie/EMIS/journals/JIS/VOL4/LUNNON/numbwall10.pdf). Here it is applied to the equal-modulus factor after separating the full outside-root Gram block.
- [Deift–Its–Krasovsky, Ann. Math. 174 (2011), Theorem 1.13 and Remark 1.16](https://annals.math.princeton.edu/2011/174-2/p12) prove the general nondegenerate Fisher–Hartwig asymptotic sum, including the integer cases considered by Böttcher–Silbermann, and discuss phase cancellation (Example 1.19). We do not claim a new Fisher–Hartwig expansion. The task here is the universally nontrivial highest-modulus group for finite band symbols, its bounded-gap consequence, and an exact nonsingular progression loss for BGS 3.5. A strict modulus gap (the easier Schmidt–Spitzer regime for shifted symbols) already avoids this cancellation issue. Targeted searches found no matching answer to both stated BGS problems.