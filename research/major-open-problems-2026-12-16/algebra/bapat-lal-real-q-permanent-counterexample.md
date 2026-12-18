# A real positive-definite counterexample to Bapat–Lal monotonicity on \([-1,1]\)

**Theorem.** For some real symmetric positive-definite matrix \(A\), the inversion \(q\)-permanent
\[
 P_q(A)=\sum_{\sigma\in S_N}q^{\operatorname{inv}(\sigma)}\prod_i A_{i,\sigma(i)}
\]
has \(P'_1(A)<0\). Thus \(P_{q_1}(A)>P_{q_2}(A)\) at some \(0<q_1<q_2=1\). More precisely, the deterministic real Gram matrices below, of rank at most four and order \(144m\), have this strict derivative for every sufficiently large integer \(m\), and adding a sufficiently small positive multiple of the identity gives the positive-definite claim.

This refutes the **real-symmetric restriction** of [Bapat and Lal (1994), *Inequalities for the q-permanent*](https://doi.org/10.1016/0024-3795(94)90497-9) on its original interval \([-1,1]\). Their complex Hermitian case was previously disproved by [Kenta Kitamura's October 2026 complex rank-two example, with accompanying Lean proof](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/matrix-inequalities-and-norms/MI-18). We use Kitamura's ordered complex rows as input, but prove a realification theorem and certify a stronger coherent-point inequality about these rows. The real counterexamples at \(q>1\) of [da Fonseca–Goyal, arXiv:2611.14694](https://arxiv.org/abs/2611.14694) explicitly do not reach this interval. We make no assertion about minimum order or rank, nor any explicit sufficient order for the asymptotic family.

## 1. A sphere formula for the endpoint derivative

Take ordered vectors \(u_i\in\mathbb C^d\) with Gram matrix \(H\), and use the complex-bilinear form \(L_i(Z)=u_i^{\mathsf T}Z\) for evaluation (while the Gram product is Hermitian). Define the scalar and exterior-vector polynomials
\[
 p(Z)=\prod_i L_i(Z),\qquad
 F(Z)=\sum_{i<j}(u_i\wedge u_j)\prod_{r\ne i,j}L_r(Z).
\]
Use the Fischer pairing \(\langle f,g\rangle=\sum_{\alpha}\alpha! f_\alpha\overline{g_\alpha}\) and the usual exterior inner product. Then
\[
 2P'_1(H)=\binom N2\|p\|^2-\|F\|^2,\qquad
 \operatorname{per}H=\|p\|^2.                                    \tag{1}
\]
Here is the argument in all ranks, extending the binary identity in the [Kitamura certificate exposition, §§2–4](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-inequalities-and-norms/MI-18/solution.md). For fixed \(i<j\) and images \(k<l\), pair a permutation sending \(i\) to \(k\), \(j\) to \(l\) with the one exchanging those images. The difference of their summands gives the \(2\times2\) minor times the product over the other rows. Summing gives
\[
 \binom N2\operatorname{per}H-2P'_1(H)
  =\sum_{|I|=|J|=2}\det H[I,J]\operatorname{per}H[I^c,J^c].
\]
The determinant is the inner product of the two wedge vectors, with each pair in increasing order. The complementary permanent is the Fischer pairing of their products of linear forms: choosing a coordinate for each row and counting the bijections within every coordinate class supplies exactly the factor \(\alpha!\). This proves both identities in (1).

Let \(\sigma_d\) be uniform probability measure on the unit sphere in \(\mathbb C^d\), and \(d\nu_p=|p|^2d\sigma_d/\int|p|^2d\sigma_d\). For a homogeneous degree-\(k\) polynomial \(f\), its sphere norm squared is \((d-1)!\|f\|^2/(k+d-1)!\), by the torus orthogonality of monomials and the radial complex Gaussian integral. The vector version follows componentwise. Thus
\[
 \frac{\|F\|^2}{\binom N2\|p\|^2}
 = \frac{\int \|F(Z)/p(Z)\|^2\,d\nu_p(Z)}
     {\binom N2 (N+d-1)(N+d-2)} .                              \tag{2}
\]
The integrand matters only away from the zero set of \(p\), which has \(\nu_p\)-measure zero.

## 2. Real coherent copies of a complex binary input

Let \(v_i\in\mathbb C^2\), \(i=1,\ldots,n\), be nonzero ordered vectors. Use \(A_i(x)=v_i^{\mathsf T}x\), \(B_i(y)=\bar v_i^{\mathsf T}y\), and define
\[
 M=\max_{\|x\|=1}\left|\prod_i A_i(x)\right|,\quad
 S=\{x:\|x\|=1,\ |\prod_i A_i(x)|=M\},\quad
 G(x)=\sum_{i<j}\frac{v_i\wedge v_j}{A_i(x)A_j(x)} .
\]
Assume that the binary product has at least three distinct projective zeros and that
\[
             \min_{x\in S}\frac{2\|G(x)\|^2}{n^4}>1.              \tag{3}
\]
For each \(i\), put \(m\) consecutive rows into a real Gram matrix, in the source order of the packets:
\[
 u_{i,j}=\bigl(\Re(e^{\pi\mathrm i j/m}v_i),
               \Im(e^{\pi\mathrm i j/m}v_i)\bigr)\in\mathbb R^4,
 \qquad j=0,\ldots,m-1 .
\]
After complexifying, the unitary change of coordinates
\((r,s)\mapsto(r+\mathrm i s,r-\mathrm i s)/\sqrt2\)
preserves the Gram matrix. For \(Z=(x,y)\in\mathbb C^2\oplus\mathbb C^2\), the linear forms are therefore
\[
 L_{i,j}(Z)=2^{-1/2}e^{\pi\mathrm i j/m}(A_i(x)+\zeta_j B_i(y)),
 \qquad \zeta_j=e^{-2\pi\mathrm i j/m}.
\]
Ignoring a constant of nonzero modulus independent of \(Z\), their total product \(p_m\) is
\[
 \widetilde p_m(Z)=\prod_i \bigl(A_i(x)^m-(-B_i(y))^m\bigr).       \tag{4}
\]
We use \(\widetilde p_m\) to normalize sphere densities, and the actual \(p_m=\prod L_{i,j}\) in quotients with its wedge polynomial.

**Pure-mode concentration.** On \(\|x\|^2+\|y\|^2=1\) put \(Q(Z)=\prod_i\max(|A_i(x)|,|B_i(y)|)\). The classical one-variable circle mean
\(\int\log|a+e^{\mathrm i\theta}b|\,d\theta/(2\pi)=\log\max(|a|,|b|)\)
gives
\[
 \log Q(Z)
  =\int\log\left|\prod_i A_i(x+e^{\mathrm i\theta}\bar y)\right|
                                      \frac{d\theta}{2\pi}
  \le \log M+n\int\log\|x+e^{\mathrm i\theta}\bar y\|
                                      \frac{d\theta}{2\pi}
  \le\log M.                                                    \tag{5}
\]
The degenerate zero case of \(Q\) already satisfies the desired strict inequality. The last inequality follows by Jensen because the squared norm has mean one. If \(x,y\ne0\) and equality holds, Jensen forces \(x\perp\bar y\) in the Hermitian metric, and the first inequality forces the modulus of the polynomial along \(x+e^{\mathrm i\theta}\bar y\) to be the constant \(M>0\) on the circle. A one-variable polynomial of constant nonzero modulus on the unit circle is a monomial: otherwise the largest positive Fourier difference of occupied exponents in its modulus squared has its unique nonzero contribution from the largest and smallest occupied exponents. Since \(x,\bar y\) are a basis, homogeneity then makes the binary product a monomial in this basis, with at most two projective zeros. This contradicts the assumption. Thus \(Q=M\) occurs precisely at the two pure compact sets \((S,0)\) and \((0,\bar S)\).

The sphere measures \(\nu_{p_m}\) concentrate on every open neighborhood of the union of those sets. Indeed (4) bounds \(|\widetilde p_m|\) by \(2^n Q^m\), yielding an exponential gap on the compact complement. On a sufficiently small open sphere neighborhood of a pure maximizer, every \(|B_i/A_i|\) is at most a fixed \(\gamma<1\), and \(\prod_i |A_i|\) is arbitrarily close to \(M\) from below; (4) there gives
\(|\widetilde p_m|\ge(1-\gamma^m)^n(\prod_i|A_i|)^m\).
Integration over this fixed positive-measure neighborhood bounds the normalization below with strictly smaller exponential loss. This proves the concentration.

**Wedge retention.** Near \((S,0)\), project \(\bigwedge^2\mathbb C^4\) to the wedge of the first \(\mathbb C^2\) summand. In \(F_m/p_m\) each row contributes \(u_{i,j}/L_{i,j}(Z)\); its first component is \(v_i/(A_i+\zeta_j B_i)\). Within a packet this projected vector is always proportional to \(v_i\), so its projected pair wedge is zero. Between two distinct packets, all pairs contribute with the source order. The average
\[
 \frac1m\sum_{j=0}^{m-1}\frac{1}{A_i+\zeta_j B_i}
   =\frac{1}{A_i(1-(-B_i/A_i)^m)}
\]
tends to \(1/A_i\) uniformly on a small fixed neighborhood where all \(|A_i|\) are bounded below and all \(|B_i/A_i|\le\gamma<1\). Thus \(m^{-2}\) times this projection of \(F_m/p_m\) converges uniformly to \(G(x)\). The conjugate argument on a neighborhood of \((0,\bar S)\), projecting to the wedge of the second summand, gives \(\bar G(\bar y)\). Using the two neighborhoods, continuity, concentration, and the fact that projection cannot increase the norm, (2) with \(N=nm,d=4\) yields
\[
 \liminf_{m\to\infty}\frac{\|F_m\|^2}{\binom{nm}{2}\|p_m\|^2}
       \ \ge\ \frac{2}{n^4}\min_{x\in S}\|G(x)\|^2 .               \tag{6}
\]
For example, fix any value smaller than the minimum of \(\|G\|\) and shrink the two neighborhoods so it bounds both limiting projected norms below there; then take \(m\to\infty\) followed by that value tending up to the minimum. By (3) and (1) the real Gram matrices consequently have \(P'_1<0\) for all sufficiently large \(m\).

## 3. Exact check for Kitamura's 144 input rows

Take the rows \(v_i=(a_i,u_i+\mathrm i v_i^{\rm im})\) from [Kitamura's supplied certificate](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-inequalities-and-norms/MI-18/certificate.json), in the prescribed order. The [companion standalone exact verifier](bapat-lal-real-q-permanent-coherent-verifier.md) stores these rows, with their upstream attribution, and tests the two following assertions. It uses integer arithmetic only; numerical estimates are not needed. Projective representatives use the chart \(x=(1,z)/\sqrt{1+|z|^2}\), allowing an irrelevant unimodular scalar.

1. Every complex maximizer is in the chart rectangle
\[
 U=[7/8,33/32]+\mathrm i[1/8,9/32].
\]
2. Throughout \(U\), writing \(G=G_{12}\,e_1\wedge e_2\), one has
\[
         \frac{-4\Re G_{12}-\Im G_{12}}{144^2}>\frac{73}{25}.
\tag{7}
\]
Since \((73/25)^2>17/2\), Cauchy–Schwarz in the two real coordinates gives (3). The first three rows have pairwise determinants with real parts \(-840,1356,515\), respectively, so the product has at least three distinct projective zeros as needed. To verify (7) we use the exact identity
\[
 G_{12}=(1+|z|^2)\sum_{i=0}^{143}(2i-143)\,\frac{b_i}{a_i+b_i z},
 \qquad b_i=u_i+\mathrm i v_i^{\rm im}.
\]
It follows by replacing each pair quotient by
\(b_j/(a_j+b_jz)-b_i/(a_i+b_iz)\); the coefficient \(2i-143\) keeps the ordering from Kitamura.

For the global check use the direct chart over \([-2,2]^2\) and the inverse chart over \([-1/2,1/2]^2\); together they cover the projective line. A comparison sample is \(z_*=(62325+13380\mathrm i)/65536\), inside \(U\). Every leaf outside \(U\) has a certified upper bound on the product squared below the value at \(z_*\). In the direct chart 1,009 boxes are visited (10 accepted inside \(U\), 745 eliminated by the rational AM–GM bound and 2 by the corner bound); the inverse chart takes 181 boxes (134 AM–GM and 2 corner leaves). The projection bound (7) takes 3,610 certified direct leaves. Details and exact replay are in the companion.

Finally adding \(\varepsilon I\) to a sufficiently large real Gram matrix preserves the strictly negative derivative by continuity of a polynomial in the entries, and gives positive definiteness. A sufficiently small left interval from \(q=1\) then gives strict decrease. The non-diagonal condition automatically holds since the derivative on a diagonal matrix is zero.

**Priority.** Kitamura's rank-two complex discovery and endpoint identity are explicitly credited; the new steps are the phase-packet pure-mode transfer and the exact global coherent inequality for the existing rows. The 2026 da Fonseca–Goyal abstract and §1 expressly distinguish their \(q>1\) counterexamples from the real \([-1,1]\) restriction. Targeted primary searches through 18 December 2026 found no earlier resolution of that real restriction.
