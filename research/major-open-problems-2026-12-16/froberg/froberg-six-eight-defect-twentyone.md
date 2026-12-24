# Eight equal forms in six variables: deleting the 21-dimensional first power defect
Research draft, December 17, 2026. **Theorem:** for all sufficiently large \(k\), with \(d=3k+2\), eight general degree-\(d\) forms in six variables have the Fröberg Hilbert function through \(t=8k+4\). The first failing degree of the corresponding pure powers is \(t\), and its entire 21-dimensional excess is killed by one monomial perturbation of one generator. Together with the [one-dimensional proof](froberg-power-first-defect-one.md) and the [six-dimensional proof](froberg-six-eight-defect-six.md) this covers the first power-ideal failure for all sufficiently large \(d\) in **all three congruences**. It is not a full terminal-rank result.

[Boij–Lundqvist, arXiv:2608.22823, Lemma 3.3 and Theorem 3.4](https://arxiv.org/pdf/2608.22823#page=8) give equality for the eight powers through \(g(6,d)=\lfloor(8(d-1)+1)/3\rfloor=8k+3\), and first excess \(\binom72=21\) at \(t\) because \(8(d-1)\equiv2\bmod3\) and \(d\ge3\). The signed coefficient at \(t\) is positive for sufficiently large \(k\) by the leading term \( (8^5-8\cdot 5^5+28\cdot2^5)k^5/5!>0\). We use exactly these facts about the pure powers.

## 1. Twice-protected residue and cokernel forms

As in the defect-six calculation use \(S=k[X_0,\dots,X_5]\), \(L(w)=\sum_{j=0}^5 w^j X_j\), \(z_j=j\) at the verified parameters, \(v_j=L(z_j)\), and a moving first point \(X_0+\theta W\) with \(W\in\langle X_1,\ldots,X_5\rangle\). Use \(s=t-d=5k+2,\ m=s-2=5k\), and protect the first point by the exponent \(d+2\) in the residue relation. The total jet count is \((m+1)+7(s+1)=5t+2\). Thus the first residue coordinate before division by the power, with the normalization of the defect-six note, is
\[
             [w^m]F_\theta(w)L_\theta(w)^t,\qquad
             F_\theta(w)=\prod_{i=1}^{7}(1-w/z_i(\theta))^{-(s+1)}.
\]
At the first point it is divisible by \(L_\theta(0)^{d+2}\), and at all seven other points by their fixed powers \(L_i^d\), because the moving curve keeps those seven points fixed projectively. The base, first, and second Taylor coefficients, divided coordinatewise by the old \(d\)-th powers, are 21 syzygies (one base, five first, and fifteen second coefficients). A mixed coefficient is the second coefficient in direction \(X_i+X_j\) minus the two pure-direction second coefficients. These are formal Taylor coefficients, not divided expressions involving limits of quotient dimensions.

Let \(\Delta'=\det(Y_{i+j+1})_{0\le i,j<3}\) and write \(u_0=21,\ M=5k-18,\ N=3k-1,\ b=8k-19=M+N\); restrict \(k\ge7\), so \(d\ge u_0\). Form \(B_k\) as a product of \(b\) hyperplanes, each omitting three labels among the eight nodes. Require \(N\) omissions at zero and \(N-7\) at each other node. These counts sum to \(3b\). At \(k=7\) there are 37 hyperplanes: in order, send 20 stubs of label 0 and thirteen of each other label to the successive rows modulo 37. Each row has three distinct labels because each run has length \(\le37\). For \(k>7\), append \(k-7\) copies of the family of eight hyperplanes omitting consecutive triples around the eight nodes cyclically. This gives exactly the desired counts and a fixed nested family. As before each hyperplane is the linear form restricting to the monic product of its five chosen roots along the quintic.

The form \(P_*=(\Delta')^7 B_k\) has degree \(t-2\). It vanishes to order at least \(s+1\) at all nodes: at zero its factors contribute \(21+M\), elsewhere \(14+(M+7)\), both \(s+1\). Hence for every quadratic monomial \(Q(Y)=Y_iY_j\), \(i\le j\), \(\Lambda_Q=P_*Q\) is a cokernel functional of the degree-\(t\) map of the powers. These give 21 functionals.

## 2. Chart, normalizations, and exact truncated rank test

Use the projective curve chart of [the defect-six proof, §2](froberg-six-eight-defect-six.md), with \(z_\star=z_7\) fixed, basis \(v_1,\ldots,v_6\), coordinates \(\alpha_j,\beta_j,\mu_j\) of \(X_0,v_7,W\), respectively. In that chart
\[
 \rho_1=(z_\star-z_1)/z_1,\quad
 q_j(\theta)=(\alpha_j+\theta\mu_j)/\beta_j,\quad
 z_j(\theta)=z_\star/(1+\rho_1 q_j(\theta)/q_1(\theta))
\]
for \(1\le j\le6\). Define the unnormalized curve by
\[
 \widetilde L_\theta(w)=\sum_j v_j\beta_j\prod_{i\ne j,\ 1\le i\le6}
                     \frac{w-z_i(\theta)}{z_\star-z_i(\theta)} .
\]
Divide by the first coefficient of \(\widetilde L_\theta(0)\) so \(L_\theta(0)=X_0+\theta W\). All formulas are rational, hold through second order, and keep the seven nonzero points fixed projectively. For reproducibility with \(\nu_j=\mu_j/\alpha_j\) one has
\[
 z_j^{[1]}=-z_j(z_\star-z_j)(\nu_j-\nu_1)/z_\star,\qquad
 z_j^{[2]}=(z_j^{[1]})^2/z_j-\nu_1 z_j^{[1]} .
\]
Superscripts are coefficients of the powers of \(\theta\), without an added factorial. In forming \(F_\theta\) use the logarithm of \(\prod(1-w/z_i(\theta))^{-(s+1)}\) to second order; concretely its first log coefficient at \(w^h\) is \(-(s+1)\sum z_i^{[1]}/z_i^{h+1}\) and its second is
\[
 -(s+1)\sum_i \left(\frac{z_i^{[2]}}{z_i^{h+1}}
                    -\frac{(h+1)(z_i^{[1]})^2}{2z_i^{h+2}}\right)
 \quad(h\ge1).
\]
Exponentiating adds half the square of the first log coefficient series.

Perturb with \(U=X_0^{d-u_0}X_3^{u_0}\). If \(\ell_j(w,\theta)\) denote the coefficients of the normalized moving \(L_\theta\), the beta identity supplies the entries for all protected Taylor orders through two via
\[
 \int_0^1(1-A)^{u_0-1}[w^m,z^{u_0}]\,
 F_\theta(w)\ell_0(w,\theta)^{u_0}\Lambda_Q(
       A\ell_0,\ell_1,\ell_2,\ell_3+z,\ell_4,\ell_5)\,dA.
\]
This is the actual first-variation pairing divided by \(u_0 t!\), as verified by the factorial identity in the defect-six note; its first and second coefficients test exactly the derivatives of the protected residue syzygy. For a finite fixed-sized computation substitute \(z=wv,\ \theta=w\Theta\). Each \(Y_j\), \(j>0\), is now divisible by \(w\); divide by \(w\) in the through hyperplanes and by \(w^3\) in \(\Delta'\). This extracts \(w^M w^{21}\) from \(P_*\). For the \(\Theta^h\) coefficient, the residual target is \([w^{18+h}v^{21}]\), \(0\le h\le2\). Thus the series can be truncated at \(w^{20},v^{21},\Theta^2\), regardless of \(k\). Directions and quadratic indices in the replay are lexicographic in \((i,j)\), pure directions \(X_1,\ldots,X_5\) first. Integration is exact through degree \(t\) in \(A\) using polynomial interpolation and the beta moments.

At \(k=7\) (so \(d=23,t=60\)) the normalized matrix has **rank 21 and determinant 197 in \(\mathbb F_{1009}\)**. Its first row, in the indicated quadratic order, is
\[
 (77,221,612,534,707,848,349,607,750,61,791,382,653,791,748,983,131,838,459,941,281).
\]
See [the exact modular replay](froberg-six-eight-defect-twentyone-replay.js) for exact arithmetic, including the stubs, chart normalization, beta interpolation, and row ordering. The field is used only for a nonzero minor of the characteristic-zero rational entries; all divisions in the code are by units.

## 3. Why one finite nonzero sample proves the eventual theorem

For fixed nodes, extract from \(B_k\) the \(w^M A^N\) and the nonzero scalar constants of the normalized hyperplanes. At \((w,v,\Theta)=(0,0,0)\) the resulting through and outer units have constant one. The repeated cyclic product to the power \(k-7\) has coefficients polynomial in \(k\) in the needed finite truncation by the binomial theorem, as does \(F_\theta\) whose exponent is linear in \(k\). The normalized outer factor equals one plus terms divisible by \(w\); its negative powers of \(A\) are accompanied by \(w\), even in the differentiated terms, because \(\theta=w\Theta\) and every nonzero coordinate index is divisible by \(w\). The through factors and all other terms have no negative \(A\) powers. Thus the needed coefficients are Laurent polynomials in \(A\) with shifts \(-20\le j\le2\) after \(A^N\) has been extracted; the positive upper bound follows because the Hankel and through factors omit \(Y_0\), and the quadratic \(Q\) supplies at most two factors of \(A\). Since \(N=3k-1\ge20\), all shifted moments are genuine even at the verified sample \(k=7\). Dividing them by \(\mathrm B(N+1,21)\) gives rational functions of \(k\) with nonzero denominators at that sample. The common nonzero scalar from normalizing the hyperplanes is immaterial.

Therefore the determinant is a nonzero rational function, by the finite sample, and has only finitely many integer zeros. For all other \(k\) at or above the starting \(k\), openness lets us take nodes also in the generic pure-power rank locus, as in the defect-six proof. The first-variation rank at least 21 eliminates exactly the first generic power deficiency. Earlier upper bounds hold by the pure-power specialization, and the Fröberg lower bound proves equality through \(t\). No classification of the finitely many exceptional \(k\), nor rank at the later terminal degree, follows. Numerical instances and the defect-one/six variants should not be counted separately from the stated full congruence coverage of the first-failure degree.
