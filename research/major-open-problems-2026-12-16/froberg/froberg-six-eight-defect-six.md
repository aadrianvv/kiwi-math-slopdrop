# Eight equal forms in six variables: deleting the six-dimensional first power defect
Research manuscript, December 17, 2026.

**Theorem.** For all sufficiently large \(k\), with \(d=3k+1\), the quotient by eight general degree-\(d\) generators in six variables has the Fröberg Hilbert function through \(t=8k+1\). The powers specialize correctly through \(t-1\); a single explicit direction of deformation of one power eliminates the defect of dimension six in degree \(t\). No claim for later degrees. This extends the residue deformation separately from the defect-one congruence, but neither result is a full six-variable series.

[Boij–Lundqvist, arXiv:2608.22823, Lemma 3.3 and Theorem 3.4](https://arxiv.org/pdf/2608.22823#page=8) give equality for the eight powers through \(g(6,d)=\lfloor(8(d-1)+1)/3\rfloor=8k\), and first excess six at \(t\) because \(8(d-1)\equiv0\bmod3\). The signed coefficient at \(t\) is positive for large \(k\) (its leading numerator in the \(1/5!\) normalization is \(8^5-8\cdot5^5+28\cdot2^5=8664>0\)). The same is true at \(k=4\), directly. Only this known power-rank input is imported.

## 1. Dual witnesses and protected residue relations

Use \(S=k[X_0,\ldots,X_5]\), \(L(w)=\sum_{j=0}^5 w^jX_j\), initial distinct rational nodes \(z_i=i\) for \(0\le i\le7\), \(v_i=L(z_i)\), and \(s=t-d=5k\). The exact witness below is constructed at these simple parameters, then openness gives nonzero rank on the generic power-rank locus. Set \(m=s-1=5k-1\), \(u_0=12\), \(M=5k-11\), \(N=3k-1\). Throughout restrict to \(k\ge4\).

Let \(\Delta'=\det(Y_{i+j+1})_{0\le i,j<3}\) in dual variables; at node zero it has multiplicity three and at other nodes at least two by rank one. Form a product \(B_k\) of \(8k-12\) hyperplanes, each omitting three of the eight nodes and through the other five. Here a hyperplane through a specified five nodes is the unique linear form whose restriction along the quintic is the monic product of their linear factors \(w-z_i\). The starting \(B_4\) has 20 omitted triples: write 11 stubs of label 0, then seven of label 1, seven of label 2, and so forth through label 7; send successive stubs to rows \(0,\ldots,19\) cyclically. In row order the triples are
\[
 025,025,025,025,025,035,036,036,036,036,036,136,146,
 147,147,147,147,147,247,257 .
\]
For \(k>4\) append \(k-4\) copies of the family whose eight omission triples are the eight cyclic triples \((i,i+1,i+2)\bmod8\). Thus at zero the number of omitting factors is \(N=3k-1\) and of through factors \(M=5k-11\); every other point is omitted \(3k-5\) times. Consequently \(\Lambda_j=(\Delta')^4 B_k Y_j\), for \(0\le j\le5\), all have degree \(t\) and multiplicity at least \(s+1\) at every node. The power tuple's degree-\(t\) cokernel contains these six differential functionals.

Protect point zero by raising its residue exponent from \(d\) to \(d+1\) (this is only to construct relations). Use jets of order at most \(m=s-1\) there and \(s\) at the others. The resulting total jet count is \((m+1)+7(s+1)=5t+2\). Thus the rational-residue construction as in [the defect-one theorem](froberg-power-first-defect-one.md) gives one relation whose point-zero coordinate before dividing by the power is
\[
              [w^m]\, F_\theta(w)L_\theta(w)^t,\qquad
 F_\theta(w)=\prod_{i=1}^{7}(1-w/z_i(\theta))^{-(s+1)}. \tag{1}
\]
Here we allow point zero to move to \(X_0+\theta X_h\), \(1\le h\le5\), keeping the other seven points projectively fixed and keeping its parameter zero. Normalize the residue syzygy by dividing it by the nonzero constant \(\prod_{i>0}(-z_i(\theta))^{-(s+1)}\), as already done in (1). The contribution at zero is divisible by \(L_\theta(0)^{d+1}\) and all the others by their fixed powers \(L_i^d\). At the base and after one derivative, every coordinate is divisible by its original \(d\)-th power. This supplies six genuine old degree-\(t\) syzygies: (1) at \(\theta=0\) and its five derivatives, with their other coordinates from the same residue identity. Independence modulo boundaries need not be assumed; the pairing determinant below proves all the independence required.

## 2. Exact projective movement and normalized finite pairing

Here is a rational local chart for the varying quintic in (1). Use the basis \(v_1,\ldots,v_6\), put \(z_\star=z_7\), and let \(\alpha_j,\beta_j,\mu_j\) be the coordinates of \(X_0,v_7,X_h\) in that basis. At the base all \(\alpha_j,\beta_j\) are nonzero. Put
\[
 \rho_1=(z_\star-z_1)/z_1,\quad
 q_j(\theta)=(\alpha_j+\theta\mu_j)/\beta_j,\quad
 \rho_j(\theta)=\rho_1q_j(\theta)/q_1(\theta),\quad
 z_j(\theta)=z_\star/(1+\rho_j(\theta)).
\]
Keep \(z_7(\theta)=z_\star\). The interpolating curve is
\[
 \widetilde L_\theta(w)=\sum_{j=1}^6 v_j\beta_j
                 \prod_{i\ne j,\ 1\le i\le6}
                    \frac{w-z_i(\theta)}{z_\star-z_i(\theta)}.
\]
It maps \(z_j(\theta)\) to the line \(v_j\), maps \(z_\star\) to \(v_7\), and maps 0 to a multiple of \(X_0+\theta X_h\) by the chosen ratios. At \(\theta=0\), it is exactly \(L(w)\) by the Lagrange basis formula. Divide all coefficients by the first coefficient of \(\widetilde L_\theta(0)\), denoting the normalized curve by \(L_\theta\); it has exactly \(L_\theta(0)=X_0+\theta X_h\). This is a rational chart on an open neighborhood, and its coefficient matrix remains invertible there, so the curve remains rational normal. In particular (1) differentiates a genuine family. If \(\ell_i(w,\theta)\) are the coefficients of \(L_\theta(w)\) on \(X_i\), the first derivatives used in the replay are
\[
 \dot z_j=-\frac{z_j(z_\star-z_j)}{z_\star}
                       \left(\frac{\mu_j}{\alpha_j}-\frac{\mu_1}{\alpha_1}\right),
\quad
 \dot{\widetilde L}(w)=\sum_j v_j\,{\cal L}_j(w)
       \sum_{i\ne j}\dot z_i\left(\frac1{z_\star-z_i}-\frac1{w-z_i}\right)
\]
for the base Lagrange factors \({\cal L}_j\). The normalized derivative \(g_i(w)=\dot\ell_i(w,0)\) is obtained by subtracting the first coefficient of \(\dot{\widetilde L}(0)\) times \(w^i\). Finally
\[
       [w^j](\dot F/F)=-(s+1)\sum_i \dot z_i/z_i^{j+1}\quad(j\ge1)
\]
with zero constant coefficient.

Use the one-generator perturbation \(U=X_0^{d-u_0}X_3^{u_0}\). Let \(C_j(\theta)\) be the pairing with \(\Lambda_j\) of \(U X_0^{-d}\) times (1), to first order in \(\theta\); it is that of an actual polynomial at each of these two orders by protection. The general beta pairing identity yields
\[
 \frac{C_j(\theta)}{u_0\,t!}=\int_0^1(1-A)^{u_0-1}
 [w^m,z^{u_0}]\,F_\theta(w)\ell_0(w,\theta)^{u_0}
 \Lambda_j(A\ell_0,\ell_1,\ell_2,\ell_3+z,\ell_4,\ell_5)\,dA
                         \pmod{\theta^2}. \tag{2}
\]
Indeed the beta ratio from the integral supplies \((t-r-u_0)!/(t-r)!\) for a term with \(r\) non-\(X_0\) factors before multiplication by the normal monomial, exactly as in the defect-one proof. The power \(\ell_0^{u_0}\) restores the \(X_0\) coefficient lost by the \(u_0\)-th normal derivative. The rows of the normalized pairing matrix are (2) at the base and its first derivatives in the five indicated directions.

## 3. Rational dependence and the exact nonzero sample

For fixed nodes, the entries of this normalized matrix, after division by a common nonzero scalar and \(\mathrm B(N+1,12)\), are rational functions of \(k\) for **all** integers \(k\ge4\). To see this, substitute \(z=wv\) in (2). Extracting \([w^m,z^{12}]\) is now extraction of \([w^{m+12},v^{12}]\). Factor \(w^M A^N\) and the nonzero constant coefficients of the through and outer hyperplane factors from \(B_k\). The remaining needed \(w\)-degree is
\[
                       m+12-M=22,
\]
independent of \(k\). The normalized through and outer factors are units in the formal \((w,v)\)-adic ring: they have constant 1, and an outer factor has the form \(1+wE/A\). The appended product to the power \(k-4\), the inverse product \(F(w)\), and their first derivatives have coefficients polynomial in \(k\) in every bounded truncation by the binomial formula. When differentiating a through factor, the normalized term may contain \(w^{-1}\), which only increases the finite truncation by one. The curve paths and their first derivatives are fixed rational polynomials independent of \(k\).

At the base, \(\Delta'=-z^3-3w^3z^2\); after \(z=wv\), its fourth power has minimum \(w\)-order 12. Its first derivative has minimum order 11 (three determinants of order 3 and a quadratic gradient of order at least 2). Thus in the extracted term the negative \(A\)-power due to outer factors never exceeds 11. Without a derivative there are at most ten orders available for corrections; a derivative of the determinant makes this eleven, and an outer-factor derivative can use one \(A^{-1}\) without \(w\)-cost while a through derivative can free at most one \(w\)-order. Only one derivative is taken. Constants from the other factors and the positive \(A\)-powers are bounded in degree independently of \(k\). Hence every term is a multiple of a shifted beta moment \(\mathrm B(N+j+1,12)\) with bounded shift \(j\ge-11\). Since \(N=3k-1\ge11\), all moments genuinely converge, including at the verified sample \(k=4\). Dividing them by \(\mathrm B(N+1,12)\) gives rational functions in \(k\) by beta's integer recursion. The nonzero common scalar extracted from \(B_k\) is irrelevant to the determinant.

At \(k=4\), \(d=13,t=33\), the exact normalized matrix (2) in \(\mathbb F_{1009}\), *before* these additional common-factor divisions, is
\[
\begin{pmatrix}
 12&686&271&705&508&20\\
 26&474&265&828&199&853\\
 462&685&444&153&179&126\\
 173&141&984&417&259&891\\
 758&494&71&717&204&821\\
 226&921&555&800&819&162
\end{pmatrix},
\qquad \det=191 .
\]
The [standalone replay](froberg-six-eight-defect-six-replay.js), runnable with Node.js, uses precisely the base stub choice above, the displayed curve derivatives, truncated bivariate polynomials for \(w,z\), and exact polynomial integration modulo 1009. Integration only uses degree \(\le t\): Lagrange evaluation on \(A=0,\ldots,t\) with the exact functional \(A^h\mapsto h!(11)!/(h+12)!\). All constants inverted in the replay are units modulo 1009. The finite nonzero determinant is therefore a characteristic-zero certificate. In particular the rational-function determinant is not identically zero, so it is nonzero for all sufficiently large integer \(k\). This single sample, not the numerical behavior at multiple degrees, proves eventual full rank for the fixed base-plus-cyclic family.

## 4. Conclusion and boundaries

For each such \(k\), nonzero pairing is open in the node positions. It is not necessary that the displayed nodes themselves have generic pure-power Hilbert functions: eight general points in \(\mathbb P^5\) lie on a rational normal quintic, one can move one node to parameter zero, and this parametrization thus meets the open locus of the generic power ranks. Its intersection with the nonzero pairing locus is nonempty. The six-dimensional pairing minor proves that the first variation from the special kernel to the special cokernel has rank at least six. A bordering minor in the pencil then raises old rank by at least six, eliminating exactly the known first excess. Earlier upper bounds came from the powers; openness and Fröberg's lower bound give the desired Hilbert function through the stated degree.

This proves only a first-failure repair. In particular, the determinant as a rational function has not been explicitly factored, and finitely many integer exceptional \(k\) are not classified. Other residue classes and further positive degree ranks are separate. Targeted searches located the exact pure-power prior, not this six-dimensional derivative repair; novelty remains provisional.
