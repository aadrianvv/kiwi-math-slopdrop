# A linear counterexample to Hedenmalm's original Bergman Carathéodory conjecture

**Source.** H. Hedenmalm, *Open problems in the function theory of the Bergman space*, dated May 10, 1993, published in the Carleson–Domar Festschrift (Uppsala, 1995), pp. 153–169, manuscript §5 Conjecture 5.2: https://people.kth.se/~haakanh/publications/openberg.pdf#page=13. This conjecture says that a contractive multiplier from $H^2(\mathbb D)$ into the unweighted Bergman space $A^2(\mathbb D)$ is a locally uniform limit of finite Bergman zero divisors. Aleman–Hedenmalm–Richter's revised survey, §6, p. 13 (https://people.kth.se/~haakanh/publications/alexandru.pdf#page=13), distinguishes this original condition, notes that it had not been answered and was likely false, and credits Shimorin's *Approximate spectral synthesis in the Bergman space*, Duke Math. J. 101 (2000), 1–39, with the positive result under the stronger hypothesis of domination of all bounded positive harmonic tests. The proof below refutes the literal earlier formulation, not Shimorin's theorem. I found no exact prior counterexample after checking the papers and searches under both formulations.

Use normalized area $dA=dx\,dy/\pi$. A Bergman inner divisor $G$ satisfies $\int h|G|^2\,dA=h(0)$ for every bounded harmonic $h$; finite zero divisors are particular inner divisors. Consequently a locally uniform limit $f$ of any sequence of inner divisors must satisfy
\[
 \int h|f|^2\,dA\le h(0)
 \quad\text{for every bounded nonnegative harmonic }h
 \tag{1}
\]
by Fatou's lemma.

**Theorem.** The polynomial $f(z)=\tfrac23(1+z)$ is a strict $H^2\to A^2$ multiplier contraction but is not even a locally uniform limit of arbitrary Bergman inner divisors.

**Proof.** For $u(z)=\sum_{n\ge0}a_nz^n\in H^2$, with $a_{-1}=0$, monomial orthogonality gives
\[
 \|(1+z)u\|_{A^2}^2
 =|a_0|^2+\sum_{n\ge1}\frac{|a_n+a_{n-1}|^2}{n+1}
 \le2|a_0|^2+
 \sum_{n\ge1}\Big(\frac2{n+1}+\frac2{n+2}\Big)|a_n|^2
 \le2\|u\|_{H^2}^2.
\]
Thus $\|M_f\|^2\le8/9$. Let $h_r(z)=\Re((1+rz)/(1-rz))$ with $r=7/8$. This is positive, bounded and harmonic, $h_r(0)=1$. Its expansion $1+2\sum_{n\ge1}r^n\Re(z^n)$ and radial orthogonality with $|1+z|^2=1+2\Re z+|z|^2$ show
\[
 \int h_r(z)|f(z)|^2\,dA(z)
 =\frac49\Big(\frac32+r\Big)
 =\frac{19}{18}>1.
\]
Only the first harmonic term contributes besides the constant; $\int(\Re z)^2\,dA=1/4$. This contradicts (1). $\square$

**There is no finite multiplicative comparison of the two tests.** For completeness, the analytic function $F(z)=(1-z)^{-1/2}$ is a bounded multiplier $H^2\to A^2$ but $\sup_{0<r<1}\int h_r |F|^2\,dA=\infty$. In particular no universal factor in the positive harmonic criterion could compensate for using only the multiplier norm. Here are elementary details. Its Taylor coefficients satisfy $b_k=4^{-k}\binom{2k}{k}\lesssim(k+1)^{-1/2}$, for instance by Stirling's formula. The multiplication matrix from Hardy coefficients to normalized Bergman coefficients is $B_{n,j}=b_{n-j}/\sqrt{n+1}$ for $n\ge j$, and zero otherwise. For both its row and column weights use $w_n=(n+1)^{-1/2}$. The weighted row ratio is bounded because
\[
 \sum_{j=0}^n ((n-j+1)(j+1))^{-1/2}\lesssim1
\]
by splitting at $n/2$. The weighted column ratio is at most a constant times
\[
 (j+1)^{1/2}\sum_{k\ge0}\frac{1}{(k+1)^{1/2}(j+k+1)}\lesssim1
\]
by splitting at $k=j+1$. The weighted $\ell^2$ Schur test proves boundedness, first for polynomials and then for all $H^2$ by density and local continuity of point evaluation. As $r\uparrow1$, $h_r$ tends pointwise in the disk to $P_1(z)=(1-|z|^2)/|1-z|^2$. With $z=1-s+it$, $0<s<1/4$ and $|t|\le s/2$, one has $1-|z|^2\gtrsim s$ and $|1-z|\asymp s$. Thus $P_1|F|^2\gtrsim s^{-2}$ on a cross-section of width $s$, so its area integral is infinite. Fatou shows $\liminf_{r\uparrow1}\int h_r |F|^2\,dA=\infty$. One may scale $F$ to have arbitrarily small nonzero multiplier norm without changing this conclusion.
