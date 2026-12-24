# Exact threshold for mixed spectrum in analytic circle suspensions

Research manuscript, 17 December 2026. The proof passed an independent hostile check; literature screening is preliminary. This answers a fixed-base question from the program on spectral types of time changes, not their full classification. The new direction is principally the finite-type exclusion and full dichotomy; the analytic existence at infinite type is already due to Guenais–Parreau (Corollary 3), with a direct proof and all-strip/Gevrey variant here.

Write \(e(u)=\exp(2\pi i u)\), \(\|u\|=\operatorname{dist}(u,\mathbb Z)\), \(R_\alpha x=x+\alpha\) on \(\mathbb T\), and \(b_a(\alpha)=\limsup_{k\to\infty} -\log\|k\alpha\|/k^a\) for \(a>0,\alpha\notin\mathbb Q\).

**Theorem.** Fix \(a>0\). For any positive real roof \(\varphi\) with \(|\widehat\varphi(k)|\le C e^{-\rho |k|^a}\) for some \(\rho>0\), if \(b_a(\alpha)<\infty\), its special flow over \(R_\alpha\) is either weakly mixing or measurably conjugate to the constant-\(c\) suspension, \(c=\int\varphi\), by a real \(L^2\) additive transfer. Precisely, the latter holds iff \(\sum_{k\ne0}|\widehat\varphi(k)/(e(k\alpha)-1)|^2<\infty\); its eigenvalue group is \(c^{-1}(\mathbb Z+\alpha\mathbb Z)\).

If \(b_a(\alpha)=\infty\), a strictly positive roof of mean 1 with \(\sum_k|\widehat\varphi(k)|e^{r|k|^a}<\infty\) for every \(r>0\) has mixed spectrum and exact eigenvalue group \(\mathbb Z\). Thus a rotation admits any real-analytic positive roof with mixed spectrum iff \(b_1(\alpha)=\infty\), and the example then may have entire periodic roof. For \(a<1\) state the Fourier-weight result, not entire continuation.

## 1. Finite-type resonant packets

Set \(f=\varphi-c\), \(\delta(k)=\|k\alpha\|\). Increase \(B<\infty\) so \(\delta(k)\ge e^{-B|k|^a}\) for all nonzero \(k\). Discard finitely many small frequencies into the regular part, then call a positive \(k\) exceptional if \(\delta(k)<e^{-\rho k^a/2}\). The regular divided coefficients decay like \(e^{-\rho |k|^a/2}\) since \(|e(u)-1|\ge4\|u\|\). They give a bounded smooth real transfer. Remove this additive coboundary throughout; in the spectral argument multiply a prospective eigenfunction on the base by the inverse phase of this regular transfer.

For large exceptional \(k\), reduce the nearest-numerator fraction \(p/k=p_0/q\), so \(k=mq\). Since \(|\alpha-p/k|<1/(2k^2)\le1/(2q^2)\), Legendre's criterion makes \(p_0/q\) an ordinary continued-fraction convergent. Also \(\delta(k)=m\delta(q)\) since \(p_0\) is nearest to \(q\alpha\). Compare \(m e^{-Bq^a}\le\delta(k)<e^{-\rho m^aq^a/2}\) to bound \(m\le M=M(B,\rho,a)\). Distinct reduced denominators have disjoint exceptional frequency sets by uniqueness of nearest numerator and reduction. Each such base \(q\) satisfies \(\delta(q)<e^{-\rho q^a/2}\). List them increasingly as \(q_j\), and let \(Q_j\) be the ordinary denominator immediately following \(q_j\). After removing finitely many more frequencies,
\[
 q_j<Q_j\le q_{j+1},\qquad (Q_j+q_j)^{-1}<\delta(q_j)<Q_j^{-1},\qquad q_{j+1}\ge2q_j.
\]
If there are finitely many packets, the divided series is automatically square summable. Otherwise let \(P_j\) be the real mean-zero trigonometric polynomial of degree at most \(M\) with divided coefficients for the exceptional frequencies \(m q_j\) compressed to the frequencies \(m\) (and their negatives). Put \(g_j(x)=P_j(q_jx)\), \(G_j=\sum_{i\le j}g_i\), and \(f_j=g_j\circ R_\alpha-g_j\). The exceptional \(f=\sum f_j\) converges uniformly and
\[
 \|f_j\|_\infty\le C_1e^{-\rho q_j^a},\qquad
 \|g_j'\|_\infty\le C_1 q_je^{-\rho q_j^a}Q_j. \tag{1}
\]
The derivative factor \(m q_j\) cancels \(m\) in \(\delta(mq_j)=m\delta(q_j)\); use \(m\le M\) and \(\delta(q_j)^{-1}\le2Q_j\).

The packets are Fourier-disjoint; hence the additive square sum is finite iff \(\sum_j\|P_j\|_2^2<\infty\), when the divided coefficients give the real \(L^2\) transfer \(g\) including the regular part. The map \([x,u]_\varphi\mapsto[x,u+g(x)]_c\) preserves the quotient measure and is the desired conjugacy, since \(\varphi(x)+g(x)=c+g(R_\alpha x)\); its inverse uses \(-g\). Constant suspension eigenvalues follow from the Fourier basis on the base.

## 2. A nonzero eigenvalue forces tight Fourier windows

A nonzero flow eigenvalue \(\lambda\) requires a measurable \(|h|=1\) with
\[
 h(R_\alpha x)=e(\lambda(c+f(x)))h(x)\quad\text{a.e.} \tag{2}
\]
This usual criterion follows by writing a flow eigenfunction as \(e(\lambda u)h(x)\) in suspension coordinates and identifying the roof with the next base; its converse uses the same formula. The regular cocycle has been removed as noted in §1.

For every shift \(s\) choose \(0\le n<Q_j\) with \(\|n\alpha-s\|<2/Q_j\): the exact orbit for the rational convergent of denominator \(Q_j\) is the uniform mesh and the error in its first \(Q_j\) times is less than \(1/Q_j\). Uniformly in \(s\),
\[
 \|S_nf-(G_j(\cdot+s)-G_j)\|_\infty
 \le 2\|G_j'\|_\infty/Q_j+Q_j\sum_{i>j}\|f_i\|_\infty=o(1). \tag{3}
\]
The first term follows by (1), \(Q_i\le Q_j\) for \(i\le j\), and summable domination by \(C_1q_i e^{-\rho q_i^a}\); the second follows by \(Q_j\le q_{j+1}\) and doubling of the \(q_i\). Put \(H_j=e(\lambda G_j)\) and \(C_j(s)=\int H_j(x+s)\overline{H_j(x)}\,dx\). By (2), the modulus of \(\int e(\lambda S_nf)\) equals the modulus of \(\int h(x+n\alpha)\overline{h(x)}\,dx\), which tends to one as \(n\alpha\to0\) by continuity of translations in \(L^2\). Thus (3) implies
\[
 \lim_{\epsilon\downarrow0}\liminf_{j\to\infty}\inf_{\|s\|\le\epsilon}|C_j(s)|=1. \tag{4}
\]
Let \(p_j(k)=|\widehat H_j(k)|^2\) and \(X_j,Y_j\) be independent with law \(p_j\). Parseval gives \(|C_j(s)|^2=\mathbb E e(s(X_j-Y_j))\). For fixed sufficiently small \(\epsilon>0\), (4) makes the average of \(1-|C_j(s)|^2\) on \([-\epsilon,\epsilon]\) less than \(1/8\) eventually. This is the expectation of \(1-\operatorname{sinc}(2\pi\epsilon(X_j-Y_j))\), at least \(\tfrac12\Pr(|X_j-Y_j|>1/\epsilon)\). Therefore some integer-centered interval of fixed radius \(R=\lceil1/\epsilon\rceil\) has \(p_j\)-mass at least \(3/4\) for each large \(j\), by averaging the center as \(Y_j\).

## 3. Divergent additive energy destroys every fixed window

For fixed \(M,\lambda\ne0\) there is \(\eta>0\) such that each real mean-zero trigonometric polynomial \(P\) of degree at most \(M\) satisfies
\[
 \sup_{m\in\mathbb Z}|\widehat{e(\lambda P)}(m)|
       \le1-\eta\min(1,\|P\|_2^2). \tag{5}
\]
For small \(\|P\|_2\), the supremum norm is small by finite-dimensional norm equivalence. The zero coefficient has squared modulus \(\mathbb E\cos(2\pi\lambda(P(X)-P(Y)))\le1-C_\lambda\|P\|_2^2\) for independent uniform \(X,Y\), using the quadratic upper bound for cosine near zero. For \(m\ne0\), subtracting 1 in the integral bounds by \(2\pi|\lambda|\|P\|_2\). On a compact annulus of nonzero polynomials, Fourier coefficients are uniformly \(O(1/|m|)\) by integration by parts; none has modulus 1 since equality forces \(e(\lambda P(x))=\text{const}\cdot e(mx)\), hence \(\lambda P'\equiv m\), impossible for mean-zero nonzero \(P\). Finally as \(A=\|P\|_2\to\infty\), at each \(x\) some derivative \(P^{(r)}(x)\), \(2\le r\le2M+1\), has magnitude at least \(c_M A\) by the invertible derivative Vandermonde matrix on Fourier frequencies \(\pm1,\ldots,\pm M\). Partition using level crossings \(|P^{(r)}|=c_M A/2\), of which there are \(O_M(1)\) by the trigonometric zero count; on each interval some suitable derivative is bounded below. For phase \(\lambda P(x)-mx\), the \(r\)-th derivative is unchanged by the linear term for \(r\ge2\). The standard van der Corput \(r\)-th derivative estimate bounds each integral by \(O_{M,\lambda}(A^{-1/(2M+1)})\), uniformly in \(m\). This proves (5).

For \(U_j=e(\lambda P_j)\), the identity \(H_j=H_{j-1}U_j(q_j\,\cdot)\) splits the Fourier mass into well-separated bands. Truncate \(H_{j-1}\) at \(|k|\le q_j/3\), obtaining \(V_{j-1}\), with
\[
 \epsilon_j:=\|H_{j-1}-V_{j-1}\|_2\le C_\lambda\|G_{j-1}'\|_\infty/q_j,\qquad
 \sum_j\epsilon_j<\infty.
\]
Summability follows from (1), \(Q_i\le q_{i+1}\), and \(\sum_{j>i}q_{i+1}/q_j\le2\). In \(V_{j-1}U_j(q_j\,\cdot)\), shifted copies of the Fourier coefficients of \(V_{j-1}\) occupy bands of radius \(q_j/3\) centered at multiples of \(q_j\), multiplied by \(\widehat U_j(m)\) in band \(mq_j\). A fixed window of radius \(R\) intersects at most one band eventually. Writing \(A_j(R)=\sup_k(\sum_{|l-k|\le R}p_j(l))^{1/2}\), multiplication by the unit phase preserves the truncation's error norm; hence
\[
 A_j(R)\le[1-\eta\min(1,\|P_j\|_2^2)]A_{j-1}(R)+\epsilon_j. \tag{6}
\]
If \(\sum_j\|P_j\|_2^2=\infty\), each forward product of the bracketed terms tends to zero; iterate (6), separate finitely many early errors from the arbitrarily small summable tail, and get \(A_j(R)\to0\). This contradicts §2, so the ergodic suspension has no nonzero eigenvalues and is weakly mixing.

## 4. Infinite type: a sharp mixed roof

Let \(S=\mathbf1_{[0,1/2)}\). Choose real polynomials \(P_j\), \(0\le P_j\le1\), of degrees \(M_j\ge1\) with \(\|P_j-S\|_1<2^{-j}\), e.g. Fejér means of \(S\). Select positive \(q_j\) successively with \(\delta_j=\|q_j\alpha\|\le e^{-B_jq_j^a}\), for specified arbitrarily large finite \(B_j\), and \(q_j\) arbitrarily large since \(b_a=\infty\). Define
\[
 g_j(x)=P_j(q_jx),\quad f_j(x)=g_j(x+\alpha)-g_j(x),\quad
 n_j=q_j\left\lfloor1/(4q_j\delta_j)\right\rfloor.
\]
Ensure \(q_j\delta_j\to0\), \(\|\sum_{i<j}g_i'\|_\infty/q_j\le2^{-j}\), and
\[
 \sum_k|\widehat{f_j}(k)|e^{j|k|^a}\le
 2^{-j-3}/(1+\max_{i<j}n_i). \tag{7}
\]
For (7) the left side is at most \(C_j\delta_j e^{j M_j^a q_j^a}\), \(C_j=\sum_{|m|\le M_j}2\pi|m||\widehat P_j(m)|<\infty\); take \(B_j>jM_j^a+1\) and \(q_j\) large. Set \(\varphi=1+\sum_jf_j\). Equation (7) gives positivity, mean one, and summability with all weights \(e^{r|k|^a}\); at \(a=1\) it gives entire periodic extension.

Since \(e(S)=1\) a.e. and \(x\mapsto q_jx\) preserves Haar, \(\|e(g_j)-1\|_1\le 2\pi\|P_j-S\|_1\). Hence \(H^{(j)}=\prod_{i\le j}e(g_i)\) converges in \(L^1\) and a.e. to a unit-modulus function (the sum of absolute pointwise changes is integrable). The exact telescoping identity \(H^{(j)}\circ R_\alpha=e(\sum_{i\le j}f_i)H^{(j)}\) gives eigenvalue 1 of the roof \(\varphi\); its powers give all integers.

At \(n_j\), the shift \(n_j\alpha\bmod1=\pm(1/(4q_j)+O(\delta_j))\) tends to zero. Earlier packets have telescoped sup norm \(O(\|\sum_{i<j}g_i'\|_\infty/q_j)=o(1)\); later packets cost at most \(n_j\sum_{i>j}\|f_i\|_\infty=o(1)\) by (7). The current packet is \(P_j(q_jx+q_j n_j\alpha)-P_j(q_jx)\). Since \(q_j n_j\alpha\bmod1\) is \(o(1)\) from \(+1/4\) or \(-1/4\), \(P_j\to S\) in \(L^1\), and translations of \(S\) are continuous in \(L^1\), the current law converges for both signs to masses \(1/2,1/4,1/4\) at \(0,1,-1\). Consequently
\[
 \left|\int e(\lambda S_{n_j}\varphi(x))\,dx\right|
   \longrightarrow \tfrac12+\tfrac12\cos(2\pi\lambda)<1
   \quad(\lambda\notin\mathbb Z).
\]
This contradicts (2) along \(n_j\alpha\to0\). If the flow spectrum were pure point with all its eigenvalues integers, its time-one operator would be the identity on the complete eigenbasis. But the time-one map has no fixed points: crossing \(m\ne0\) roofs changes the base by \(m\alpha\ne0\) modulo 1, and crossing none changes height. Thus the spectrum has a nonzero continuous part.

For \(a=1\) the constructed roofs also arise as real-analytic time changes of the linear \((\alpha,1)\)-flow on \(\mathbb T^2\). Let \(r_k\) be the integer nearest to \(-k\alpha\) and \(I(v)=\int_0^1e(vt)\,dt\). Then \(|I(k\alpha+r_k)|\ge2/\pi\); the density \(w(x,y)=1+\sum_{k\ne0}\widehat\varphi(k) e(kx+r_k y)/I(k\alpha+r_k)\) is real, positive by (7), and analytic, and \(\int_0^1w(x+\alpha t,t)\,dt=\varphi(x)\). Conversely analytic time changes give analytic roofs by this section. The Fourier lifting principle is Fayad–Katok–Windsor, Lemma 3.

## 5. Prior and scope

- [Fayad–Windsor, JMD 2007](https://www.aimsciences.org/article/doi/10.3934/jmd.2007.1.107), [full paper](https://web.ma.utexas.edu/mp_arc/c/06/06-120.pdf), gives the dichotomy over all angles with extra roof hypotheses [H1]–[H3] controlling Fourier coefficients along arithmetic progressions. The analytic examples there use regular two-sided coefficient decay; analyticity alone allows arbitrary zeros. Their §3 supplies the same classical arithmetic, and their introduction traces the spectral classification to Kolmogorov 1954. Here the restriction is instead solely on the base \(b_a<\infty\), with arbitrary roof Fourier coefficients in the stated envelope; the finite-band phase recursion replaces their lacunary CLT. Neither theorem contains the other globally.
- [Fayad–Katok–Windsor, Moscow Mathematical Journal 2001](https://doi.org/10.17323/1609-4514-2001-1-4-521-537), [author copy](https://webusers.imj-prg.fr/~bassam.fayad/FKWpaper.pdf), proves smooth mixed examples for every Liouville angle, and analytic mixed examples with one generator under \(q_{n+1}>\exp(q_n^5)\) along a subsequence. Their §2.3.1 explicitly asks for a dichotomy. The Fejér transfer is an adaptation and simplification of their smoothed-step mechanism. Their restriction on the base had already been removed for analytic existence by the next source.
- [Guenais–Parreau, Corollary 3 and §8.3.2](https://arxiv.org/pdf/math/0605250#page=9) already give a mixed analytic suspension with cyclic eigenvalue group for every base with \(\inf_q q/(-\log\|q\alpha\|)=0\), exactly \(b_1=\infty\), by cohomological regularization of a step roof. Thus the analytic existence implication is *prior*, not a new improvement over their result. The direct construction here gives a particularly short proof, entire Fourier summability and the precise Gevrey-weight companion; these regularity upgrades may be achievable by retuning their smoothing and are not the headline. Their result does not give the new candidate necessity or finite-type L² synchronization. Their paper and the Fayad–Windsor discussion also treat examples with more eigenvalues. We do not classify the full range of eigenvalue groups at infinite type or address pure-point exotic three-generator problems.
- [Sheng, 2025](https://arxiv.org/abs/2511.20825) concerns spectral orthogonality assuming weak mixing of analytic special flows. [Fayad, 2002](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/weak-mixing-for-reparameterized-linear-flows-on-the-torus/F7623CED77DE6D67D71CFD8E07B87919) gives generic weak mixing under arithmetic hypotheses, not a classification of every roof.
- Targeted sources give the reverse analytic implication exactly, but do not appear to give the fixed-base necessity or the finite-type full dichotomy; priority for those statements remains provisional. No claim is made for decay of correlations or for the multiplicative dichotomy over higher-dimensional bases.
