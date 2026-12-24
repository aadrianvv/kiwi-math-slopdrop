# Exact speed and real analyticity for one-dimensional finite-cookie walks

**Theorem.** Fix \(M\). At each site of \(\mathbb Z\), independently sample a binary word \(W\in\{0,1\}^M\) with law \(w\). Use these directions on the first \(M\) departures from that site, followed by independent fair directions. Suppose \(w(0^M),w(1^M)>0\), and set \(\delta=\mathbb E_w(2|W|-M)\), with \(|W|\) the number of successes. For \(\delta>1\), the full invariant probability generating function of the backward chain below is given by the invertible \(M\)-by-\(M\) system (8), whose entries consist of explicit rational expressions, normally convergent products and absolutely convergent sums with effective truncation. For \(\delta>2\), (9) gives the exact speed without any unknown invariant probabilities. The speed is real analytic in \(w\) on the ballistic region, with a local analytic extension in the affine weight coordinates even at zeros of other word probabilities. At every admissible \(w_0\) with \(\delta(w_0)=2\), there is a positive analytic function \(a\) near \(w_0\) such that the actual speed on admissible \(w\) is
\[
v(w)=(\delta(w)-2)_+ a(w).
\]
Word reflection gives the corresponding left-hand statements. The deterministic strengths \(p_j\in(0,1)\) of the standard model are \(w(W)=\prod_jp_j^{W_j}(1-p_j)^{1-W_j}\).

[Madden–Kidd–Levin–Peterson–Smith–Stangl, Involve 12 (2019), p. 100](https://msp.org/involve/2019/12-1/involve-v12-n1-p08-s.pdf#page=5) ask for exact speed; [§5, p. 113, Question (2)](https://msp.org/involve/2019/12-1/involve-v12-n1-p08-s.pdf#page=18) asks differentiability on \(\delta>2\), even in the three-equal-cookie case. Their Theorem 8 and Lemma 10 reduce the answer to \(M-2\) unknown invariant probabilities and bound the speed when \(M=3\). Our formula also supplies certified upper/lower bounds for arbitrary \(M\), by a different method from their Question (1)'s proposed optimization. [Basdevant–Singh (2008), §3, Corollary 3.7 and Theorem 1.2](https://www.cmap.polytechnique.fr/~arvind.singh/papers/cookieSpeed.pdf) give the implicit generating-function method and the positive first-order critical slope for nonnegative deterministic cookie strengths. [Kosygina–Zerner (2008), Theorems 1–2 and (31)–(39)](https://arxiv.org/pdf/0801.1924#page=4) give transience and ballisticity for the more general weakly elliptic i.i.d. environment and the same backward-process construction. [Pham's differentiability theorem](https://www.numdam.org/item/10.1016/j.crma.2016.10.012.pdf#page=1) is for once-excited walks in dimension at least two. The new conclusions here are the explicit finite solve, interior analyticity, and the analytic critical factor for all the stated laws. The representation is a convergent formula, not a claim of elementary closed form.

## 1. The unit-shift equation

Let \(V_{k+1}\) be the number of failures before the \(V_k+1\)-st success in a fresh site's entire arrow sequence, starting with \(V_0=0\). Write \(g_i(s)=\mathbb E_i s^{V_1}\) and \(f(s)=(2-s)^{-1}\), the PGF of failures up to a fair success. Given \(W\), if the \((i+1)\)-st success occurs within it, at index \(j\le M\), its contribution to \(g_i\) is \(s^{j-i-1}\); if instead \(U=|W|\le i\), the contribution is \(s^{M-U}f(s)^{i+1-U}\). This is an explicit finite sum against \(w\). For \(i\ge M-1\) the latter expression works in both cases (if \(i=M-1,U=M\) it gives \(1\)). It follows that
\[
  t=(1-s)^{-1},\qquad f(s)=1-(t+1)^{-1},\quad
  A(t)=\frac{\mathbb E_w[(t-1)^{M-U}(t+1)^U]}{t^{M-1}(t+1)},\qquad
  g_i(s)=A(t) f(s)^i\quad(i\ge M-1).
\tag{1}
\]
In particular \(A(t)=1+(\delta-1)/t+a_2/t^2+O(t^{-3})\). For product words the numerator is \(\prod_j(t+2p_j-1)\). Define \(r_i(t)=g_i(1-1/t)-A(t)f(1-1/t)^i\) for \(0\le i\le M-2\). These rational functions have poles only at \(0,-1\) and are \(O(t^{-1})\).

The chain is irreducible: the all-failure word followed by sufficiently many immediate fair successes reaches \(M\) from every input; from \(M\) the all-success word followed by fair tosses can reach any nonnegative output. There is a self-loop at 0. For \(i\ge M-1\), the conditional calculation above yields \(\mathbb E_i V_1=i+1-\delta\); all lower rows have finite means. The drift of the coordinate \(i\) is consequently bounded strictly below zero outside a finite set when \(\delta>1\), so the countable-state Foster criterion gives positive recurrence. If \(\pi\) is the invariant probability and \(G(s)=\sum_{j\ge0}\pi_j s^j\), stationarity and (1) give
\[
  F(t)-A(t)F(t+1)=\sum_{i=0}^{M-2}\pi_i r_i(t),\qquad
  F(t)=G(1-1/t),\quad \Re t>1/2.
\tag{2}
\]
The right half-plane here is exactly \(|s|<1\), and \(F\) is bounded.

For completeness, the known speed formula in this model is \(v=(1+2G'(1))^{-1}\) for \(\delta>1\), with \(1/\infty=0\). In fact let \(T_n\) be first hitting \(n\), finite a.s. by Kosygina–Zerner Theorem 1. For \(x=n-1,\ldots,0\), the number \(D_x\) of departures \(x\to x-1\) before \(T_n\) is the number of failures before the \((D_{x+1}+1)\)-st success at \(x\), because the net number of crossings of the bond \((x,x+1)\) is one and the final departure from \(x\) is rightward. Set \(D_n=0\). Hence the vector in descending spatial order is distributed as \(V_1,\ldots,V_n\). The path identity \(T_n=n+2\sum_{x<n}D_x\) has an extra negative-site term \(O(1)\) a.s. by right transience. The Markov chain ergodic theorem (truncation for infinite mean) shows \(T_n/n\to 1+2G'(1)\) in probability with the extended value allowed. Since the walk has an a.s. speed and \(X_{T_n}=n\), this identifies the speed. KZ Theorem 2 implies \(G'(1)=\infty\) at \(\delta=2\).

## 2. A homogeneous solution and a computable right inverse

Use the logarithm on \(\Re t>0\). With \(a=\delta-1\), let
\[
 Q(t)=t^{-a}\prod_{\ell=0}^\infty
 \left[A(t+\ell)\exp\{-a(\log(t+\ell+1)-\log(t+\ell))\}\right].
\tag{3}
\]
The factors are \(1+O(|t+\ell|^{-2})\) in the tail, uniformly for parameters in compact complex neighborhoods in the affine hyperplane \(\sum_W w(W)=1\). Thus the product is analytic on \(\Re t>0\) and can have zeros but needs no division by \(A\). Shifting the factors proves \(Q(t)=A(t)Q(t+1)\). At infinity \(Q(t)=t^{1-\delta}(1+O(t^{-1}))\), uniformly in a closed sector \(|\arg t|\le 3\pi/4\) for large \(|t|\): in this sector \(|t+\ell|\ge c(|t|+\ell)\) and the factors differ from one by an absolutely summable \(O((|t|+\ell)^{-2})\). The same formula defines the analytic extension there for large \(|t|\), using the slit-plane logarithm. In the product-cookie case (3) also equals \(t\Gamma(t)^M/\prod_j\Gamma(t+2p_j-1)\) by the gamma ratio asymptotics. (3) does not require simple roots of the numerator.

Every bounded analytic homogeneous solution \(H\) on \(\Re t>1/2\) is a constant multiple of \(Q\), also for complex parameters near a real point with \(\delta>1\). On a sufficiently far-right half-plane, \(Q\) is nonzero and \(H/Q\) is analytic and 1-periodic. Right integer translations extend it to an entire function. On one rightward fundamental strip the asymptotic in (3) and boundedness of \(H\) give polynomial growth in \(|\Im t|\); periodicity ensures the same globally. Cauchy's estimates show it is a polynomial; periodicity then makes it constant. The conclusion on the full domain follows by the identity theorem, with no division at the possible zeros.

We give an explicit particular solution for each \(r=r_i\). Choose an integer \(L>\delta\). With the difference operator \(D_A P(t)=P(t)-A(t)P(t+1)\), choose the \(L+1\) polynomials \(u_k\) recursively so that
\[
  P(t)=\sum_{k=0}^L t^{-k}u_k(\log t),\qquad
  b(t)=r(t)-D_A P(t)=O\!\left(|t|^{-L-2}(1+\log^B|t|)\right).
\tag{4}
\]
All bounds at infinity in this section are uniform on the above sector (or any smaller one). The jet rule is
\[
  D_A[t^{-k}u(\log t)]
   =t^{-k-1}[(k+1-\delta)u(\log t)-u'(\log t)]
     +O(|t|^{-k-2}(1+\log^B|t|)).
\tag{5}
\]
Expand \((1+t^{-1})^{-k}\) and \(\log(1+t^{-1})\) at zero to obtain this and subsequent finite jets. At step \(k\) match the outstanding coefficient of \(t^{-k-1}\); if \(k+1\ne\delta\), invert the triangular operator \((k+1-\delta)I-\partial\) on polynomials, and if equal, integrate the negative outstanding polynomial with integration constant zero. This proves (4), including resonant integers. The power \(B\) is finite and can be read from these polynomials.

Put \(C_n(t)=\prod_{\ell=0}^{n-1}A(t+\ell)\), \(C_0=1\). Then set
\[
  h_i(t)=P(t)+\sum_{n=0}^\infty C_n(t)b(t+n).
\tag{6}
\]
This solution uses products, not their inverses. For large \(t\) in the sector, write \(C_n\) as the product of the first \(n\) normalized factors in (3) times \(\exp(a(\log(t+n)-\log t))\). It follows that
\[
  |C_n(t)|\le C\,\big((|t|+n)/|t|\big)^{\Re\delta-1}.
\]
On each compact set of \(\Re t>0\), split off finitely many early factors to get \(O((1+n)^{\Re\delta-1})\) uniformly there. Equation (4) gives normal convergence in (6). Shifting the absolutely convergent sums yields \(D_A h_i=r_i\). The displayed product bound and an integral comparison for \(\sum_{n\ge0}(|t|+n)^{\Re\delta-L-3}(1+\log^B(|t|+n))\) give
\[
  h_i(t)-P(t)=O(|t|^{-L-1}(1+\log^B|t|)).
\tag{7}
\]
On any fixed small \(s\)-circle \(|s|=\rho<1\), tails in (6) after \(N\) terms are \(O(N^{\Re\delta-L-2}(1+\log^B N))\); in (3) the corresponding product error is \(O(N^{-1})\). Constants can be bounded directly using the rational expansions for \(1/(t+n)\) in a fixed disk and the finite polynomials (4), after a fixed cutoff. Cauchy's coefficient formula on such a circle bounds the errors of every needed finite coefficient. For evaluation at a fixed real input, one may equivalently use truncated power series in \(s\) to evaluate those finite coefficients of each term and product. Interval computations on the finite nonzero determinant then give certified errors for (8)–(9) of any prescribed size.

## 3. Finite solve and why its matrix cannot be singular

We need finite signed invariant measures, not just bounded generating functions. All of \(h_i(1/(1-s))\) and \(Q(1/(1-s))\) have absolutely summable Taylor coefficients. To see it, differentiating their sectorial estimates by Cauchy's formula on disks of radius \(c|t|\) in a slightly larger sector gives for the \(s\)-derivatives
\[
  O\big((1+|1-s|^{\delta-2})(1+|\log|1-s||^B)\big).
\]
Here (5) starts with a constant at \(k=0\) since \(\delta>1\); the only possible first-order logarithms are at an integer resonance. There are bounded derivatives elsewhere on the closed unit disk, since (3), (6) are analytic through finite points of \(\Re t=1/2\). For \(0<\epsilon<\min(1,2(\delta-1))\), the bound is square integrable over \(|s|<1\) against \((1-|s|^2)^{-\epsilon}\,dA(s)\): near \(s=1\), putting \(u=1-|s|\) and \(\theta=\arg s\), use \(|1-s|^2\asymp u^2+\theta^2\). The angular integral of \((u^2+\theta^2)^{\delta-2}\) is \(O(1+|\log u|+u^{2\delta-3})\), and the extra logarithmic powers do not affect the strict integrability inequalities. Parseval and the beta integral \(\int_0^1r^{2k-1}(1-r^2)^{-\epsilon}dr\asymp k^{-1+\epsilon}\) now give \(\sum_{k\ge1} k^{1+\epsilon}|c_k|^2<\infty\); Cauchy–Schwarz gives \(\sum |c_k|<\infty\). Underlining the role of this argument, a bounded analytic function alone would not give the needed signed measure.

For unknowns \(x_i\) (\(0\le i\le M-2\)) and \(q\), set \(H(t)=\sum_i x_i h_i(t)+qQ(t)\). Solve
\[
 [s^j]H((1-s)^{-1})=x_j\quad(0\le j\le M-2),\qquad
 \sum_{i=0}^{M-2} x_i u_{i0}=1 .
\tag{8}
\]
The last equation is \(H(+\infty)=1\) because \(Q\to0\) and \(h_i\to u_{i0}\). The actual \(F\) solves this by (2), (6) and homogeneous uniqueness. To prove invertibility, consider any vector solving the associated homogeneous linear system, with right-hand side 0 in the last equation. The function \(H\) formed from it has absolutely summable Taylor coefficients \(c_j\) in \(s\). The first equations ensure its difference equation is exactly stationarity for that signed or complex sequence: by (1), the right side is \(\sum_j c_j g_j(s)\), which converges absolutely for \(|s|<1\). Thus \(c=cP_{\rm chain}\), with \(\sum_j c_j=0\) by the last equation. For all \(j\), \(P_{\rm chain}^n(i,j)\to\pi_j\) by irreducible aperiodic positive recurrence. Dominated convergence for the finite signed mass gives \(c_j=\pi_j\sum_i c_i=0\). Hence all \(x_i=0\); as \(Q\) is not identically zero, \(q=0\). This proves invertibility, and \(x_i=\pi_i\).

For \(\delta>2\) the coefficient \(u_{i1}\) is constant (the first possible resonance has \(k\ge2\)), and \(Q=o(t^{-1})\). Thus
\[
 v=\frac{1}{1-2\sum_i x_i u_{i1}},\qquad
 u_{i0}=\frac{[t^{-1}]r_i}{1-\delta},\qquad
 u_{i1}=\frac{[t^{-2}]r_i+a_2u_{i0}}{2-\delta}.
\tag{9}
\]
The minus sign in the speed comes from \(t^{-1}=1-s\). The derivative identified by the expansion agrees with the nonnegative Taylor-coefficient mean by monotone convergence of \((1-G(s))/(1-s)\) as \(s\uparrow1\).

## 4. Analyticity through the integer resonances, and the critical factor

Off the positive integer resonances, all \(u_k\) are constants and obtained by rational operations; (3), (6) and their finite \(s\)-coefficients are locally holomorphic in complex affine weight coordinates. Fix a real law with \(\delta_0=N+1>1\) an integer and choose \(L>\sup\Re\delta\) in a complex neighborhood that avoids all other integer resonances. Calculating with the constant-coefficient algorithm off the hyperplane \(\delta=\delta_0\), the coefficients \(u_k\) have at most a simple pole there: only step \(k=N\) has a vanishing divisor, and the remaining recursions are linear with nonvanishing denominators. Multiplying (6) by \(\delta-\delta_0\) gives a locally holomorphic family, by (4)–(7) applied to the multiplied jet and residual, with uniform tail bounds. The residue is a bounded analytic function of \(t\) on \(\Re t>1/2\) by the compact and infinity estimates, and solves the homogeneous equation since \(r_i\) is analytic. Hence it is a multiple of \(Q\) on the complex resonance hyperplane. Fix a sufficiently large real \(t_*\) so \(Q(t_*)\ne0\) on the whole neighborhood. Replace \(h_i\) by \(h_i-h_i(t_*)Q/Q(t_*)\); its residue vanishes, and the simple pole is holomorphically removable by using \(\delta-\delta_0\) as one local linear coordinate. This normalization works without change away from resonance.

The new functions are still bounded in the \(t\) half-plane and have the same limits \(u_{i0}\). At a real resonance their differences from the logarithmic solutions (6) are homogeneous: boundedness and the limit follow either from the Cauchy formula in the parameter \(\delta\) on a small circle about \(\delta_0\) (uniform estimates there), or directly from applying it to \(h_i-u_{i0}\), whose bounds tend uniformly to zero. Consequently (8) is still invertible at real resonant laws by the preceding argument. All its entries are now holomorphic in the weights (finite \(s\)-coefficients on a fixed interior circle, and \(u_{i0}\)). This proves real analyticity of the solution coefficients \(x_i\), of the PGF for \(|s|<1\), and of the velocity on \(\delta>2\) using (9). The statement at admissible weights on lower-dimensional faces means this holomorphic finite solve locally extends the real values on the simplex; no Markov interpretation of complex weights is used.

Write \(b_i^*=[t^{-2}]r_i+a_2u_{i0}\) and \(B_*=\sum_i x_i b_i^*\), analytic near every real critical law. At \(\delta=2\), the \(k=1\) jet equation (5) gives \(u_{i1}(y)=-b_i^*y\) with \(y=\log t\). If \(B_*=0\) there, the actual stationary \(F\), written using the logarithmic solutions (6), would be \(1+O(t^{-1})\) for real \(t\to\infty\), since the combined \((\log t)/t\) term cancels, \(Q=O(t^{-1})\), and all higher-order terms are \(o(t^{-1})\). This would give finite \(G'(1)\), in contradiction to the critical zero speed. More precisely \(1-F(t)=(B_*\log t)/t+O(t^{-1})\), so the nonnegative PGF deficit also shows \(B_*>0\) at the critical law. For \(\delta>2\), (9) reads \(v=(\delta-2)/(\delta-2+2B_*)\). The denominator therefore stays nonzero and positive in a real neighborhood of the critical law, and the KZ zero-speed criterion supplies the positive-part formula on the other side. This yields an analytic coefficient for the full weakly elliptic word-law model, not just first-order asymptotics in the all-positive deterministic model.
