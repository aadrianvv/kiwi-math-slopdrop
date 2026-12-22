# Negative simple zeros of Zudilin's alternating polylogarithm polynomials

Research draft, 18 December 2026.

Let \(P_n(x)=\widetilde A_n(t)\) with \(x=t^3\) in [Zudilin's OPSFA13 report, §7, equation (7.1)](https://www.emis.de/journals/SIGMA/2016/071/sigma16-071.pdf#page=11). Thus \(P_0=P_1=1\), and for \(n\ge1\)
\[
 (n+1)^2n P_{n+1}=n(2n+1)P_n+(n^3-(-1)^n x)P_{n-1}.
\]
Put \(D_n=P_n-P_{n-1}\) for \(n\ge1\); these are the report's \(A_n\). The open observation appears also in [Zudilin's 2015 paper, §5, final paragraph](https://arxiv.org/pdf/1504.07696#page=7).

**Theorem.** For \(n\ge2\) put \(m=\lfloor n/2\rfloor\) and \(I_j=((2j-1)^3,(2j+1)^3)\) for \(j\ge1\). The degree-\(m\) polynomial \(P_n\) has simple strictly negative roots. In the coordinate \(u=-x\), there is exactly one root in each of \(I_1,\ldots,I_{m-1}\). The remaining root lies in \(I_m\) for odd \(n\), and above \((2m-1)^3\) for even \(n\). The polynomial \(D_n\) has one simple root at zero and one simple root in each of those same first \(m-1\) intervals for \(u=-x\), hence no other roots. In either family the empirical law of \(u/n^3\) has Kolmogorov distance \(O(n^{-1})\) from the distribution of \(U^3\) for \(U\) uniform on \([0,1]\). The parity refinement below locates every root of \(P_n\) on its specified side of \((2j)^3\) and gives strict monotone convergence to that cube.

The proof uses the previously known product limit, which is not a new identity here. In particular this work does not give a new derivation of the limit from the recurrence alone, nor a hypergeometric formula for the alternating family (the report's two Questions 7.1).

## Proof

Write \(y_n(u)=P_n(-u)\) and
\[
 a_n(u)=\frac{n^3+(-1)^n u}{n(n+1)^2},\qquad
 b_n=\frac{2n+1}{(n+1)^2},\qquad
 y_{n+1}=b_n y_n+a_n y_{n-1}.
\]
The product identity in the [original report, §7](https://www.emis.de/journals/SIGMA/2016/071/sigma16-071.pdf#page=11), obtained there from the alternating multiple-zeta identity, gives
\[
 \lim_{n\to\infty} y_n(u)=\prod_{k=1}^\infty(1-u/(8k^3)).
\]
We only use it at the real points \(u_j=(2j-1)^3\). The product is nonzero there by absolute convergence of the tails and absence of zero factors. Exactly \(j-1\) factors are negative, so its sign is \((-1)^{j-1}\).

At \(n=2j-1\) the coefficient \(a_n(u_j)\) vanishes. Every subsequent \(a_n(u_j)\), and every \(b_n\), is strictly positive. Consequently \(y_{2j}(u_j)\) and all successive terms have the same sign as \(y_{2j-1}(u_j)\), and they would all vanish if that first term did. The nonzero known limit determines the sign:
\[
 \operatorname{sgn}y_n(u_j)=(-1)^{j-1}\qquad(n\ge 2j-1).
\]
For \(n=2m+1\), this supplies \(m\) disjoint intervals with opposite endpoint signs by using \(j=1,\ldots,m+1\). For \(n=2m\), use \(j=1,\ldots,m\) to obtain the first \(m-1\) intervals. The degree bound \(\deg P_n\le \lfloor n/2\rfloor\) follows directly by induction from the recurrence. The leading coefficient of \(P_{2m}\) at degree \(m\) is strictly positive: at the odd index \(2m-1\) the multiplying factor of \(P_{2m-2}\) contains \(+x\), and no term from \(P_{2m-1}\) can reach degree \(m\). Start at \(P_0=1\). Hence \(y_{2m}(u)\) has sign \((-1)^m\) for sufficiently large \(u\). This gives the last interval above \(u_m\). In either parity the degree bound means all the exhibited zeros are simple and exhaust the polynomial.

For the differences put \(g_n=(-1)^{n-1}(y_n-y_{n-1})\). Since \(a_n+b_n=1+(-1)^n u/(n(n+1)^2)\), subtraction gives exactly
\[
 g_{n+1}=a_n g_n+\frac{u}{n(n+1)^2}\,y_n.
\]
At \(u=u_j\) the first multiplier vanishes at \(n=2j-1\) and is positive later, while the second multiplier is always strictly positive. Thus \(\operatorname{sgn}g_n(u_j)=(-1)^{j-1}\) for \(n\ge2j\). For each \(n\) apply this at \(j=1,\ldots,m\); the consecutive endpoint values of \(D_n(-u)=(-1)^{n-1}g_n(u)\) alternate. At \(u=0\) the recurrence and \(a_n+b_n=1\) give \(y_n(0)=1\) for every \(n\), hence \(D_n(0)=0\). These \(m\) distinct roots saturate its degree bound, giving the full assertion.

Finally, each of the first \(m-1\) positive magnitudes has cube root between \(2j-1\) and \(2j+1\), for its index \(j=1,\ldots,m-1\). The exceptional root has weight at most \(1/m\). The empirical CDF of the magnitudes after taking cube roots and dividing by \(n\) therefore differs by \(O(n^{-1})\) from the uniform CDF on \([0,1]\): move each of the first \(m-1\) points to \(2j/n\), with displacement at most \(1/n\), and use the exact grid count. Applying the monotone cube map gives the stated CDF estimate.


## Parity brackets and monotone convergence of the individual roots

The preceding intervals can be split at the intervening even cube \(v_j=(2j)^3\). Write \(r_{n,j}\) for the \(j\)-th root magnitude of \(P_n\). For each \(1\le j\le\lfloor n/2\rfloor\) we have
\[
 u_j<r_{2m,j}<v_j<r_{2m+1,j}<u_{j+1}
 \quad (m\ge j).
\]
For \(D_n\), each of its \(m-1\) nonzero root magnitudes lies in \((v_j,u_{j+1})\) for its index \(j=1,\ldots,m-1\). For every fixed \(j\) the even subsequence \(r_{2m,j}\) increases strictly to \(v_j\), and the odd subsequence \(r_{2m+1,j}\) decreases strictly to \(v_j\).

Here are the additional details. At a fixed \(u>0\), after all \(a_n(u)\) have become positive, a pair of successive nonzero terms of the same sign forces the eventual limit to have that sign **strictly**. For positive terms, take the minimum of the two, and propagate it times the product of \(\min(1,a_n+b_n)\) for subsequent updates; this infinite product is positive since \(a_n+b_n=1+O_u(n^{-3})\). Negate for the other sign. At \(u=v_j\) the limit is zero. All \(a_n(v_j)\) are positive for \(n\ge 2j\), and none vanishes even earlier, since an even cube is not an odd cube. There can therefore be no two consecutive zero terms (propagate backward to \(y_0=1\)), and a zero \(y_n\) with \(n\ge2j-1\) would force two later nonzero terms of the same sign, either via the next two updates or by using the next nonzero term when \(n=2j-1\). In the latter boundary case \(a_{2j-1}(v_j)\ne0\) still gives a nonzero next term if \(y_{2j-1}=0\). Thus the signs at \(v_j\) alternate from \(n=2j-1\) onward. The sign of \(y_{2j-1}(v_j)\) is \((-1)^{j-1}\), since its \(j-1\) roots all precede \(u_j\). Hence for \(n\ge2j-1\) the sign of \(y_n(v_j)\) is \((-1)^{n-j}\). Comparing with the odd cube signs gives the two parity brackets for \(P_n\). For \(n\ge2j\) the terms \(y_n(v_j)\) and \(y_{n-1}(v_j)\) have opposite signs, so \(D_n(-v_j)\) has the sign of \(y_n(v_j)\). That is exactly the sign of \(D_n(-u_j)\), opposite to its sign at \(u_{j+1}\) whenever the latter test is available, giving the brackets for \(D_n\).

Now take \(u=r_{n,j}\) (for either parity). It is below \(u_{j+1}\) and, when \(n=2j\), is below \(v_j\); hence \(a_\ell(u)>0\) for all \(\ell\ge n\). No \(a_\ell(u)\) at any index can vanish, since \(u\) is strictly between consecutive odd cubes. It follows that \(y_{n-1}(u)\ne0\) and \(y_{n+1}(u),y_{n+2}(u)\) have the same sign. By the strict-limit observation, this is the sign of the product limit at \(u\), namely \((-1)^{j-1}\) below \(v_j\) and \((-1)^j\) above it. At a root \(r_{2m,j}\) this equals the sign that \(P_{2m+2}(-u)\) has at the left endpoint of the bracket, proving \(r_{2m+2,j}>r_{2m,j}\). At a root \(r_{2m+1,j}\) it equals the right-endpoint sign for \(P_{2m+3}(-u)\), proving the other monotonicity. Finally, at any fixed point strictly between \(u_j,v_j\), or strictly between \(v_j,u_{j+1}\), the sign eventually agrees with the nonzero product limit. The parity bracketing then forces the monotone limits to be \(v_j\).

## Prior and scope

The real-rootedness assertion is stated as an experimental observation in the 2015 paper and the OPSFA13 report (the conference was held in 2015; the report appeared in 2016). Focused searches of the exact alternating family, recurrence, subsequent citing results and public repositories did not locate an earlier proof of the zero-location or interval laws. The product identity itself predates this note and is a necessary input in the sign argument. The nonalternating \(B_n^\alpha\) has a different recurrence and a different bulk distribution. The [Aurantium-47 B-family note](https://github.com/Aurantium-47/zudilin-b-polynomial-real-rootedness) explicitly excludes these alternating families.
