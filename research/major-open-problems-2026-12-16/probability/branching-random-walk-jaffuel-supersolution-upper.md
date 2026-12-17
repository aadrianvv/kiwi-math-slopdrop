# Secondary curved-barrier extinction needs only a \(2+\eta\) tilted moment

Research addendum, 17 December 2026. **Independently proof-checked.** This replaces only the KMT tube upper bound in §§1–3 of *The secondary curved-barrier threshold: sharp with exponential tails, no universal finite-variance rate*. The Riccati width collapse and the first-crossing proof are unchanged. Neither the full-assumption critical survival nor the nonuniversal finite-variance examples depend on this addendum.

**Claim.** If the centered spine law has \(0<E X^2=\sigma^2<\infty\) and \(E|X|^{2+\eta}<\infty\) for any \(\eta>0\), then the upper extinction assertion of that companion holds: writing \(a_c=(3/2)(3\pi^2\sigma^2)^{1/3}\), for every \(a>a_c\) there is almost surely no infinite ancestral ray eventually below \(a_c n^{1/3}-a n^{1/3}/\log^2n\). The moment may be arbitrarily slightly above two; no density, lattice, or moment-generating-function condition is used.

## Static interval bound

Replace \(\eta\) by \(\min(\eta,1)\). Put \(\varepsilon=\eta/16\), \(R=W^{1-\varepsilon}\), \(\widehat W=W+2R\), \(v=\pi X/\widehat W\), and \(C_R=\{|X|\le R\}\) for a large interval width \(W\). Let \(K_W\) be the step operator with killing outside the **closed** interval \([0,W]\). Construct a positive test function on the enlarged interval \([-R,W+R]\) by
\[
\phi(x)=e^{\theta(x+R)}\sin(\pi(x+R)/\widehat W).
\]
Choose \(\theta\) to make \(B(\theta)=E[e^{\theta X}\sin v\,1_{C_R}]=0\). For \(|\theta|\le1/W\), \(B'(\theta)\ge c/W\): the integrand is nonnegative, \(\sin(\pi |X|/\widehat W)\ge c|X|/W\) throughout \(C_R\), and \(E[X^2;|X|\le R]\to\sigma^2\). The mean-zero assumption and \(|\sin v-v|\le C|v|^{2+\eta}\) on \(C_R\) give
\[
|B(0)|\le C W^{-1}R^{-1-\eta}+C W^{-2-\eta}
       =O(W^{-1}R^{-1-\eta}).
\]
Thus \(B(0)=o(W^{-2})\), the zero exists in \([-1/W,1/W]\), and \(|\theta|\le C R^{-1-\eta}=o(W^{-1})\). In particular \(\sup_{[0,W]}\phi\le C\) and \(\inf_{[0,W]}\phi\ge c R/W\).

Write \(A(\theta)=E[e^{\theta X}\cos v\,1_{C_R}]\) and \(\lambda=\pi^2\sigma^2/2\). At zero,
\[
A(0)=1-\lambda/\widehat W^2+
 O(R^{-2-\eta}+W^{-2}R^{-\eta}+W^{-2-\eta}).
\]
Indeed the error comprises the missing mass, the missing variance divided by \(\widehat W^2\), and the \(2+\eta\) Taylor remainder, respectively. Using centering again and \(|\cos v-1|\le C|v|^{1+\eta}\) gives \(|A'(0)|=O(R^{-1-\eta}+W^{-1-\eta})=O(R^{-1-\eta})\). For \(|\theta|\le1/W\), \(\sup|A''|\le e E X^2\). Taylor in \(\theta\) therefore bounds \(A(\theta)-A(0)\) by \(O(R^{-2-2\eta})\) in absolute value.

For \(|X|\le R\), \(x+X\in[-R,W+R]\) and the continued sine is nonnegative there, so removing its contributions outside the original interval can only decrease the expectation. For \(|X|>R\) use the upper bound \(C\) for \(\phi\) at any surviving endpoint. The exact Fourier phase cancellation by \(B(\theta)=0\) now gives
\[
 K_W\phi(x)\le A(\theta)\phi(x)+C P(|X|>R)
 \le \big[1-\lambda/W^2+C W^{-2-\varepsilon}\big]\phi(x).
\]
For the last step, \(P(|X|>R)/\inf\phi\le C W R^{-3-\eta}\), which is \(O(W^{-2-\varepsilon})\) when \(\varepsilon=\eta/16\); all Taylor error powers are also smaller, and replacing \(\widehat W\) by \(W\) costs \(O(W^{-2}R/W)=O(W^{-2-\varepsilon})\). Because \(K_W\) is a positive operator and \(1\le C(W/R)\phi\), iteration gives the following bound, valid for every start \(x\in[0,W]\) and every integer \(h\ge0\):
\[
P_x(S_i\in[0,W]\text{ for }0\le i\le h)
 \le C W^\varepsilon \exp[-\lambda h/W^2+C h/W^{2+\varepsilon}]. \tag{1}
\]
The same bound holds for every translated interval. Equality at a boundary point causes no problem, since the test function is strictly positive even there.

## Substitution in the collapsing-width argument

Use the ODE width \(w(k)\) of the companion, from time \(N\) until its first \(\gamma k^{1/3}/\log^2 k\) cutoff, and blocks \(h=\lfloor w(k)^2(\log k)^5\rfloor\) as there. Derivative control \(|(w^3)'|\le C\) and endpoint motion \(O((\log k)^5)\) put the moving tube in a static interval \(W=w(k)+O((\log k)^5)\) throughout the block. The exponent in (1) is then the negative increment of \(J(t)=\int_N^t\lambda/w(s)^2\,ds\) with errors \(O((\log k)^{10}/w(k))+O((\log k)^5/w(k)^\varepsilon)=o(1)\). Its prefactor contributes \(O(\log k)\) to the log error, uniformly over the start. The cost of the final partial block, ignored for the upper bound, is still \(O((\log m)^5)\).

Over each full block beginning at \(k\), \(\int J'(s)(\log s)^{-4}\,ds\) is bounded above and below by fixed positive multiples of \(\log k\). The same identity \(J(s)=L(s)-L(N)+\int_N^s r\le C s^{1/3}\) and integration by parts now bound total logarithmic errors by \(O(m^{1/3}/\log^4m+(\log m)^5)\) uniformly up to the moving cutoff. This is \(o(m^{1/3}/\log^2m)\). It is the only accuracy required for the lower-wall crossing and terminal first moments; substituting this estimate into §3 proves the claim. In particular this removes all strong invariance principles from the extinction proof, as well as from the already independent full-assumption equality proof.

This is a scope strengthening of the same secondary threshold, not an additional ranked result. The finite-variance examples in the companion show why some such control, though not necessarily a power moment, cannot simply be omitted in a universal theorem.
