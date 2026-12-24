# Three positive square roots at the sharp distance from an integer

The minimum nonzero distance from \(\sqrt a+\sqrt b+\sqrt c\) to an integer, with \(a,b,c\) positive integers at most \(N\), is of order \(N^{-7/2}\) as \(N\to\infty\). The upper bound holds for every sufficiently large \(N\). In the notation of [Dubickas, *Approximate equality for two sums of roots*, J. Complexity 84 (2024), 101866](https://doi.org/10.1016/j.jco.2024.101866), this gives \(E_2(3,3)=7/2\).

[Steinerberger, *Sums of square roots that are close to an integer*, §1.3, p. 3](https://arxiv.org/pdf/2401.10152v6#page=3) poses this positive-sum problem and records the lower bound of Dubickas and Heath-Brown. His explicit asymptotic example, attributed to Nicholas Marshall, gives exponent \(5/2\); an isolated example of Oliveira e Silva suggests \(3\), without an infinite construction. [Dubickas, Eq. (25) and Theorem 4](https://www.sciencedirect.com/science/article/abs/pii/S0885064X24000438) records the same exponent \(5/2\) in the all-positive \(E_2(3,3)\) case and obtains exponent \(7/2\) in the different mixed-sign cases \(E_2(1,3)\), \(E_2(2,3)\), and \(e_2(2,4)\). [Korsky, arXiv:2605.27233v1, §5, Proposition 5.2](https://arxiv.org/html/2605.27233v1#S5) gives a different all-positive triple of exponent \(5/2\) and an all-positive quadruple of exponent \(7/2\). His fixed linear integer target is not the Pell target used here. The [Open Problems Project, Problem 33](https://topp.openproblem.net/p33), last revised December 14, 2026, also distinguishes these bounds. The final comparison below also treats one square root versus three. Neither statement settles arbitrary numbers of radicals, arbitrary real approximation targets, or the general signed comparison problem.

## 1. Integer signed-product lower bound

For \(a,b,c\in\mathbb Z_{>0}\), define
\[
 P(t)=\prod_{\epsilon\in\{-1,1\}^3}
 (t-\epsilon_1\sqrt a-\epsilon_2\sqrt b-\epsilon_3\sqrt c).
\]
The formal polynomial before substituting the radicals is invariant under changing the sign of each of the three variables separately. Consequently \(P(t)\in\mathbb Z[t]\), including if the three radicals have algebraic dependencies. Write \(S=\sqrt a+\sqrt b+\sqrt c\notin\mathbb Z\) and let \(m\) be a nearest integer. Every sign sum other than \(S\) is at most \(S-2\), whereas \(m\ge S-1/2\). Thus \(P(m)\ne0\). For \(a,b,c\le N\), the other seven factors have absolute value at most \(6\sqrt N+1/2\), and hence
\[
 |m-S|\ge (6\sqrt N+1/2)^{-7}.
\]

## 2. A Pell family with constant signed product

For \(j\ge1\), let \(x=x_j,z=z_j>0\) be integers given by
\[
 x_j+z_j\sqrt2=2(3+2\sqrt2)^j.
\]
Then \(x^2-2z^2=4\) and \(x\ge6\). Take
\[
 a=2((x-3)^2+2),\qquad b=2((x+3)^2+2),\qquad
 c=8(x^2-10),\qquad m=8z.
\]
These are positive integers. The chosen integer \(m\) is exactly \(4\sqrt{2(x^2-4)}\).

For \(\sigma_1=a+b+c,\ \sigma_2=ab+ac+bc,\ \sigma_3=abc\), the signed product is
\[
 P(t)=\big((t^2-\sigma_1)^2-4\sigma_2\big)^2-64t^2\sigma_3. \tag{1}
\]
To verify (1), pair each sign sum with its negative and set \(u=t^2-\sigma_1\), \(A=\sqrt{ab}\), \(B=\sqrt{ac}\), \(C=\sqrt{bc}\). The resulting four factors are \(u-2(\epsilon A+\eta B+\epsilon\eta C)\) for \(\epsilon,\eta\in\{-1,1\}\). Pair the factors with the same value of \(\epsilon\eta\); their product is \(\big((u-2C)^2-4(A+B)^2\big)\big((u+2C)^2-4(A-B)^2\big)\). This equals \((u^2-4\sigma_2+8C^2)^2-(4uC+8AB)^2\). Use \(C^2(A^2+B^2)+A^2B^2=\sigma_1\sigma_3\), \(ABC=\sigma_3\), and \(u+\sigma_1=t^2\) to obtain (1).

Write \(v=x^2,\ T=v^2-14v+121\). Direct multiplication and the Pell equation give
\[
\begin{split}
 \sigma_1&=12v-36,\qquad \sigma_2=36v^2-24v-3036,\qquad
 \sigma_3=32T(v-10),\\
 m^2&=32(v-4),\qquad (m^2-\sigma_1)^2-4\sigma_2=128(2T-81).
\end{split}
\]
Since \((v-4)(v-10)=T-81\), (1) now yields the exact nonzero constant
\[
 P(m)=128^2\big((2T-81)^2-4T(T-81)\big)
      =128^2\,81^2=107495424. \tag{2}
\]
In particular the equality \(S=m\) is impossible.

For \(S=\sqrt a+\sqrt b+\sqrt c\), we have \(S\sim4\sqrt2\,x\) and \(m\sim4\sqrt2\,x\). The roots \(\sqrt a,\sqrt b,\sqrt c\) divided by \(\sqrt2\,x\) tend respectively to \(1,1,2\). For each nonempty subset \(J\subseteq\{1,2,3\}\) the corresponding other factor in \(P(m)\), divided by \(2\sqrt2\,x\), tends to the sum of the weights \(1,1,2\) over \(J\), since \((m-S)/x\to0\). All seven limits are positive; their product is \(1\cdot1\cdot2\cdot2\cdot3\cdot3\cdot4=144\). Dividing (2) by the seven factors proves
\[
 m-S\sim \frac{729}{\sqrt2}\,x^{-7}. \tag{3}
\]
For large \(j\) this is positive and strictly less than \(1/2\), so \(S\) is nonintegral and \(m\) is its nearest integer. In particular the upper approximation is genuinely one-sided, from below.

Finally all three radicands are at most \(8x_j^2\) for \(x_j\ge6\). For \(b\), for instance, \(8x^2-b=6(x^2-2x)-22>0\). The recurrence \(x_{j+1}=3x_j+4z_j\) and \(z_j<x_j/\sqrt2\) give \(x_{j+1}/x_j<3+2\sqrt2\). For any sufficiently large \(N\), choose the largest \(j\ge1\) with \(8x_j^2\le N\); then \(x_j>\sqrt{N/8}/(3+2\sqrt2)\), proving the claimed uniform bound by (3). Together with §1 this also proves that the logarithmic ratio defining \(E_2(3,3)\) actually converges, to \(7/2\).

The first two tuples \((a,b,c,m)\) are \((22,166,208,32)\) and \((1926,2742,9168,192)\). The identity (2), not the accuracy of any numerical evaluation, is what proves the asymptotic.

## 3. The asymmetric one-versus-three comparison

The same certificate gives \(e_2(1,4)=e_2(3,4)=7/2\) in Dubickas's notation, with an order-sharp bound for every sufficiently large \(N\). Unlike the preceding integer-target problem, allow \(x\) to be any sufficiently large integer and use the fourth radicand \(d=32(x^2-4)\), comparing \(\sqrt d\) to \(\sqrt a+\sqrt b+\sqrt c\). The identity (2) uses only \(m^2=32(x^2-4)\), so remains valid at \(m=\sqrt d\), and the same division by the seven other factors proves (3). All four radicands are \(O(x^2)\); choose an integer \(x\) of order \(\sqrt N\) with a small enough coefficient. If all four radicands are required to be nonsquares, choose \(x\equiv0\pmod4\): then \(a,b\equiv6\pmod8\), \(c/16\equiv3\pmod4\), and the 2-adic valuation of \(d\) is seven.

For the matching lower bound let \(a,b,c,d\le N\) be any positive integers with \(0<|\sqrt d-S|<1\). The even polynomial (1) takes an integer value at \(\sqrt d\). Its other roots are at most \(S-2\), so that integer is nonzero and the same seven-factor bound gives \(|\sqrt d-S|\gg N^{-7/2}\). The case of distance at least one is vacuous for this estimate. This differs from Dubickas’s already sharp two-versus-two comparison \(e_2(2,4)\); it is a consequence of the same identity, not a separate ranking entry.

## 4. Exact reproducibility check

The following standalone integer replay checks (2), radicand bounds and the actual sign and nearest integer for the first twelve Pell powers. The integer square-root brackets are independent of (1). Expected output: `PASS 12 22 166 208 32 ; 1926 2742 9168 192`.

```js
// Node 22+, no dependencies; all assertions use integers.
const assert = (b) => {if (!b) throw Error("certificate failure");};
function isqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const y = (x+n/x)/2n;
    if (y >= x) return x;
    x = y;
  }
}
let x=2n, z=0n;
const D = 10n**120n;
const out=[];
for (let j=1; j<=12; ++j) {
  [x,z]=[3n*x+4n*z,2n*x+3n*z];
  const v=x*x;
  const a=2n*((x-3n)**2n+2n), b=2n*((x+3n)**2n+2n);
  const c=8n*(v-10n), m=8n*z;
  assert(v-2n*z*z === 4n);
  assert([a,b,c].every(r => r>0n && r<=8n*v));
  const P=((m*m-a-b-c)**2n-4n*(a*b+a*c+b*c))**2n-64n*m*m*a*b*c;
  assert(P===107495424n);
  const L=[a,b,c].map(r=>isqrt(r*D*D)).reduce((s,h)=>s+h,0n);
  assert(L+3n < D*m && 2n*(D*m-L)<D); // 0 < m-S < 1/2
  if(j<=2) out.push([a,b,c,m].map(String).join(" "));
}
console.log("PASS 12 "+out.join(" ; "));
```
