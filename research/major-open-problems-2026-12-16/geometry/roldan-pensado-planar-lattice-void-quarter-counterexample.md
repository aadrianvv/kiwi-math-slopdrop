# Roldán-Pensado's large-area planar lattice-void constant is greater than 1/4

**Exact target.** [Roldán-Pensado, DCG 47 (2012), printed p. 290, following Theorem 4](https://link.springer.com/content/pdf/10.1007/s00454-011-9389-x.pdf#page=3) conjectures that \(1/4\) is the best possible \(C_0\) “for all bodies \(K\) with big enough area”; see the [published-text mirror](https://www.academia.edu/90380523/The_Probability_that_a_Convex_Body_Intersects_the_Integer_Lattice_in_a_k_dimensional_Set) and [the author's thesis, Theorem 2.4 and following statement](https://discovery.ucl.ac.uk/id/eprint/1388895/1/Thesis.pdf#page=15). The proven Theorem 4 imposes both large area and small width, equivalently the double limit \(\operatorname{width}(K)\to0,\ |K|\to\infty\), and is not contradicted here. It stems from [Bárány's fixed-area maximization question, 2007, p. 2](https://www.renyi.hu/~barany/cikkek/106.pdf#page=2). The unrestricted conjecture permits the body to vary with the area; fixed-body homothetic dilates instead eventually always contain a lattice point, since their inradius tends to infinity. A targeted search for the conjectural constant and specific ellipse exception located no exact earlier refutation.

Let \(p(K)=\mathbb P((R K+T)\cap\mathbb Z^2=\varnothing)\), where \(R\) is uniform planar rotation and \(T\) is independent uniform translation modulo \(\mathbb Z^2\). This is the random rigid-copy model in the source. Reflections, if included, make no difference for ellipses.

**Theorem.** For the ellipses \(E_L\) of full major diameter \(L\) and full minor diameter \(1/41\),
\[
  \liminf_{L\to\infty}|E_L|p(E_L)
  \ \ge\ 0.25001379603009173347\ >\tfrac14.
\]
Thus even the asymptotic upper-constant interpretation of the unrestricted published conjecture fails. No upper bound or shape maximizer is needed for this refutation.

## 1. Disjoint families of strip events

Fix a full minor diameter \(t>0\). Use one representative \(m=(i,j)\) from each pair of opposite primitive integer vectors: \(i>0\) or \(i=0,j>0\). Write \(q=|m|\). Every lattice point belongs to one of the parallel lines \(m\cdot x\in\mathbb Z\), with normal distance between adjacent lines \(1/q\). The translate of any convex body with width \(w\) in direction \(m/q\) lies strictly between two adjacent such lines with probability \((1-qw)_+\): the interval of its projected values on the \(m\) coordinate has length \(qw\), while \(m\cdot T\bmod 1\) is uniform. Each gap event therefore implies lattice avoidance.

Let \(\theta\) be the angle of the ellipse's minor axis relative to \(m\), taken modulo \(\pi\) in \((-\pi/2,\pi/2]\), with density \(1/\pi\). Its width is \(w=\sqrt{L^2\sin^2\theta+t^2\cos^2\theta}\). The strip event can have positive probability only when \(a=tq<1\), and then it requires \(L|\sin\theta|<1/q\). For any fixed \(t\), only finitely many primitive axes qualify. They are distinct in the angular circle modulo \(\pi\); their required angular intervals are disjoint for all sufficiently large \(L\). Thus the probability lower bound obtained by adding their probabilities involves no inclusion–exclusion loss.

For each contributing axis put \(s=L\sin\theta/t\). Then \(w=t\sqrt{1+(1-t^2/L^2)s^2}\), and \(d\theta=(t/L)(1-t^2s^2/L^2)^{-1/2}ds\). The contributing \(s\) have uniformly bounded absolute value for all large \(L\), so dominated convergence and \(|E_L|=\pi Lt/4\) give
\[
  \liminf_{L\to\infty}|E_L|p(E_L)\ \ge\ c(t)
  :=\frac{t^2}{4}\sum_{t|m|<1}
 \left[\frac{\sqrt{1-a^2}}{a}
        -a\log\frac{1+\sqrt{1-a^2}}{a}\right],\qquad a=t|m|.
\]
The summand is \(\int_{\mathbb R}(1-a\sqrt{1+s^2})_+\,ds\): the positive interval ends at \(|s|=\sqrt{a^{-2}-1}\), and the elementary antiderivative uses \(\operatorname{arsinh}s=\log(s+\sqrt{1+s^2})\).

## 2. Rational rounding certificate

Take \(t=1/N,\ N=41\). Now the summand for squared norm \(b=i^2+j^2<N^2\) is
\[
 \frac{\sqrt{N^2-b}}{\sqrt b}
 -\frac{\sqrt b}{N}\log\frac{N+\sqrt{N^2-b}}{\sqrt b}.
\]
The following integer-only JavaScript enumerates the axes and gives a lower bound with scale \(Q=10^{20}\). The exact output is **1588 axes, 303 distinct squared norms, scaled lower bound 25001379603009173347**, exceeding \(Q/4\).

For rounding, \(B\le Q\sqrt b<B+1\) and \(W\le Q\sqrt{N^2-b}<W+1\), so xlo rounds the scaled first quotient down and lamhi rounds the scaled logarithm argument up. The logarithm is increasing, and with \(z=(\lambda-1)/(\lambda+1)\), \(\log\lambda=2\sum_{j\ge0}z^{2j+1}/(2j+1)\). The recurrence rounds up successive powers of an upper bound for \(z\), with \(z\le49/50\) certified in every row. The series remainder after 1000 terms is bounded by \(2(49/50)^{2001}/[2001(1-(49/50)^2)]\), at most 10000 scaled units by the integer check. Thus total rounds the scaled logarithm up and yhi rounds the entire scaled negative term up. The last division rounds the aggregate bound down (the numerator checked positive). No floating-point geometric calculation enters the comparison.

~~~js
function isqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const y = (x + n / x) / 2n;
    if (y >= x) return x;
    x = y;
  }
}
function gcd(a, b) { while (b) [a, b] = [b, a % b]; return a; }
const N = 41, Q = 10n ** 20n, D = BigInt(N), counts = new Map();
for (let i = 0; i < N; ++i) for (let j = 1-N; j < N; ++j) {
  const b = i*i + j*j;
  if ((i > 0 || j > 0) && b < N*N && gcd(i, Math.abs(j)) === 1)
    counts.set(b, (counts.get(b) || 0) + 1);
}
if (2n*Q*49n**2001n > 10000n*2001n*(50n**2n-49n**2n)*50n**1999n)
  throw Error("log remainder");
const up = (n,d) => (n+d-1n)/d;
let sum = 0n;
for (const [b,num] of counts) {
  const B = isqrt(BigInt(b)*Q*Q), W = isqrt(BigInt(N*N-b)*Q*Q);
  const xlo = Q*W/(B+1n);
  const lamhi = up((D*Q+W+1n)*Q,B);
  const zhi = up((lamhi-Q)*Q,lamhi+Q);
  if (zhi*50n > 49n*Q) throw Error("log argument");
  const z2 = up(zhi*zhi,Q);
  let pow = zhi, total = 0n;
  for (let j=0; j<1000; ++j) {
    total += up(2n*pow,BigInt(2*j+1));
    pow = up(pow*z2,Q);
  }
  total += 10000n;
  const yhi = up((B+1n)*total,D*Q);
  sum += BigInt(num)*(xlo-yhi);
}
if (sum <= 0n) throw Error("rounding direction");
const lower = sum/(4n*D*D);
if (lower <= Q/4n) throw Error("comparison");
console.log([...counts.values()].reduce((a,b)=>a+b), counts.size, lower.toString());
~~~
