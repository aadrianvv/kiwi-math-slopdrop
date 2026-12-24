# Four deletion layers in the unit-budget small sieve

Research draft, 14 December 2026. This sharpens [the simple prime-deletion counterexample](PROOF.md) to [Weingartner’s Question 2, §1.3, p. 3](https://arxiv.org/pdf/2310.13038v2#page=3). It concerns the same unrestricted problem; no optimality is claimed.

For \(x\ge2\) let \(H(x)\) be the minimum number of integers in \([1,x]\) divisible by no member of a set \(S\subseteq\{2,\ldots,\lfloor x\rfloor\}\) with \(\sum_{s\in S}1/s\le1\). We prove
\[
 \limsup_{x\to\infty} H(x)\log x/x < 0.810 .
\]

## Inputs and conventions

Write \(P^-(n)\) for the least prime factor, \(P^-(1)=\infty\), and \(F(1)=1\), \(F(n)=\max_{e\mid n,\ e>1}eP^-(e)\) otherwise. Let
\[
 \mathcal A(y)=\{n:F(n)\le y\},\qquad
 \mathcal B(y)=\{n\le y:F(n)>y,\ F(e)\le y\text{ for all proper divisors }e\mid n\}.
\]
[Weingartner, *The Schinzel–Szekeres function*, Theorems 1 and 2](https://arxiv.org/pdf/2310.13038v2#page=1) gives
\[
 |\mathcal A(y)|=(a+o(1))y/\log y,\quad
 \sum_{b\in\mathcal B(y)}1/b=1-(\delta+o(1))/\log y,\quad
 a<1.538,\quad\delta>0.56037 .
\]

Use \(\mathcal D_{t,z}=\{m:F(m)\le tm,\ P^-(m)>z\}\). For \(z=1\) this means all consecutive divisor ratios are **at most** \(t\), by Tenenbaum’s identity recalled in [§1.4](https://arxiv.org/pdf/2310.13038v2#page=4); in particular equality is allowed at \(t=2\). For \(z=2\) we take only odd integers. The fixed-parameter counts through \(X\) are \((c_{t,z}+o(1))X/\log X\). We use the following loose enclosures from [Weingartner, Theorem 8, (12)–(14) and Table 1, p. 6](https://arxiv.org/pdf/2310.13038v2#page=6):
\[
 1.224<c_{2,1}<1.225,\qquad
 2.055<c_{3,1}<2.056,\qquad
 0.926<c_{6,2}<0.927 .
\]
For \(z=1\) one may equivalently use \(z=3/2\) in Theorem 8, since no prime is \(\le3/2\); see also [Weingartner, arXiv:1705.06349v2, (5), Corollary 2 and Table 1](https://arxiv.org/pdf/1705.06349v2#page=2). These are cited numerical inputs, not new computations of the constants. By partial summation, the sum of \(1/m\) over \(m\in\mathcal D_{t,z}\cap(ux,vx]\) is \((c_{t,z}\log(v/u)+o(1))/\log x\) for fixed \(0<u<v\); for primes use the same formulas with constant 1.

## Construction

Take \(y=2x/5\) and \(S_0=\mathcal B(y)\cup\{p:y<p\le x,\ p\text{ prime}\}\). Its survivors are exactly \(\mathcal A(y)\): for \(F(n)>y\) take a divisibility-minimal divisor \(b\mid n\) with \(F(b)>y\). Either \(b\in\mathcal B(y)\), or \(b>y\) and \(b\) is prime, since for composite \(b\) its proper divisor \(b/P^-(b)>1\) has \(F\)-value at least \(b\). The converse follows by monotonicity under divisibility.

Delete the following four disjoint layers from \(S_0\):
1. primes \(x/2<p\le3x/5\);
2. \(b=2m\), \(x/8<m\le2x/15\), \(m\in\mathcal D_{3,1}\);
3. \(b=2m\), \(2x/15<m\le3x/20\), \(m\in\mathcal D_{2,1}\);
4. \(b=3m\), \(x/18<m\le x/16\), \(m\in\mathcal D_{6,2}\).

For layers 2–4, \(b=qm\) with \(q=P^-(b)\) equal to 2 or 3. Each has \(F(m)\le y\), \(b\le y\), and \(bq>y\). If \(e\) is a proper divisor of \(b\) not dividing \(m\), then \(q\mid e\), \(P^-(e)=q\), and \(e\le b/q=m\), so \(eP^-(e)\le b\le y\). All divisors of \(m\) satisfy the defining bound as well. Thus \(b\in\mathcal B(y)\).

We bound the losses under **simultaneous** deletion. It suffices to find a witness dividing a multiple, with \(F\)-value above \(y\) and with no deleted divisor: this witness, hence the multiple, remains covered.

* Each deleted prime exposes only itself.
* A deleted even \(b=2m\) lies in \((x/4,3x/10]\). Among \(b,2b,3b\), the last stays covered via \(3m\in(3x/8,9x/20]\) with \(F(3m)\ge6m>y\). No deleted prime divides it. A deleted even number would have to equal it, outside the even layers. A layer-4 divisor is impossible since twice such a divisor is at most \(3x/8\) and three times is above \(x/2\). Thus at most two integers are exposed.
* A deleted odd \(b=3m\) lies in \((x/6,3x/16]\). Only the first five multiples are possible. The fourth stays covered via \(4m\in(2x/9,x/4]\) with \(F(4m)\ge8m>y\); the fifth via \(5m\in(5x/18,5x/16]\), odd, with \(F(5m)\ge15m>y\). Both witnesses are above every layer-4 element but below twice any such element. Neither has a deleted even divisor (size for the first, parity for the second), nor a deleted prime divisor. Thus at most three integers are exposed.

## Budget and survivors

Write \(c_2=c_{2,1}\), \(c_3=c_{3,1}\), \(c_o=c_{6,2}\). The reciprocal cost of the remaining set is \(1+(K+o(1))/\log x\), with
\[
 K=-\delta+\log(25/12)-\frac{c_3}{2}\log(16/15)
     -\left(\frac{c_2}{2}+\frac{c_o}{3}\right)\log(9/8).
\]
Indeed the primes retained above \(y\) contribute \(\log(5/2)-\log(6/5)=\log(25/12)\) in this normalization. The other terms use the three partial sums just described. The rational bounds
\[
 \log(25/12)<0.73397,\quad
 \log(16/15)>0.06453,\quad
 \log(9/8)>0.11778
\]
follow by summing \(2\sum_{i=0}^{7}r^{2i+1}/(2i+1)\), \(r=(u-1)/(u+1)\), for \(\log u\), with remainder between zero and \(2r^{17}/(17(1-r^2))\). Therefore
\[
 K<-0.56037+0.73397-(2.055/2)0.06453
       -(1.224/2+0.926/3)0.11778<-0.00114 .
\]
This strict slack ensures admissibility for every sufficiently large \(x\).

The survivor count is at most \((U+o(1))x/\log x\), where
\[
 U=\frac{2a}5+\frac1{10}+\frac{c_3}{60}+\frac{c_2}{30}+\frac{c_o}{48}
 <\frac{2(1.538)}5+\frac1{10}+\frac{2.056}{60}
          +\frac{1.225}{30}+\frac{0.927}{48}
 =0.8096125.
\]
Here the last three coefficients are the lengths of the \(m/x\) intervals multiplied by the corresponding upper bounds \(2,2,3\) on exposures. This proves the claim.
