# Smooth neighbors of prime multiples

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r544.md). This is not peer review or formal verification.

Proposed proofs, pending independent review.

Write $P(m)$ for the largest prime factor of $m>1$, and set $P(1)=1$. Call $j$ good for $(p,k)$ if
$$
 P(jp+\ell)<p \qquad (1\le |\ell|\le k).
$$
In this definition we only consider positive arguments.

[Kátai (1991), *Arithmetical functions satisfying some relations*, p.250](https://acta.bibl.u-szeged.hu/15311/1/math_055_fasc_003_004_249-268.pdf#page=2) asks about finding a good multiplier with $P(j)<p$ for every sufficiently large prime $p$ at fixed $k$, explicitly flagging even $k=1$ when $j=1$ is excluded. [Kátai (2006), Conjecture 5, p. 123](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1511-15.pdf#page=3) and [Hao–Kátai–Phong (2014), Conjecture 7.1, pp. 274–275](https://ac.inf.elte.hu/Vol_043_2014/doi/267_43.pdf#page=8) ask for $1\le j<p$; with $j=1$ allowed, $k=1$ is immediate for odd primes. [Kátai (2007), Conjecture 4, p. 93](https://www.mathnet.ru/links/5b22d80a0c41649a58d502df7d276be3/adm223.pdf#page=7) restates the version with $P(j)<p$.

**Theorem 1.** For every prime $p\ge11$ there is a good $j$ for $(p,1)$ with $1<j<p$. The threshold is sharp with this size restriction.

**Theorem 2.** Fix $k\ge1$. For sufficiently large $X$, all but
$$
 O_k\big(X^{1-1/(4k)}(\log X)^{2k}\big)
$$
integers $p\in[X,2X]$ have at least $\gg_k X^{1/(4k)}/(\log X)^{2k}$ good multipliers $1<j\le X^{1/(4k)}$. More generally, for $0<\eta<1/(4k)$, all but $O_{k,\eta}(X^{1-\eta})$ such integers have $\gg_{k,\eta} X^\eta$ good multipliers $1<j\le X^\eta$.

In particular the exceptional-set estimates hold for primes. **The all-primes question for $k\ge2$ is not settled here.** The related [Kátai–Khanh–Phong (2025), Conjectures 1–2](https://ac.inf.elte.hu/Vol_058_2025/la/180625.pdf#page=2) require $p\mid m^2-1$ and $P((m^2-1)(m^2+1)/p)<p$; this is a different pair of arguments and is not claimed.

Theorem 2 is quantitative. Bare density-one existence already follows by taking \(j=2\): for a fixed nonzero \(\ell\), a prime factor \(q\ge n\) of \(2n+\ell\) must leave cofactor one or two once \(n>k\). The prime number theorem gives \(O_k(X/\log X)\) exceptional integer bases. On prime bases, the classical two-linear-forms upper-bound sieve applied to \(p\) and \(2p+\ell\) or \(p+\ell/2\) gives \(O_k(X/(\log X)^2)\) exceptions (the second form applies only for even \(\ell\)). The strengthening here is the power-saving exception count together with polynomially many simultaneous multipliers.

## 1. The nontrivial $k=1$ question

Suppose $p\ge11$ is prime. For $p\equiv5\bmod6$ take $j=(p-5)/6$, except that at $p=11$ take $j=5$ (the neighbors are $54,56$). Indeed
$$
 jp+1=(p-2)(p-3)/6,\qquad jp-1=(p-6)(p+1)/6.
$$
All factors before division are smaller than $p$ or, for $p+1$, composite with largest prime factor smaller than $p$.

Now $p\equiv1\bmod6$. First try $j=2,3,4,5,7,11$ in that order, accepting a multiplier when both $\gcd(jp-1,420)$ and $\gcd(jp+1,420)$ exceed $j$. This suffices because all prime factors of $420$ are at most $7$, and division by a divisor bigger than $j$ leaves a cofactor smaller than $p$. Also $p\ge13$ here. These are the first successes on reduced residues $r\bmod420$ with $r\equiv1\bmod6$:

| $j$ | $r$ |
|---|---|
| 2 | 13, 43, 67, 73, 103, 109, 151, 163, 193, 223, 253, 277, 283, 313, 319, 361, 373, 403 |
| 3 | 37, 61, 79, 97, 157, 229, 247, 331, 337, 397 |
| 4 | 19, 121 |
| 5 | 31, 199, 241, 367, 409 |
| 7 | 127, 187, 307 |
| 11 | 271, 289 |

Here is an independent short replay of the complement of this table.

~~~python
from math import gcd
R = [r for r in range(1,420,6) if gcd(r,420)==1]
for j in (2,3,4,5,7,11):
    R = [r for r in R if min(gcd(j*r-1,420), gcd(j*r+1,420)) <= j]
assert R == [1,139,169,181,211,349,379,391]
~~~

For $r\in\{1,139,169,211,349,379\}$ take $j=(p+5)/6$. Then
$$
 jp+1=(p+2)(p+3)/6,\qquad jp-1=(p-1)(p+6)/6.
$$
Here $3\mid p+2$, $2\mid p+3$ and either $5$ or $7$ divides $p+6$. Dividing the respective factors by these small primes leaves numbers less than $p$.

Finally $r=181,391$ gives $p\equiv181\bmod210$. For $p>181$ take $j=(p+29)/210$. In this case
$$
 jp+1=(p+14)(p+15)/210,\qquad jp-1=(p-6)(p+35)/210.
$$
Now $3\mid p+14$, and $p+15,p+35$ are even. For $p=181$ take $j=2$, giving $361=19^2$ and $363=3\cdot11^2$. All chosen multipliers lie strictly between $1$ and $p$. At $p=7$, for $j=2,3,4,5,6$ respectively, one neighbor has prime factor $13,11,29,17,41$; this proves sharpness under $j<p$.

## 2. A large-sieve count for general $k$

Use $h=2k$, $\mathcal L=\{-k,\ldots,-1,1,\ldots,k\}$ and $T=X^{1/(2h)}$. In the first claim of Theorem 2 take $J=\lfloor T/(6k)\rfloor$; in the second take $J=\lfloor X^\eta\rfloor$. In both cases define
$$
 \mathcal Q=\{q\ \text{prime}: 3kJ<q\le T\},\qquad
 \mu=\sum_{q\in\mathcal Q}\frac1q.
$$
By the prime number theorem, $\mu\asymp_k1/\log X$ in the first case. By Mertens' theorem it tends to $\log(1/(2h\eta))>0$ in the second.

For $2\le j\le J$ put
$$
 W_j(n)=\prod_{\ell\in\mathcal L}
      \left(\sum_{q\in\mathcal Q}\mathbf1_{q\mid jn+\ell}\right),
 \qquad W(n)=\sum_{2\le j\le J}W_j(n).
$$
On $X\le n\le 2X$, positivity of $W_j(n)$ ensures that $j$ is good for $(n,k)$: each marked prime exceeds $j$ but is smaller than $n$, and the complementary factor is less than $n$. Moreover $W_j(n)\ll_{k,\eta}1$ (with only $k$ in the first case), since each $jn+\ell$ is at most $3XJ$ and each contributing prime exceeds $3kJ$.

Calculate first in the uniform model modulo $\prod_{q\in\mathcal Q}q$, in which the prime residues are independent. Let $\mathbb E_*$ and $\operatorname{Var}_*$ denote this model. Uniformly in $j$,
$$
 \mathbb E_*W_j=(1+o(1))\mu^h,\qquad
 \mathbb E_*W_j^2\ll_{k,\eta}\mu^h.
$$
For the first, a prime cannot mark two different shifts at the same $j$; the sum over distinct prime tuples has weights $\prod 1/q$, and the discarded mass from $\mu^h$ is $\le\binom h2\mu^{h-2}\sum_q q^{-2}=o(\mu^h)$ (sums here over $\mathcal Q$). In the square, repeated primes can occur only in the two copies of the same shift, so dropping remaining distinctness restrictions gives the upper bound $(\mu+\mu^2)^h$.

For $j,j'$ with no equality $\ell/j=\ell'/j'$ among the indicated shifts, a shared prime in the two products makes the term vanish: it would divide the nonzero integer $\ell j'-\ell'j$ of absolute value at most $2kJ$. Terms with disjoint prime sets factor. Thus $\operatorname{Cov}_*(W_j,W_{j'})\le0$. The other ordered pairs number $O_k(J)$ since $j,\ell,\ell'$ determine $j'$; use Cauchy–Schwarz there. We obtain
$$
 m:=\mathbb E_*W\asymp J\mu^h,\qquad
 \operatorname{Var}_*W\ll_{k,\eta}J\mu^h.
 \tag{2}
$$

By expanding the prime tuples, $W-m$ is a trigonometric sum with rational frequencies of denominator at most $T^h=X^{1/2}$. Combine equal frequencies modulo one. Parseval over the full period gives the squared coefficient norm $\operatorname{Var}_*W$. Distinct frequencies are separated by at least $1/X$ on the circle. Consequently the additive large sieve gives
$$
 \sum_{X\le n\le2X}|W(n)-m|^2\ll X\operatorname{Var}_*W.
$$
For clarity, the dual inequality bounds $\sum_\alpha |S(\alpha)|^2$ at the separated frequencies for $S(t)=\sum_{X\le n\le2X} a_n e^{2\pi int}$. On disjoint centered intervals of length $1/X$, each squared value is bounded by the average of $|S|^2$ plus the integral of $2|SS'|$. Summing and using Parseval and Cauchy–Schwarz gives $O(X\sum|a_n|^2)$. Matrix adjunction proves the stated inequality.

By (2) the number of integers in the interval with $W(n)<m/2$ is $\ll_{k,\eta} X/(J\mu^h)$. For the others, the pointwise upper bound on each $W_j$ gives $\gg_{k,\eta} J\mu^h$ distinct good multipliers. Substitution proves both claims.
